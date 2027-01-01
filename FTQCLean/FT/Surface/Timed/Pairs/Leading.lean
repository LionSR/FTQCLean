/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Timed.Pairs.Front

/-!
# Identifying the physical leading pair

On a gate or merge the first pair carries the entire logical
operation. On a read the same pair runs memory up to feedback and
supplies a noisy word, a live companion and a fresh input.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Timed

open Bell (MemTape MergeTape RegOp)
open Relay (Packet)

variable {n w m K : ℕ}
variable (size : n = (w + 1) * 2) (s : Bank m w) (p : Packet m)

theorem leading_gate (g : Memory.Gate) (i j : Fin n) (h : i ≠ j) (t : MemTape m m) :
    (s 0).gate g i j t = (Pairs.plan size (.gate g i j h)).placed 0
      (leading s p (.gate g i j h) t) := by
  have z := Pairs.active size (.gate g i j h)
  rw [Line.gate, Line.recover, Memory.Gate.ideal, onPatch_left h, lift_mul h, Pairs.placed,
    z.1, z.2]
  rfl

theorem leading_merge (g : Pair n) (t : MergeTape m m) :
    (s 0).surgery g t = (Pairs.plan size (.merge g)).placed 0 (leading s p (.merge g) t) := by
  have z := Pairs.active size (.merge g)
  rw [Pairs.placed, z.1, z.2]
  rfl

theorem leading_read (hz : (s 0).mask = 0) (i : Fin n) (b : Target)
    (t : MemTape m m) (y : PatchWord m) :
    let e := Pairs.plan size (.read i b)
    (actual (s 0) p (.read i b)).op y * e.factor (fun k => s k.succ) 0 t =
      e.placed 0 (leading s p (.read i b) (t, y)) := by
  let e := Pairs.plan size (.read i b)
  have z : e (0, false) = i := Pairs.active size (.read i b)
  have h : i ≠ e (0, true) := z ▸ e.apart 0
  change _ * e.factor _ _ _ = e.placed _ _
  rw [Pairs.factor, Pairs.placed, Pairs.placed, z]
  exact install h (s (Fin.succ 0)) (s 0) hz p b t y

theorem reduce_single (e : Pairs n w) (f : Unit → RegOp n m → ℝ) :
    reduce (protect e (fun i => s i.succ) [0]) f =
      ∑ t, f () (e.factor (fun i => s i.succ) 0 t) := by
  rw [protect, reduce_seq, e.reduce_one (fun i => s i.succ) 0, protect]
  simp only [reduce_done, Matrix.one_mul]

theorem guarded (i : Fin n) (b : Target) (f : Unit → RegOp n m → ℝ) :
    let e := Pairs.plan size (.read i b)
    reduce (guards size s (.read i b)) f =
      ∑ u, ∑ t, f () (e.factor (fun i => s i.succ) 0 t * outer s e u) := by
  rw [guards, prior, reduce_guards]
  simp only [reduce_single]

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
