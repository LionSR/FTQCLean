/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Timed.Pairs.Leading

/-!
# Serialization agrees with the concurrent register instrument

The law is tested against every real function of the observed bit
and the full physical Kraus matrix. All read, merge and spectator
records are summed even on seeds for which decoding fails.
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

theorem concurrent (hz : (s 0).mask = 0) (a : Act n) (f : F2 → RegOp n m → ℝ) :
    reduce (layer size s p a) f =
      ∑ u, ∑ t : Front m a, f (report a t) (parallel size s p a t u) := by
  rw [layer, reduce_seq]
  cases a with
  | gate g i j h =>
    rw [guards, show prior w (.gate g i j h) = spectators w from rfl, reduce_outer]
    refine sum_congr rfl fun u _ => ?_
    refine sum_congr rfl fun t _ => ?_
    have h₁ := congrArg (· * outer s (Pairs.plan size (.gate g i j h)) u)
      (leading_gate size s p g i j h t)
    exact congrArg (f 0) (h₁.trans (decomposition size s p (.gate g i j h) t u).symm)
  | merge g =>
    rw [guards, show prior w (.merge g) = spectators w from rfl, reduce_outer]
    refine sum_congr rfl fun u _ => ?_
    refine sum_congr rfl fun t _ => ?_
    have h₁ := congrArg (· * outer s (Pairs.plan size (.merge g)) u)
      (leading_merge size s p g t)
    exact congrArg (f (Bell.parity t)) (h₁.trans (decomposition size s p (.merge g) t u).symm)
  | read i b =>
    rw [guarded]
    refine sum_congr rfl fun u _ => ?_
    change _ = ∑ t : MemTape m m × PatchWord m,
      f (report (.read i b) t) (parallel size s p (.read i b) t u)
    conv_rhs => rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun t _ => ?_
    refine sum_congr rfl fun y _ => ?_
    let e := Pairs.plan size (.read i b)
    have h₁ := congrArg (· * outer s e u) (leading_read size s p hz i b t y)
    have h₂ := (decomposition size s p (.read i b) (t, y) u).symm
    have h₃ := Matrix.mul_assoc ((actual (s 0) p (.read i b)).op y)
      (e.factor (fun k => s k.succ) 0 t) (outer s e u)
    exact congrArg (f (Readout.decoded y)) (h₃.symm.trans (h₁.trans h₂))

noncomputable def evalParallel (a : Act n) (C : Bell.Follow n m) (ψ : SurfReg n m → ℂ) :=
  ∑ u, ∑ t : Front m a, C (report a t) (parallel size s p a t u *ᵥ ψ)

theorem execute_parallel (hz : (s 0).mask = 0) (a : Act n)
    (C : Bell.Follow n m) (ψ : SurfReg n m → ℂ) :
    (instrument (layer size s p a)).eval C ψ = evalParallel size s p a C ψ :=
  concurrent size s p hz a fun b U => C b (U *ᵥ ψ)

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
