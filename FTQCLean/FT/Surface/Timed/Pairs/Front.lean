/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Timed.Pairs.Product
import FTQCLean.FT.Surface.Timed.Pairs.Joint

/-!
# Physical matrix and reported result of the active pair

The live inputs and every spectator have equal elapsed time. On a
read, the measured member of the first pair is consumed at the last
feedback pulse of that pair.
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

abbrev Front (m : ℕ) : Act n → Type
  | .gate .. => MemTape m m
  | .merge .. => MergeTape m m
  | .read .. => MemTape m m × PatchWord m

noncomputable instance finiteFront : (a : Act n) → Fintype (Front m a)
  | .gate .. => inferInstanceAs (Fintype (MemTape m m))
  | .merge .. => inferInstanceAs (Fintype (MergeTape m m))
  | .read .. => inferInstanceAs (Fintype (MemTape m m × PatchWord m))

noncomputable def report : (a : Act n) → Front m a → F2
  | .gate .., _ => 0
  | .merge .., t => Bell.parity t
  | .read .., t => Readout.decoded t.2

noncomputable def leading : (a : Act n) → Front m a → LocalOp m
  | .gate g .., t => (s 0).hold t * onL (g.matrix m)
  | .merge g, t => g.oriented ((s 0).join t)
  | .read _ dst, t => consumeAt (s (Fin.succ 0)) ((s 0).install p dst).ket t.1 t.2

noncomputable def parallel (a : Act n) (t : Front m a) (u : Fin w → MemTape m m) :=
  (Pairs.plan size a).simultaneous (leading s p a t)
    (fun i => (s i.succ.succ).hold (u i))

noncomputable def outer (e : Pairs n w) (u : Fin w → MemTape m m) :=
  e.product (fun i => s i.succ) Fin.succ u

theorem decomposition (a : Act n) (t : Front m a) (u : Fin w → MemTape m m) :
    parallel size s p a t u =
      (Pairs.plan size a).placed 0 (leading s p a t) * outer s (Pairs.plan size a) u :=
  Pairs.serialize _ _ _

theorem reduce_guards (e : Pairs n w) (l : List (Fin (w + 1))) (f : Unit → RegOp n m → ℝ) :
    reduce (protect e (fun i => s i.succ) (spectators w ++ l)) f =
      ∑ u : Fin w → MemTape m m, reduce (protect e (fun i => s i.succ) l)
        (fun _ U => f () (U * outer s e u)) :=
  e.reduce_all _ _ _ f

theorem reduce_outer (e : Pairs n w) (f : Unit → RegOp n m → ℝ) :
    reduce (protect e (fun i => s i.succ) (spectators w)) f =
      ∑ u, f () (outer s e u) := by
  have h := reduce_guards s e [] f
  simpa only [List.append_nil, protect, reduce_done, Matrix.one_mul] using h

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
