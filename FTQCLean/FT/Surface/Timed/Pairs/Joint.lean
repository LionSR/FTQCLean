/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Timed.Pairs.Detector

/-!
# An order-independent layer of Kraus matrices

Assign one local matrix to each member of a perfect matching. Every
permutation gives exactly the same physical register matrix.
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

variable {n w m : ℕ}
namespace Pairs

variable (e : Pairs n w)

noncomputable def joint (f : Fin (w + 1) → LocalOp m)
    (l : List (Fin (w + 1))) : RegOp n m :=
  (l.map fun i => e.placed i (f i)).prod

theorem order (f : Fin (w + 1) → LocalOp m) {l r : List (Fin (w + 1))} (h : l.Perm r) :
    e.joint f l = e.joint f r := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [joint, List.map_cons, List.prod_cons] at ih ⊢; rw [ih]
  | swap i j l =>
    by_cases he : i = j
    · subst i
      rfl
    simp only [joint, List.map_cons, List.prod_cons, ← Matrix.mul_assoc]
    rw [e.commute he (f i) (f j) |>.eq]
  | trans _ _ a b => exact a.trans b

noncomputable def simultaneous (A : LocalOp m) (B : Fin w → LocalOp m) : RegOp n m :=
  e.joint (Fin.cons A B) (List.finRange (w + 1))

theorem unordered (A : LocalOp m) (B : Fin w → LocalOp m) (l : List (Fin (w + 1)))
    (h : l.Perm (List.finRange (w + 1))) :
    e.simultaneous A B = e.joint (Fin.cons A B) l :=
  e.order _ h.symm

theorem serialize (A : LocalOp m) (B : Fin w → LocalOp m) :
    e.simultaneous A B =
      e.placed 0 A * ((List.finRange w).reverse.map fun i => e.placed i.succ (B i)).prod := by
  have h : (0 :: (List.finRange w).reverse.map Fin.succ).Perm (List.finRange (w + 1)) := by
    rw [List.finRange_succ]
    exact .cons _ ((List.reverse_perm _).map _)
  rw [e.unordered A B _ h]
  simp [joint, Function.comp_def]

end Pairs

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
