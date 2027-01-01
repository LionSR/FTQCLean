/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.Preparation.Trace

/-!
# A lower bound against every matching preparation history

A competitor may have a nonzero last data error and an arbitrary
free first offset. Translate both to a path. Its cost can only fall.
There is no assumption on consistency of the incoming noise.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization

namespace Trellis

open FrameDem Detector

variable {P Q : Type} [Fintype P] [Fintype Q] {T : ℕ}
    (A : Checks P Q) (known : Bool) (r : Trace Q T) (g : Fault P Q T → F2)

theorem recover_offset [DecidableEq Q]
    (h : (dem A.H known T).H *ᵥ g = changes known r) :
    Matches A.H known g (r 0 + FrameDem.record A.H g 0) r := by
  have pad_eq (i : Fin (T + 1)) : pad r i.castSucc = r i := by
    simp only [pad, Fin.val_castSucc, Fin.is_lt, ↓reduceDIte]
  constructor
  · intro k
    subst known
    have e : FrameDem.record A.H g 0 = r 0 := by
      funext c
      have eq := congrFun h (0, c)
      simpa [Detector.row, changes, use, detect, pad] using eq
    rw [e, F2.vec_add_self]
  intro i
  induction i using Fin.induction with
  | zero =>
    change r 0 = FrameDem.record A.H g 0 + _
    rw [add_comm (FrameDem.record A.H g 0), add_assoc, F2.vec_add_self, add_zero]
  | succ i ih =>
    have e : FrameDem.record A.H g i.succ.castSucc + FrameDem.record A.H g i.castSucc.castSucc =
        r i.succ + r i.castSucc := by
      funext c
      have eq := congrFun h (i.succ.castSucc, c)
      rw [Detector.row, changes, ite_eq_left (by simp [use]), ite_eq_left (by simp [use]),
        detect, detect, dite_eq_right (by simp), dite_eq_right (by simp)] at eq
      rw [← pad_eq i.succ, ← pad_eq i.castSucc]
      exact eq
    rw [ih, ← add_assoc, add_right_comm (r i.succ)] at e
    rw [add_right_cancel e, add_assoc, F2.vec_add_self, add_zero]

theorem normalize {v : Word Q} (h : Matches A.H known g v r) (i : Fin (T + 1)) :
    raw known r i = FrameDem.record A.H g i.castSucc + offset known (FrameDem.record A.H g 0) := by
  rw [raw, h.2 i, h.2 0, Fin.castSucc_zero]
  cases known with
  | true =>
    have z := h.1 rfl
    simp [z, offset]
  | false =>
    simp only [offset, Bool.false_eq_true, ↓reduceIte]
    rw [add_add_add_comm, F2.vec_add_self, add_zero]

def track (i : Fin (T + 1)) : Word P :=
  acc g i.castSucc + A.gauge known (FrameDem.record A.H g 0)

theorem jump_track (i : Fin (T + 1)) :
    hammingNorm (jump known (track A known g) i) ≤ hammingNorm (data g i.castSucc) := by
  cases i using Fin.cases with
  | zero => cases known <;> simp [track, jump, Checks.gauge, acc_zero]
  | succ i =>
    simp only [jump, Fin.cases_succ, track, FrameDem.acc_succ]
    rw [add_add_add_comm, F2.vec_add_self, add_zero, add_assoc, F2.vec_add_self, add_zero]

theorem discrepancy_track {v : Word Q} (h : Matches A.H known g v r) (i : Fin (T + 1)) :
    discrepancy A known r (track A known g) i = flip g i := by
  rw [discrepancy, normalize A known r g h, track, Matrix.mulVec_add, gauge_eq, record_eq,
    add_add_add_comm, F2.vec_add_self, add_zero, add_comm, ← add_assoc, F2.vec_add_self, zero_add]

theorem track_cost {v : Word Q} (h : Matches A.H known g v r) :
    prefixCost A known r (track A known g) (Fin.last _) ≤ hammingNorm g := by
  rw [FrameDem.hammingNorm_eq, Fin.sum_univ_castSucc, add_right_comm, ← sum_add_distrib,
    cost_last]
  refine le_trans (sum_le_sum ?_) (Nat.le_add_right _ _)
  intro i _
  rw [bill, discrepancy_track A known r g h]
  exact Nat.add_le_add_right (jump_track A known g i) _

end Trellis

end LatticeSurgery.Seam.Parallel.Initialization
