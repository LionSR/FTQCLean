/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Rolling.Decoder.Slice
import FTQCLean.FT.Surface.Rolling.Decoder.Fit

/-!
# Charging only the uncommitted data and reports

The prefix has the same cost for all continuations of a
particular solve. This cancellation holds on a failed or a
successful history.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling

open SurfaceComputation.Window FrameDem

variable {P Q : Type} [Fintype P] [Fintype Q] [DecidableEq Q]
  {T : ℕ} (H : Matrix Q P F2) (r : Fin (T + 1) → Q → F2)
  (i : ℕ) {f g : Fault P Q T → F2}

theorem frozen (h : (chart H T).Agrees i f g) (j : Fin (T + 2)) (hj : j.val < i) :
    data f j = data g j :=
  funext fun p => h (.inl (j, p)) hj

theorem frozen_frame (h : (chart H T).Agrees i f g) : prior i f = prior i g :=
  prior_eq i f (frozen H i h)

theorem frozen_flip (h : (chart H T).Agrees i f g) (j : Fin (T + 1)) (hj : j.val < i) :
    flip f j = flip g j :=
  funext fun c => h (.inr (j,c)) hj

theorem frozen_acc (h : (chart H T).Agrees i f g) (j : Fin (T + 1)) (hj : j.val < i) :
    acc f j.castSucc = acc g j.castSucc := by
  apply sum_congr rfl
  intro t ht
  exact frozen H i h _ (lt_of_le_of_lt (show t.val ≤ j.val from (mem_filter.mp ht).2) hj)

theorem keep (h : (chart H T).Agrees i f g) (e : Tracks H r i f) :
    Tracks H r i g := by
  intro j hj
  rw [← e j hj, FrameDem.record, FrameDem.record, frozen_acc H i h _ hj]
  simp only [flipE, Fin.val_castSucc, Fin.is_lt, ↓reduceDIte]
  rw [frozen_flip H i h _ hj]

def pastCost (f : Fault P Q T → F2) :=
  (∑ j : Fin (T + 2) with ¬ i ≤ j.val, hammingNorm (data f j)) +
  ∑ j : Fin (T + 1) with ¬ i ≤ j.val, hammingNorm (flip f j)

omit [DecidableEq Q] in
theorem accounting (f : Fault P Q T → F2) :
    hammingNorm f = pastCost i f + (work i f + readCost i f) := by
  rw [FrameDem.hammingNorm_eq, ← sum_filter_add_sum_filter_not _
    (fun j : Fin (T + 2) => i ≤ j.val), ← sum_filter_add_sum_filter_not _
    (fun j : Fin (T + 1) => i ≤ j.val)]
  unfold pastCost work readCost
  omega

theorem charge (h : (chart H T).Agrees i f g) (le : hammingNorm f ≤ hammingNorm g) :
    work i f + readCost i f ≤ work i g + readCost i g := by
  have p : pastCost i f = pastCost i g := by
    unfold pastCost
    congr 1
    · exact sum_congr rfl fun j hj =>
        congrArg _ (frozen H i h _ (lt_of_not_ge (mem_filter.mp hj).2))
    exact sum_congr rfl fun j hj =>
      congrArg _ (frozen_flip H i h _ (lt_of_not_ge (mem_filter.mp hj).2))
  rw [accounting i, accounting i g, p] at le
  exact Nat.le_of_add_le_add_left le

end LatticeSurgery.Seam.Parallel.Initialization.Rolling
