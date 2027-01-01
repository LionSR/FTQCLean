/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Initialization.Detector

/-!
# The sum after the last quiet round fits the footprint

A large discrepancy can be charged to all its data sites, even an
early one. For a small discrepancy only the suffix after a quiet
round will be used.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization

open FrameDem

namespace EndLayer

variable {P Q : Type} [Fintype P] [Fintype Q] [DecidableEq P] {T : ℕ}
  (g : Fault P Q T → F2)

omit [DecidableEq P] in
theorem prefix_size (i : Fin (T + 2)) : hammingNorm (acc g i) ≤ (F2.support g).card := by
  rw [F2.card_support, hammingNorm_eq]
  exact (norm_sum_le _ g).trans ((sum_le_sum_of_subset (filter_subset _ _)).trans
    (Nat.le_add_right _ _))

theorem part (I : Finset (Fin (T + 2)))
    (h : ∀ i ∈ I, late T (F2.support g).card i) :
    F2.support (∑ i ∈ I, data g i) ⊆ foot (F2.support g) := by
  intro p hp
  unfold foot
  split
  · exact mem_univ _
  rw [F2.mem_support, Finset.sum_apply] at hp
  obtain ⟨i, hi, nonzero⟩ := exists_ne_zero_of_sum_ne_zero hp
  exact mem_image.mpr ⟨(i, p), mem_filter.mpr ⟨mem_toLeft.mpr (F2.mem_support.mpr nonzero),
    h i hi⟩, rfl⟩

theorem whole {d : ℕ} (ht : T ≤ 4 * d ^ 2) (hd : d ≤ (F2.support g).card) :
    F2.support (final g) ⊆ foot (F2.support g) := by
  refine part _ _ fun i _ => ?_
  unfold late
  nlinarith

theorem tail (i : Fin (T + 1)) (hi : T ≤ i.val + (F2.support g).card) :
    F2.support (final g + acc g i.castSucc) ⊆ foot (F2.support g) := by
  have e := sum_filter_add_sum_filter_not univ (fun j => j ≤ i.castSucc) (data g)
  change acc g i.castSucc + _ = final g at e
  rw [← e, add_comm _ (acc _ _), ← add_assoc, F2.vec_add_self, zero_add]
  refine part _ _ fun j hj => ?_
  have a : i.val < j.val := lt_of_not_ge (mem_filter.mp hj).2
  unfold late
  nlinarith

end EndLayer

end LatticeSurgery.Seam.Parallel.Initialization
