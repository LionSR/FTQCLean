/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Symplectic.Weight

/-!
# Splitting symplectic errors by weight

The weight of a sum is subadditive. Conversely, an error of weight
at most the sum of two budgets splits into two errors fitting the
individual budgets. The one-site vectors allow both Pauli labels to
be present at the same site.
-/

open Finset

namespace Symp

variable {ι μ K : Type*} [Fintype ι]

theorem weight_sum_le [AddCommMonoid K] [DecidableEq K] (s : Finset μ) (p : μ → Symp ι K) :
    weight (∑ i ∈ s, p i) ≤ ∑ i ∈ s, weight (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (weight_add_le _ _).trans (Nat.add_le_add_left ih _)

theorem exists_add_of_weight_le_add [CommRing K] [DecidableEq K] {p q : ℕ} {v : Symp ι K}
    (hv : weight v ≤ p + q) :
    ∃ u w, weight u ≤ p ∧ weight w ≤ q ∧ u + w = v := by
  classical
  obtain ⟨I, hi, hc⟩ := exists_subset_card_eq (min_le_right q (support v).card)
  let w := restrict (I : Set ι) v
  refine ⟨v - w, w, ?_, ?_, sub_add_cancel _ _⟩
  · refine (card_le_card (t := support v \ I) ?_).trans ?_
    · intro i h
      by_cases hii : i ∈ I
      · simp [w, hii] at h
      · exact mem_sdiff.2 ⟨by simpa [w, hii] using h, hii⟩
    · rw [card_sdiff_of_subset hi, hc]
      unfold weight at hv
      omega
  · exact (card_le_card (mem_supported_iff.1
      (restrict_mem_supported (I : Set ι) v))).trans (hc.le.trans (min_le_left _ _))

section Single

variable [DecidableEq ι]

/-- A single Pauli label. Its two entries may both vanish. -/
def single [Zero K] (i : ι) (a b : K) : Symp ι K := mk (Pi.single i a) (Pi.single i b)

theorem support_single_subset [Zero K] [DecidableEq K] (i : ι) (a b : K) :
    support (single i a b) ⊆ {i} := by
  intro j hj
  by_contra hn
  simp [single, show j ≠ i by simpa using hn] at hj

theorem weight_single_le [Zero K] [DecidableEq K] (i : ι) (a b : K) :
    weight (single i a b) ≤ 1 :=
  (card_le_card (support_single_subset i a b)).trans (card_singleton _).le

theorem exists_single [Zero K] [DecidableEq K] {v : Symp ι K} (h : weight v = 1) :
    ∃ i a b, (a ≠ 0 ∨ b ≠ 0) ∧ v = single i a b := by
  obtain ⟨i, hi⟩ := card_eq_one.1 h
  refine ⟨i, v (.inl i), v (.inr i), mem_support.1 (by simp [hi]), ?_⟩
  have hn (j : ι) (hj : j ≠ i) := notMem_support.1 (show j ∉ support v by simp [hi, hj])
  funext k
  rcases k with j | j <;> by_cases hj : j = i
  · simp [hj, single]
  · simpa [single, hj] using (hn j hj).1
  · simp [hj, single]
  · simpa [single, hj] using (hn j hj).2

theorem form_single [CommRing K] [CharP K 2] (i : ι) (a b : K) (v : Symp ι K) :
    form (single i a b) v = b * x v i + a * z v i := by
  simp [single, form_apply, CharTwo.sub_eq_add]

end Single

end Symp
