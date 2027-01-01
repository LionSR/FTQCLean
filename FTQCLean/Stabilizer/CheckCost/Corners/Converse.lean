/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.Corners.Price

/-!
# Work converses with a fixed peak data load

The score assigned to all the exceptional sites is charged to
their actual work. This keeps the finite correction uniform in
the peak constraint. The argument applies to redundant lists
and to degenerate stabilizer codes.
-/

open Finset

namespace Symp.Checks.Corners

variable {D A B : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ] {g : κ → Symp ι F2} {U : Finset ι}

theorem Price.slope (h : Price D A B) : D * A ≤ 3 * B := by
  by_cases hd : D ≤ 4
  · have := Nat.mul_le_mul_right A hd
    linarith [h.four]
  have he := h.large D (by omega) le_rfl
  have hh : D ^ 2 * A ≤ 3 * ((3 + D ^ 2 / 3) * A) := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < D by omega)
  have hi := Nat.mul_le_mul_right B (Nat.sub_le D 3)
  linarith

theorem Price.basic (h : Price D A B) (U : Finset ι) {i : ι} (hd : siteLoad g i ≤ D) :
    A * #(supply g U i) ≤ B * siteLoad g i := by
  have h₁ : 3 * #(supply g U i) ≤ D * siteLoad g i := by
    have ht := supply_le g U i
    rw [sq, Nat.le_div_iff_mul_le (by decide), mul_comm _ 3] at ht
    exact ht.trans (Nat.mul_le_mul_right _ hd)
  linarith [Nat.mul_le_mul_left A h₁, Nat.mul_le_mul_right (siteLoad g i) h.slope]

private theorem Price.local_bound (h : Price D A B) (hu : Clean g U)
    {i : ι} (hd : siteLoad g i ≤ D) :
    (if i ∈ U then 3 * (A + B) else 0) + A * #(supply g U i) ≤
      B * siteLoad g i + (if i ∈ triangles g U then 3 * A else 0) := by
  by_cases hi : i ∈ U
  · simp only [hi, ↓reduceIte, triangles, mem_filter, true_and]
    rcases (clean_load hu hi).eq_or_lt with ht | ht
    · rw [← ht, supply_three hu hi ht.symm, ite_eq_left rfl]
      linarith
    rw [ite_eq_right ht.ne', add_zero]
    rcases (show 4 ≤ siteLoad g i from ht).eq_or_lt with he | he
    · rw [← he]
      linarith [h.four, Nat.mul_le_mul_left A (supply_four hi he.symm)]
    have ht' := h.large _ he hd
    rw [Nat.sub_mul] at ht'
    have hj : 3 * B ≤ siteLoad g i * B := Nat.mul_le_mul_right _ (by omega)
    have hk : (3 + siteLoad g i ^ 2 / 3) * A + 3 * B ≤ siteLoad g i * B := by omega
    linarith [Nat.mul_le_mul_left A (supply_le g U i)]
  simp only [hi, triangles, mem_filter, false_and, ↓reduceIte, zero_add, add_zero]
  exact h.basic _ hd

omit [DecidableEq κ] in
/-- **Cost with bounded peak.** Only the clean sites count in
the lower bound, all sites count in the work. -/
theorem Price.total (h : Price D A B) (hu : Clean g U)
    (ho : ∀ j k, form (g j) (g k) = 0) (hd : ∀ i, siteLoad g i ≤ D) :
    3 * (A + B) * #U ≤ B * ∑ j, weight (g j) := by
  classical
  have hh := sum_le_sum (s := univ) fun i _ => h.local_bound hu (hd i)
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter,
    filter_mem_eq_inter, filter_mem_eq_inter, univ_inter, univ_inter, sum_const, sum_const,
    smul_eq_mul, smul_eq_mul, ← mul_sum, ← mul_sum, sum_siteLoad] at hh
  linarith [Nat.mul_le_mul_left A (charge hu ho)]

omit [DecidableEq κ] in
/-- A three-interaction ceiling forces at least half the sites
to be exceptional. -/
theorem at_most_three (hu : Clean g U) (ho : ∀ j k, form (g j) (g k) = 0)
    (hd : ∀ i, siteLoad g i ≤ 3) : 2 * #U ≤ Fintype.card ι := by
  classical
  have ht : triangles g U = U := filter_true_of_mem
    fun i hi => (hd i).antisymm (clean_load hu hi)
  have hh := charge hu ho
  rw [ht, ← sum_add_sum_compl U, sum_eq_zero (fun i hi =>
    supply_three hu hi ((hd i).antisymm (clean_load hu hi))), zero_add] at hh
  have h₁ (i : ι) : #(supply g U i) ≤ 3 :=
    (supply_le g U i).trans (by have := Nat.pow_le_pow_left (hd i) 2; omega)
  have h₂ := sum_le_card_nsmul Uᶜ (fun i => #(supply g U i)) 3 (fun _ _ => h₁ _)
  rw [card_compl, smul_eq_mul] at h₂
  omega

end Symp.Checks.Corners

open Symp Symp.Checks Symp.Checks.Corners

namespace StabCode

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
  {S : StabCode ι} {M : κ → Pauli ι} {D A B : ℕ}

private theorem sublist_cap {α : Type*} [Fintype α] (f : α ↪ κ)
    (h : ∀ i, #(univ.filter fun j => i ∈ (M j).support) ≤ D) (i : ι) :
    siteLoad (fun j => (M (f j)).toSymp) i ≤ D := by
  classical
  apply le_trans _ (h i)
  rw [siteLoad, ← card_map (f := f)]
  exact card_le_card fun j hj => by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hj
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hk).2⟩

/-- The finite correction is twice the actual rank. -/
theorem IsGeneratedBy.capped_cost (hM : S.IsGeneratedBy M) (hd : S.DistGE 3)
    (h : Price D A B) (hc : ∀ i, #(univ.filter fun j => i ∈ (M j).support) ≤ D) :
    3 * (A + B) * (Fintype.card ι - 2 * S.rank) ≤ B * ∑ j, (M j).weight := by
  obtain ⟨e, he, hw⟩ := hM.exists_basis_embedding
  obtain ⟨U, hu, hr⟩ := he.many_clean hd
  have hh := h.total hu (fun j k => isIsotropic_iff.mp S.isIsotropic_hat _
    (toSymp_mem_hat (he.isGeneratedBy.mem j)) _ (toSymp_mem_hat (he.isGeneratedBy.mem k)))
    (sublist_cap e hc)
  exact (Nat.mul_le_mul_left _ (show Fintype.card ι - 2 * S.rank ≤ #U by omega)).trans
    (hh.trans (Nat.mul_le_mul_left _ hw))

/-- **The peak cannot fall to three at high rate**, irrespective
of commutation cancellations on degenerate sites. -/
theorem IsGeneratedBy.three_cap (hM : S.IsGeneratedBy M) (hd : S.DistGE 3)
    (hc : ∀ i, #(univ.filter fun j => i ∈ (M j).support) ≤ 3) :
    Fintype.card ι ≤ 4 * S.rank := by
  obtain ⟨e, he, _⟩ := hM.exists_basis_embedding
  obtain ⟨U, hu, hr⟩ := he.many_clean hd
  have hh := at_most_three hu (fun j k => isIsotropic_iff.mp S.isIsotropic_hat _
    (toSymp_mem_hat (he.isGeneratedBy.mem j)) _ (toSymp_mem_hat (he.isGeneratedBy.mem k)))
    (sublist_cap e hc)
  omega

end StabCode
