/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.Boltzmann.Tilt
import FTQCLean.FT.Noise.TailBounds.ProductMoment

/-!
# Large tilts are extremized by repetition

Let `w i ≤ z i ≤ 1` be defect odds. Beyond the transition
`u i * z i ^ 2 = 1` at every site, the sharp universal product moment
is that of a single repeated bit with odds `∏ i, z i`. Sites outside a
region of interest can be left alone by setting both `z i` and `u i`
to one there.
-/

open Finset

namespace F2.Boltzmann

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {z w u : κ → ℝ}

private theorem reciprocal_pattern (D : AddSubgroup (κ → F2)) (hw : ∀ i, 0 ≤ w i)
    (hle : ∀ i, w i ≤ z i) (hz : ∀ i, 0 < z i) (hz' : ∀ i, z i ≤ 1) (A : Finset κ) :
    (∏ i, z i) * (∑ y with ∀ i ∈ A, y i = 1,
      prob D w y * weight (fun i => (z i ^ 2)⁻¹) y) ≤
        ∑ y with ∀ i ∈ A, y i = 0, prob D w y := by
  let c (i : κ) := (z i ^ 2)⁻¹
  have hc (i) : 1 ≤ c i := by
    rw [show c i = (z i ^ 2)⁻¹ from rfl, one_le_inv₀ (pow_pos (hz i) _)]
    exact pow_le_one₀ (hz i).le (hz' i)
  have ht (i) : c i * w i ^ 2 ≤ 1 := by
    rw [show c i = (z i ^ 2)⁻¹ from rfl, inv_mul_le_iff₀ (pow_pos (hz i) _), mul_one]
    exact pow_le_pow_left₀ (hw i) (hle i) 2
  have h := tilt_pattern_le D hw hc ht A 1
  simp only [Pi.one_apply, ne_eq, one_ne_zero, not_false_eq_true, filter_true] at h
  refine (mul_le_mul_of_nonneg_left h (prod_pos fun i _ => hz i).le).trans ?_
  rw [← mul_assoc]
  refine mul_le_of_le_one_left (sum_nonneg fun y _ => prob_nonneg D hw y) ?_
  rw [← prod_mul_prod_compl A z, mul_mul_mul_comm, ← prod_mul_distrib, ← prod_mul_distrib]
  have hc₀ (i) : 0 ≤ c i := zero_le_one.trans (hc i)
  refine (mul_le_of_le_one_left (prod_nonneg fun i _ => by
    have := hw i; have := hc₀ i; have := hz i; positivity) ?_).trans ?_
  · refine prod_le_one₀ (fun i _ => by have := hw i; have := hc₀ i; have := hz i; positivity)
      fun i _ => ?_
    have := hz i
    unfold c
    field_simp
    exact hle i
  · refine prod_le_one₀ (fun i _ => by have := hw i; have := hc₀ i; have := hz i; positivity)
      fun i _ => ?_
    have := hz i
    have := hw i
    unfold c
    field_simp
    linarith [mul_nonneg (sub_nonneg.2 (hz' i)) (sub_nonneg.2 (hle i))]

/-- At reciprocal tilt, a nonempty joint inclusion cannot use the
mass at all zeros. These two events provide the two terms on the left. -/
private theorem reciprocal_superset (D : AddSubgroup (κ → F2)) (hw : ∀ i, 0 ≤ w i)
    (hle : ∀ i, w i ≤ z i) (hz : ∀ i, 0 < z i) (hz' : ∀ i, z i ≤ 1) (A : Finset κ) :
    let Z := ∏ i, z i
    (1 + Z) * Z * (∑ y with ∀ i ∈ A, y i = 1,
      prob D w y * weight (fun i => (z i ^ 2)⁻¹) y) ≤ 1 + if A = ∅ then Z else 0 := by
  intro Z
  have h := reciprocal_pattern D hw hle hz hz' A
  by_cases he : A = ∅
  · subst A
    rw [mul_assoc, ite_eq_left rfl]
    have hp : 0 < Z := prod_pos fun i _ => hz i
    apply mul_le_of_le_one_right (by positivity)
    exact h.trans_eq (by simp [sum_prob D hw])
  rw [ite_eq_right he, add_zero, add_mul, one_mul, add_mul]
  have hu (y : κ → F2) : Z * Z * weight (fun i => (z i ^ 2)⁻¹) y ≤ 1 := by
    rw [← sq, show Z = ∏ i, z i from rfl, ← prod_pow, weight, ← prod_mul_distrib]
    refine prod_le_one₀ (fun i _ => by split <;> positivity) fun i _ => ?_
    have hi := hz i
    split
    · rw [mul_one]
      exact pow_le_one₀ hi.le (hz' i)
    rw [mul_inv_cancel₀ (by positivity)]
  have heq := sum_filter_add_sum_filter_not univ (fun y => ∀ i ∈ A, y i = 0) (prob D w)
  refine (add_le_add h ?_).trans_eq (heq.trans (sum_prob D hw))
  · rw [Finset.mul_sum]
    refine le_trans (sum_le_sum fun y _ => ?_)
      (sum_le_sum_of_subset_of_nonneg ?_ fun y _ _ => prob_nonneg D hw y)
    · rw [mul_left_comm]
      exact mul_le_of_le_one_right (prob_nonneg D hw y) (hu y)
    intro y hy
    obtain ⟨i, hi⟩ := ne_empty_iff_nonempty.1 he
    exact mem_filter.2 ⟨mem_univ _, fun h₀ =>
      one_ne_zero (((mem_filter.1 hy).2 i hi).symm.trans (h₀ i hi))⟩

/-- **Repetition bound.** This covers unequal defect odds and arbitrary
site-dependent tilts above their transitions. The right side is attained
at `w = z` on the binary repetition subgroup. -/
theorem moment_prod_le_repetition (D : AddSubgroup (κ → F2)) (hw : ∀ i, 0 ≤ w i)
    (hle : ∀ i, w i ≤ z i) (hz' : ∀ i, z i ≤ 1) (hu : ∀ i, 1 ≤ u i * z i ^ 2) :
    ∑ y, prob D w y * weight u y ≤ (1 + ∏ i, u i * z i) / (1 + ∏ i, z i) := by
  have hz (i) : 0 < z i := by
    refine lt_of_le_of_ne ((hw i).trans (hle i)) fun he => ?_
    have hi := hu i
    exact not_le.mpr zero_lt_one (by simpa [← he] using hi : (1 : ℝ) ≤ 0)
  let p (y : κ → F2) := prob D w y * weight (fun i => (z i ^ 2)⁻¹) y
  let X (y : κ → F2) := univ.filter fun i => y i = 1
  let f (i : κ) := u i * z i ^ 2 - 1
  let Z := ∏ i, z i
  have hp : 0 < Z := prod_pos fun i _ => hz i
  have h₁ (A : Finset κ) :
      (1 + Z) * Z * (∑ y with A ⊆ X y, p y) ≤ 1 + if A = ∅ then Z else 0 := by
    have hA (y) : A ⊆ X y ↔ ∀ i ∈ A, y i = 1 := by simp [X, subset_iff]
    simp_rw [hA]
    exact reciprocal_superset D hw hle hz hz' A
  have h₂ (y : κ → F2) : prob D w y * weight u y =
      p y * ∏ i, (1 + if i ∈ X y then f i else 0) := by
    rw [show p y = _ from rfl, mul_assoc]
    congr 1
    rw [weight, weight, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    have hi := hz i
    rcases F2.eq_zero_or_eq_one (y i) with h | h <;> simp [X, h, f]
    field_simp
  have h₃ : ∑ A ∈ univ.powerset, (1 + if A = ∅ then Z else 0) * ∏ i ∈ A, f i =
      Z * (1 + ∏ i, u i * z i) := by
    simp only [add_mul, one_mul, ite_mul, zero_mul, sum_add_distrib, sum_ite_eq',
      mem_powerset, empty_subset, ↓reduceIte, prod_empty, mul_one, ← prod_one_add]
    rw [mul_add, mul_one, add_comm, show Z = ∏ i, z i from rfl, ← prod_mul_distrib]
    congr 1
    refine prod_congr rfl fun i _ => ?_
    unfold f
    ring
  rw [le_div_iff₀' (by positivity)]
  apply le_of_mul_le_mul_left _ hp
  simp_rw [h₂]
  rw [prod_moment_eq, ← mul_assoc, mul_comm Z (1 + _), Finset.mul_sum, ← h₃]
  refine sum_le_sum fun A _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h₁ A) (prod_nonneg fun i _ => sub_nonneg.2 (hu i))

end F2.Boltzmann
