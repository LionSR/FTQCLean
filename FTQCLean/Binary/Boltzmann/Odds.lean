/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.Boltzmann.Weights

/-!
# Thermal odds of a prescribed local syndrome

With redundant checks, forcing several bits to one can be more
likely than for independent bits. The odds relative to all zeros
are still bounded by the product of the local Boltzmann factors.
Compare arXiv:2412.13248, discussion after Remark S IV.5.
-/

open Finset

namespace F2.Boltzmann

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {u w : κ → ℝ}

open Classical in
private theorem pattern_mass (D : AddSubgroup (κ → F2)) (w u : κ → ℝ)
    (A : Finset κ) (b : κ → F2) :
    let q := fun i => u i * w i
    let x := fun i => if i ∈ A then b i else 0
    let v := fun i => if i ∈ A then 0 else q i
    ∑ y with ∀ i ∈ A, y i = b i, prob D w y * weight u y =
      (∏ i ∈ A with b i ≠ 0, q i) * (∑ y : D, weight v (x + y)) / partition D w := by
  intro q x v
  have he : (∏ i ∈ A with b i ≠ 0, q i) = weight q x := by
    rw [prod_filter, weight]
    have hh := prod_ite_mem univ A (fun i => if b i ≠ 0 then q i else 1)
    rw [univ_inter] at hh
    rw [← hh]
    refine prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ A <;> simp [x, hi]
  have hh (y : κ → F2) : weight q y * (if ∀ i ∈ A, y i = b i then 1 else 0) =
      weight q x * weight v (x + y) := by
    split_ifs with h
    · rw [mul_one, weight, weight, weight, ← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ A
      · simp [x, hi, h i hi, F2.add_self]
      · simp [x, v, hi]
    · push Not at h
      obtain ⟨i, hi, hn⟩ := h
      have hz : x i + y i ≠ 0 := by
        intro haa
        rw [add_eq_zero_iff_eq_neg, F2.neg_eq] at haa
        exact hn (by simpa [x, hi] using haa.symm)
      have hf : weight v (x + y) = 0 := prod_eq_zero (mem_univ i) (by simp [hz, v, hi])
      rw [hf, mul_zero, mul_zero]
  rw [he, mul_sum]
  simp_rw [← hh]
  have hq (y : κ → F2) : weight q y = weight w y * weight u y :=
    (weight_mul u w y).trans (mul_comm _ _)
  simp_rw [hq, mul_assoc]
  rw [← sum_prob_mul D w (fun y => weight u y * (if ∀ i ∈ A, y i = b i then 1 else 0))]
  simp [sum_filter]

/-- **Simultaneous pinning and tilting.** Forcing a pattern costs its
tilted weight relative to zeros. The remaining coordinates cost at
most the unconstrained product ratio, even with redundant checks. -/
theorem tilt_pattern_le (D : AddSubgroup (κ → F2)) (hw : ∀ i, 0 ≤ w i)
    (hu : ∀ i, 1 ≤ u i) (hv : ∀ i, u i * w i ^ 2 ≤ 1)
    (A : Finset κ) (b : κ → F2) :
    ∑ y with ∀ i ∈ A, y i = b i, prob D w y * weight u y ≤
      (∏ i ∈ A with b i ≠ 0, u i * w i) * (∏ i ∈ Aᶜ, (1 + u i * w i) / (1 + w i)) *
        ∑ y with ∀ i ∈ A, y i = 0, prob D w y := by
  classical
  let x := fun i => if i ∈ A then b i else 0
  let v := fun i => if i ∈ A then 0 else w i
  let q := fun i => if i ∈ A then 0 else u i * w i
  have hn (i) : 0 ≤ v i := by unfold v; split <;> simp [hw]
  have hl (i) : v i ≤ q i := by
    unfold v q
    split
    · exact le_rfl
    exact le_mul_of_one_le_left (hw i) (hu i)
  have hq (i) : q i * v i ≤ 1 := by
    unfold v q
    split
    · simp
    simpa [mul_assoc, sq] using hv i
  have hh := shifted_partition_le D x hn hl hq
  have hf : 0 < ∏ i, (1 + v i) := prod_pos fun i _ => add_pos_of_pos_of_nonneg one_pos (hn i)
  have hg : 0 < ∏ i, (1 + q i) := prod_pos fun i _ =>
    add_pos_of_pos_of_nonneg one_pos ((hn i).trans (hl i))
  have he : (∏ i ∈ Aᶜ, (1 + u i * w i) / (1 + w i)) =
      (∏ i, (1 + q i)) / ∏ i, (1 + v i) := by
    rw [← prod_div_distrib, ← univ_inter Aᶜ, ← prod_ite_mem]
    exact prod_congr rfl fun i _ => by by_cases hi : i ∈ A <;> simp [hi, q, v]
  have h₀ := pattern_mass D w 1 A 0
  simp only [Pi.zero_apply, Pi.one_apply, one_mul, ite_self, ne_eq, not_true_eq_false,
    filter_false, prod_empty, show (fun _ : κ => (0 : F2)) = 0 from rfl, zero_add,
    show ∀ y : κ → F2, weight 1 y = 1 by simp [weight], mul_one] at h₀
  have hp : (∑ y : D, weight q (x + y)) ≤
      ((∏ i, (1 + q i)) / ∏ i, (1 + v i)) * partition D v := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hf, mul_comm _ (partition D v)]
    exact (div_le_div_iff₀ hg hf).1 hh
  rw [pattern_mass, h₀, he, ← mul_div_assoc, mul_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp
    (prod_nonneg fun i _ => mul_nonneg (zero_le_one.trans (hu i)) (hw i))) (partition_pos D hw).le

/-- **Pattern odds.** This controls extended events fixing a subset
of checks and summing over every completion. It holds for any binary
subgroup, with no independence assumption. -/
theorem pattern_le (D : AddSubgroup (κ → F2)) (hw : ∀ i, 0 ≤ w i)
    (hw' : ∀ i, w i ≤ 1) (A : Finset κ) (b : κ → F2) :
    ∑ y with ∀ i ∈ A, y i = b i, prob D w y ≤
      (∏ i ∈ A with b i ≠ 0, w i) * ∑ y with ∀ i ∈ A, y i = 0, prob D w y := by
  have hh := tilt_pattern_le D hw (u := 1) (fun _ => le_rfl)
    (fun i => by simpa [sq] using (mul_le_of_le_one_right (hw i) (hw' i)).trans (hw' i)) A b
  have hn (i) : 1 + w i ≠ 0 := (add_pos_of_pos_of_nonneg one_pos (hw i)).ne'
  simpa [show ∀ y : κ → F2, weight 1 y = 1 by simp [weight], hn] using hh

end F2.Boltzmann
