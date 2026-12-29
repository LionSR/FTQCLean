/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.Boltzmann

/-!
# Thermal odds of a prescribed local syndrome

With redundant checks, forcing several bits to one can be more
likely than for independent bits. The odds relative to all zeros
are still bounded by the product of the local Boltzmann factors.
Compare arXiv:2412.13248, discussion after Remark S IV.5.
-/

open Finset

namespace F2.Boltzmann

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {w : κ → ℝ}

open Classical in
private theorem pattern_mass (D : AddSubgroup (κ → F2)) (w : κ → ℝ)
    (A : Finset κ) (b : κ → F2) :
    let x := fun i => if i ∈ A then b i else 0
    let v := fun i => if i ∈ A then 0 else w i
    ∑ y with ∀ i ∈ A, y i = b i, prob D w y =
      (∏ i ∈ A with b i ≠ 0, w i) * (∑ y : D, weight v (x + y)) / partition D w := by
  intro x v
  have he : (∏ i ∈ A with b i ≠ 0, w i) = weight w x := by
    rw [prod_filter, weight]
    have hh := prod_ite_mem univ A (fun i => if b i ≠ 0 then w i else 1)
    rw [univ_inter] at hh
    rw [← hh]
    refine prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ A <;> simp [x, hi]
  have hh (y : κ → F2) : weight w y * (if ∀ i ∈ A, y i = b i then 1 else 0) =
      weight w x * weight v (x + y) := by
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
  rw [← sum_prob_mul D w (fun y => if ∀ i ∈ A, y i = b i then 1 else 0)]
  simp [sum_filter]

/-- **Pattern odds.** This controls extended events fixing a subset
of checks and summing over every completion. It holds for any binary
subgroup, with no independence assumption. -/
theorem pattern_le (D : AddSubgroup (κ → F2)) (hw : ∀ i, 0 ≤ w i)
    (hw' : ∀ i, w i ≤ 1) (A : Finset κ) (b : κ → F2) :
    ∑ y with ∀ i ∈ A, y i = b i, prob D w y ≤
      (∏ i ∈ A with b i ≠ 0, w i) * ∑ y with ∀ i ∈ A, y i = 0, prob D w y := by
  classical
  let x := fun i => if i ∈ A then b i else 0
  let v := fun i => if i ∈ A then 0 else w i
  have hv (i) : 0 ≤ v i := by unfold v; split <;> simp [hw]
  have hv' (i) : v i ≤ 1 := by unfold v; split <;> simp [hw']
  have hf : 0 < ∏ i, (1 + v i) := prod_pos fun i _ => add_pos_of_pos_of_nonneg one_pos (hv i)
  have h := (div_le_div_iff_of_pos_right hf).1
    (shifted_partition_le D x hv (fun i => le_rfl) hv')
  have h₀ := pattern_mass D w A 0
  simp only [Pi.zero_apply, ite_self, ne_eq, not_true_eq_false, filter_false, prod_empty,
    one_mul, show (fun _ : κ => (0 : F2)) = 0 from rfl, zero_add] at h₀
  rw [pattern_mass, h₀, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h
    (prod_nonneg fun i _ => hw i)) (partition_pos D hw).le

end F2.Boltzmann
