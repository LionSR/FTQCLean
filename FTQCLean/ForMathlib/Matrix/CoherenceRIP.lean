/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Matrix.WelchBound

/-!
# Restricted isometry from coherence

`A` satisfies the **restricted isometry property** of order `s` with constant `δ` if
`(1 - δ) ‖x‖₂² ≤ ‖A x‖₂² ≤ (1 + δ) ‖x‖₂²` for every `s`-sparse `x`.

* `norm_sq_mulVec`: `‖A x‖² = ∑_{j,k} ⟨a_j, a_k⟩ x_j x_k`;
* `abs_norm_sq_sub_le`: with unit columns and coherence `μ`,
  `|‖A x‖² - ‖x‖²| ≤ μ (‖x‖₁² - ‖x‖₂²)`;
* `rip_of_coherence` (**Gershgorin bound**): `A` has the RIP of order `s` with constant
  `δ_s ≤ (s - 1) μ`, since `‖x‖₁² ≤ s ‖x‖₂²` for `s`-sparse `x`.

## References

* S. Foucart, H. Rauhut, *A Mathematical Introduction to Compressive Sensing*, Prop. 6.2.
-/

open Finset Matrix

namespace NullSpaceProperty

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The restricted isometry property. -/
def RIP (A : Matrix m n ℝ) (s : ℕ) (δ : ℝ) : Prop :=
  ∀ x : n → ℝ, Sparse s x →
    (1 - δ) * ∑ j, x j ^ 2 ≤ ∑ i, (A *ᵥ x) i ^ 2 ∧ ∑ i, (A *ᵥ x) i ^ 2 ≤ (1 + δ) * ∑ j, x j ^ 2

theorem norm_sq_mulVec (A : Matrix m n ℝ) (x : n → ℝ) :
    ∑ i, (A *ᵥ x) i ^ 2 = ∑ j, ∑ k, gram A j k * x j * x k := by
  simp only [mulVec, dotProduct, sq, sum_mul, mul_sum, gram]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun i _ => by ring

theorem abs_norm_sq_sub_le {A : Matrix m n ℝ} {μ : ℝ}
    (hdiag : ∀ j, gram A j j = 1) (hcoh : ∀ j k, j ≠ k → |gram A j k| ≤ μ) (x : n → ℝ) :
    |∑ i, (A *ᵥ x) i ^ 2 - ∑ j, x j ^ 2| ≤ μ * ((∑ j, |x j|) ^ 2 - ∑ j, x j ^ 2) := by
  classical
  rw [norm_sq_mulVec]
  have hsplit : ∀ j, ∑ k, gram A j k * x j * x k =
      x j ^ 2 + ∑ k ∈ univ.erase j, gram A j k * x j * x k := by
    intro j; rw [← add_sum_erase _ _ (mem_univ j), hdiag]; ring
  have habs : ∀ j, (∑ k, |x k|) * |x j| = |x j| ^ 2 + ∑ k ∈ univ.erase j, |x j| * |x k| := by
    intro j; rw [← add_sum_erase _ _ (mem_univ j), add_mul, sum_mul]; ring_nf
  rw [sum_congr rfl fun j _ => hsplit j, sum_add_distrib, add_sub_cancel_left]
  have hsq : (∑ j, |x j|) ^ 2 - ∑ j, x j ^ 2 = ∑ j, ∑ k ∈ univ.erase j, |x j| * |x k| := by
    have hh : ∑ j, (∑ k, |x k|) * |x j| =
        ∑ j, (|x j| ^ 2 + ∑ k ∈ univ.erase j, |x j| * |x k|) := sum_congr rfl fun j _ => habs j
    rw [sq, mul_sum]
    simp only [mul_comm (∑ j, |x j|) _] at hh ⊢
    rw [hh, sum_add_distrib]
    simp only [sq_abs]
    ring
  rw [hsq, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun k hk => ?_
  rw [abs_mul, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_right (hcoh j k (Ne.symm (ne_of_mem_erase hk)))
    (mul_nonneg (abs_nonneg _) (abs_nonneg _))

/-- `‖x‖₁² ≤ s ‖x‖₂²` for `s`-sparse `x`. -/
theorem sq_norm1_le {s : ℕ} {x : n → ℝ} (hx : Sparse s x) :
    (∑ j, |x j|) ^ 2 ≤ s * ∑ j, x j ^ 2 := by
  classical
  set S := univ.filter fun j => x j ≠ 0
  have h1 : ∑ j, |x j| = ∑ j ∈ S, |x j| := by
    rw [sum_filter_of_ne]; intro j _ h; simpa using h
  have h2 : ∑ j, x j ^ 2 = ∑ j ∈ S, x j ^ 2 := by
    rw [sum_filter_of_ne]; intro j _ h h0; exact h (by rw [h0]; ring)
  rw [h1, h2]
  calc (∑ j ∈ S, |x j|) ^ 2 ≤ #S * ∑ j ∈ S, |x j| ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ s * ∑ j ∈ S, x j ^ 2 := by
        simp only [sq_abs]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hx)
          (sum_nonneg fun _ _ => sq_nonneg _)

/-- **RIP from coherence**: `δ_s ≤ (s - 1) μ`. -/
theorem rip_of_coherence {A : Matrix m n ℝ} {μ : ℝ} (hμ : 0 ≤ μ) {s : ℕ}
    (hdiag : ∀ j, gram A j j = 1) (hcoh : ∀ j k, j ≠ k → |gram A j k| ≤ μ) :
    RIP A s ((s - 1) * μ) := by
  intro x hx
  have h := abs_norm_sq_sub_le hdiag hcoh x
  have h2 := sq_norm1_le hx
  have h3 : μ * ((∑ j, |x j|) ^ 2 - ∑ j, x j ^ 2) ≤ (s - 1) * μ * ∑ j, x j ^ 2 := by
    nlinarith
  rw [abs_le] at h
  constructor <;> nlinarith [h.1, h.2]

end NullSpaceProperty
