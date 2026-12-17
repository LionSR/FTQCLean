/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Diagonally dominant symmetric matrices are positive (semi)definite

Let `A` be a real symmetric matrix with off-diagonal absolute row sums
`Rᵢ = ∑_{j ≠ i} |A i j|`.

* `form_ge`: `xᵀ A x ≥ ∑ᵢ (A i i - Rᵢ) xᵢ²`, using `|A i j xᵢ xⱼ| ≤ |A i j| (xᵢ² + xⱼ²)/2`
  and the symmetry `|A i j| = |A j i|`;
* `posSemidef_of_le` : if `Rᵢ ≤ A i i` for all `i` (weak diagonal dominance with nonnegative
  diagonal), then `A` is positive semidefinite;
* `posDef_of_lt` : if `Rᵢ < A i i` for all `i` (strict diagonal dominance with positive diagonal),
  then `A` is positive definite.

For instance graph Laplacians `D - A` are weakly diagonally dominant, hence positive
semidefinite.

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge (2013), Theorem 6.1.10.
-/

open Finset Matrix

namespace DiagDominantPosDef

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}

/-- The off-diagonal absolute row sum. -/
noncomputable def R (A : Matrix n n ℝ) (i : n) : ℝ := ∑ j, if j = i then 0 else |A i j|

/-- `xᵀ A x ≥ ∑ᵢ (A i i - Rᵢ) xᵢ²` for symmetric `A`. -/
theorem form_ge (hA : ∀ i j, A i j = A j i) (x : n → ℝ) :
    ∑ i, (A i i - R A i) * x i ^ 2 ≤ x ⬝ᵥ (A *ᵥ x) := by
  have hterm : ∀ i j, 2 * (if j = i then A i i * x i ^ 2 else 0) -
      (if j = i then 0 else |A i j| * x i ^ 2) -
      (if j = i then 0 else |A i j| * x j ^ 2) ≤ 2 * (x i * (A i j * x j)) := fun i j => by
    by_cases hij : j = i
    · subst hij; simp only [↓reduceIte, sub_zero]; ring_nf; rfl
    · simp only [hij, ↓reduceIte, mul_zero, zero_sub]
      have h1 := neg_abs_le (A i j * (x i * x j))
      have h2 : 2 * (|x i| * |x j|) ≤ x i ^ 2 + x j ^ 2 := by
        nlinarith [sq_nonneg (|x i| - |x j|), sq_abs (x i), sq_abs (x j)]
      have h3 := mul_le_mul_of_nonneg_left h2 (abs_nonneg (A i j))
      rw [abs_mul, abs_mul] at h1
      nlinarith
  have hsum := sum_le_sum fun i (_ : i ∈ univ) => sum_le_sum fun j (_ : j ∈ univ) => hterm i j
  have S0 : ∑ i, ∑ j, (2 * (if j = i then A i i * x i ^ 2 else 0) -
      (if j = i then 0 else |A i j| * x i ^ 2) - (if j = i then 0 else |A i j| * x j ^ 2)) =
      2 * ∑ i, ∑ j, (if j = i then A i i * x i ^ 2 else 0) -
        ∑ i, ∑ j, (if j = i then 0 else |A i j| * x i ^ 2) -
        ∑ i, ∑ j, (if j = i then 0 else |A i j| * x j ^ 2) := by
    simp only [sum_sub_distrib, mul_sum]
  have S1 : ∑ i, ∑ j, (if j = i then A i i * x i ^ 2 else 0) = ∑ i, A i i * x i ^ 2 :=
    sum_congr rfl fun i _ => by simp
  have S2 : ∑ i, ∑ j, (if j = i then 0 else |A i j| * x i ^ 2) = ∑ i, R A i * x i ^ 2 :=
    sum_congr rfl fun i _ => by
      rw [R, sum_mul]; exact sum_congr rfl fun j _ => by split_ifs <;> simp
  have S3 : ∑ i, ∑ j, (if j = i then 0 else |A i j| * x j ^ 2) = ∑ i, R A i * x i ^ 2 := by
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [R, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    by_cases hij : j = i
    · subst hij; simp
    · simp [hij, Ne.symm hij, hA i j]
  have S4 : ∑ i, ∑ j, 2 * (x i * (A i j * x j)) = 2 * (x ⬝ᵥ (A *ᵥ x)) := by
    simp only [dotProduct, mulVec, mul_sum]
  have S5 : ∑ i, (A i i - R A i) * x i ^ 2 = ∑ i, A i i * x i ^ 2 - ∑ i, R A i * x i ^ 2 := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
  rw [S0, S1, S2, S3, S4] at hsum
  rw [S5]
  linarith

omit [Fintype n] [DecidableEq n] in
lemma symm_of_isHermitian (hH : A.IsHermitian) (i j : n) : A i j = A j i := by
  have := hH.apply i j
  simpa using this.symm

/-- Weak diagonal dominance with nonnegative diagonal gives positive semidefiniteness. -/
theorem posSemidef_of_le (hH : A.IsHermitian) (h : ∀ i, R A i ≤ A i i) : A.PosSemidef := by
  refine posSemidef_iff_dotProduct_mulVec.2 ⟨hH, fun x => ?_⟩
  simp only [star_trivial]
  refine le_trans ?_ (form_ge (symm_of_isHermitian hH) x)
  exact sum_nonneg fun i _ => mul_nonneg (sub_nonneg.2 (h i)) (sq_nonneg _)

/-- Strict diagonal dominance with positive diagonal gives positive definiteness. -/
theorem posDef_of_lt (hH : A.IsHermitian) (h : ∀ i, R A i < A i i) : A.PosDef := by
  refine posDef_iff_dotProduct_mulVec.2 ⟨hH, fun x hx => ?_⟩
  simp only [star_trivial]
  refine lt_of_lt_of_le ?_ (form_ge (symm_of_isHermitian hH) x)
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  rw [Pi.zero_apply] at hi
  refine sum_pos' (fun j _ => mul_nonneg (sub_nonneg.2 (h j).le) (sq_nonneg _))
    ⟨i, mem_univ _, mul_pos (sub_pos.2 (h i)) (by positivity)⟩

end DiagDominantPosDef
