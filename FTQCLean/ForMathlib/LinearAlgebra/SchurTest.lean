/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# The Schur test for the operator norm of a matrix

Let `A` be a real `m × n` matrix.

* `schur_test_weighted` (**Schur test**): if `p` and `q > 0` are weight vectors with
  `∑ⱼ |aᵢⱼ| qⱼ ≤ R pᵢ` and `∑ᵢ |aᵢⱼ| pᵢ ≤ C qⱼ`, then
  `∑ᵢ (∑ⱼ aᵢⱼ xⱼ)² ≤ R C ∑ⱼ xⱼ²` for every `x`.
* `schur_test`: with unit weights, if every row has absolute sum `≤ R` and every column has
  absolute sum `≤ C`, then `‖A x‖² ≤ R C ‖x‖²`, i.e. `‖A‖₂ ≤ √(‖A‖₁ ‖A‖_∞)`.
* `norm_mulVec_le`: the same as an estimate in `EuclideanSpace`.
* `sparse_zero_one`: a `0/1` matrix whose rows have at most `r` ones and whose columns have at
  most `c` ones has `‖A x‖² ≤ r c ‖x‖²`. This bounds e.g. the parity-check matrix of an LDPC
  code with row weight `r` and column weight `c` by `√(r c)`.

**Proof.** Cauchy–Schwarz in the form
`(∑ⱼ |aᵢⱼ| |xⱼ|)² ≤ (∑ⱼ |aᵢⱼ| qⱼ)(∑ⱼ |aᵢⱼ| xⱼ² / qⱼ)`, then sum over `i` and swap the sums.

## References

* I. Schur, *Bemerkungen zur Theorie der beschränkten Bilinearformen mit unendlich vielen
  Veränderlichen*, J. Reine Angew. Math. 140 (1911).
* P. R. Halmos and V. S. Sunder, *Bounded Integral Operators on L² Spaces*, Springer (1978).
-/

open Finset

namespace SchurTest

variable {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ)

/-- **The weighted Schur test.** -/
theorem schur_test_weighted {p : m → ℝ} {q : n → ℝ} {R C : ℝ}
    (hq : ∀ j, 0 < q j) (hR : ∀ i, ∑ j, |A i j| * q j ≤ R * p i)
    (hC : ∀ j, ∑ i, |A i j| * p i ≤ C * q j) (hR0 : 0 ≤ R) (x : n → ℝ) :
    ∑ i, (∑ j, A i j * x j) ^ 2 ≤ R * C * ∑ j, x j ^ 2 := by
  have hrow : ∀ i, (∑ j, A i j * x j) ^ 2 ≤ R * p i * ∑ j, |A i j| * x j ^ 2 / q j := by
    intro i
    have h1 : (∑ j, A i j * x j) ^ 2 ≤ (∑ j, |A i j| * |x j|) ^ 2 := by
      rw [← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
      exact sum_congr rfl fun j _ => abs_mul _ _
    have h2 : (∑ j, |A i j| * |x j|) ^ 2 ≤
        (∑ j, |A i j| * q j) * ∑ j, |A i j| * x j ^ 2 / q j := by
      refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun j _ => mul_nonneg (abs_nonneg _)
        (hq j).le) (fun j _ => div_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _)) (hq j).le)
        fun j _ => le_of_eq ?_
      have := (hq j).ne'
      rw [mul_pow, sq_abs, sq_abs]
      field_simp
      rw [sq_abs]; ring
    have h3 : 0 ≤ ∑ j, |A i j| * x j ^ 2 / q j :=
      sum_nonneg fun j _ => div_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _)) (hq j).le
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right (hR i) h3))
  calc ∑ i, (∑ j, A i j * x j) ^ 2
      ≤ ∑ i, R * p i * ∑ j, |A i j| * x j ^ 2 / q j := sum_le_sum fun i _ => hrow i
    _ = R * ∑ j, (∑ i, |A i j| * p i) * (x j ^ 2 / q j) := by
        simp only [mul_sum, sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
        ring
    _ ≤ R * ∑ j, C * q j * (x j ^ 2 / q j) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) hR0
        exact mul_le_mul_of_nonneg_right (hC j) (div_nonneg (sq_nonneg _) (hq j).le)
    _ = R * C * ∑ j, x j ^ 2 := by
        simp only [mul_sum]
        refine sum_congr rfl fun j _ => ?_
        have := (hq j).ne'
        field_simp

/-- **Schur test with unit weights**: `‖A x‖² ≤ R C ‖x‖²` for row sums `≤ R` and column sums
`≤ C`. -/
theorem schur_test {R C : ℝ} (hR : ∀ i, ∑ j, |A i j| ≤ R) (hC : ∀ j, ∑ i, |A i j| ≤ C)
    (hR0 : 0 ≤ R) (x : n → ℝ) :
    ∑ i, (∑ j, A i j * x j) ^ 2 ≤ R * C * ∑ j, x j ^ 2 :=
  schur_test_weighted A (p := fun _ => 1) (q := fun _ => 1) (fun _ => one_pos)
    (fun i => by simpa using hR i) (fun j => by simpa using hC j) hR0 x

/-- The Schur test as a bound in `EuclideanSpace`. -/
theorem norm_mulVec_le {R C : ℝ} (hR : ∀ i, ∑ j, |A i j| ≤ R) (hC : ∀ j, ∑ i, |A i j| ≤ C)
    (hR0 : 0 ≤ R) (x : EuclideanSpace ℝ n) :
    ‖(WithLp.toLp 2 (A.mulVec x) : EuclideanSpace ℝ m)‖ ^ 2 ≤ R * C * ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  exact schur_test A hR hC hR0 x

/-- **Sparse `0/1` matrices**: row weights `≤ r` and column weights `≤ c` give
`‖A x‖² ≤ r c ‖x‖²`. -/
theorem sparse_zero_one {r c : ℕ} (h01 : ∀ i j, A i j = 0 ∨ A i j = 1)
    (hr : ∀ i, ∑ j, A i j ≤ r) (hc : ∀ j, ∑ i, A i j ≤ c) (x : n → ℝ) :
    ∑ i, (∑ j, A i j * x j) ^ 2 ≤ r * c * ∑ j, x j ^ 2 := by
  have habs : ∀ i j, |A i j| = A i j := fun i j => by
    rcases h01 i j with h | h <;> simp [h]
  exact schur_test A (fun i => by simpa only [habs] using hr i)
    (fun j => by simpa only [habs] using hc j) (Nat.cast_nonneg r) x

end SchurTest
