/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# The Kac–Murdock–Szegő matrix (AR(1) covariance)

`K_ij = ρ^{|i-j|}` is the covariance matrix of a stationary AR(1) process
`X_{t+1} = ρ X_t + ε_t` with unit variance.

* `kms_eq` (**`LDLᵀ` factorisation**): `K = L diag(1, 1 - ρ², …, 1 - ρ²) Lᵀ` with the unit
  lower triangular `L_ik = ρ^{i-k}`, the innovations representation
  `X_i = ∑_{k ≤ i} ρ^{i-k} ε_k` with `Var ε_0 = 1`, `Var ε_k = 1 - ρ²`. The entrywise identity
  reduces to `∑_{k ≤ m} ρ^{2(m-k)} D_k = 1` (`sum_geom_D`).
* `det_kms`: `det K = (1 - ρ²)^{n-1}`.
* `posDef_kms`: `K` is positive definite for `|ρ| < 1`.

## References

* M. Kac, W. L. Murdock, G. Szegő, *On the eigenvalues of certain Hermitian forms*, J.
  Rational Mech. Anal. 2 (1953).
* P. J. Brockwell, R. A. Davis, *Time Series: Theory and Methods*, 2nd ed., §3.1.
-/

open Matrix Finset

namespace KacMurdockSzego

variable {n : ℕ} (ρ : ℝ)

/-- The **Kac–Murdock–Szegő matrix** `K_ij = ρ^{|i-j|}`, the covariance of a stationary AR(1)
process with unit variance. -/
def kms (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ρ ^ (((i : ℕ) - j) + ((j : ℕ) - i))

/-- The unit lower triangular factor `L_ik = ρ^{i-k}` (`k ≤ i`). -/
def L (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i k => if (k : ℕ) ≤ i then ρ ^ ((i : ℕ) - k) else 0

/-- The innovation variances `1, 1 - ρ², 1 - ρ², …`. -/
def D (k : ℕ) : ℝ := if k = 0 then 1 else 1 - ρ ^ 2

theorem sum_geom_D (m : ℕ) : ∑ k ∈ range (m + 1), ρ ^ (2 * (m - k)) * D ρ k = 1 := by
  induction m with
  | zero => simp [D]
  | succ m ih =>
    rw [sum_range_succ, Nat.sub_self, mul_zero, pow_zero, one_mul]
    have : ∑ k ∈ range (m + 1), ρ ^ (2 * (m + 1 - k)) * D ρ k =
        ρ ^ 2 * ∑ k ∈ range (m + 1), ρ ^ (2 * (m - k)) * D ρ k := by
      rw [mul_sum]
      refine sum_congr rfl fun k hk => ?_
      have hk := mem_range.1 hk
      rw [show 2 * (m + 1 - k) = 2 + 2 * (m - k) by omega, pow_add]
      ring
    rw [this, ih, D, ite_eq_right (Nat.succ_ne_zero m)]
    ring

/-- **The `LDLᵀ` factorisation** `K = L diag(D) Lᵀ` (the AR(1) innovations representation). -/
theorem kms_eq : kms ρ n = L ρ n * diagonal (fun k : Fin n => D ρ k) * (L ρ n)ᵀ := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [mul_diagonal, transpose_apply, L, kms, of_apply]
  set m := min (i : ℕ) j
  have hterm : ∀ k : Fin n, ((if (k : ℕ) ≤ i then ρ ^ ((i : ℕ) - k) else 0) * D ρ k *
      if (k : ℕ) ≤ j then ρ ^ ((j : ℕ) - k) else 0) =
      if (k : ℕ) ≤ m then ρ ^ (((i : ℕ) - j) + ((j : ℕ) - i)) * (ρ ^ (2 * (m - k)) * D ρ k)
        else 0 := by
    intro k
    by_cases hk : (k : ℕ) ≤ m
    · have hki : (k : ℕ) ≤ i := le_trans hk (min_le_left _ _)
      have hkj : (k : ℕ) ≤ j := le_trans hk (min_le_right _ _)
      rw [ite_eq_left hki, ite_eq_left hkj, ite_eq_left hk]
      have : ((i : ℕ) - k) + ((j : ℕ) - k) = (((i : ℕ) - j) + ((j : ℕ) - i)) + 2 * (m - k) := by
        simp only [m]; omega
      rw [show ρ ^ ((i : ℕ) - k) * D ρ k * ρ ^ ((j : ℕ) - k) =
        ρ ^ (((i : ℕ) - k) + ((j : ℕ) - k)) * D ρ k by rw [pow_add]; ring, this, pow_add]
      ring
    · rw [ite_eq_right hk]
      by_cases hki : (k : ℕ) ≤ i
      · have hkj : ¬ (k : ℕ) ≤ j := fun h => hk (le_min hki h)
        rw [ite_eq_right hkj, mul_zero]
      · rw [ite_eq_right hki, zero_mul, zero_mul]
  rw [sum_congr rfl fun k _ => hterm k, ← sum_filter, ← mul_sum]
  have hm : m < n := lt_of_le_of_lt (min_le_left _ _) i.isLt
  have hsum : ∑ k ∈ univ.filter (fun k : Fin n => (k : ℕ) ≤ m), ρ ^ (2 * (m - k)) * D ρ k =
      ∑ k ∈ range (m + 1), ρ ^ (2 * (m - k)) * D ρ k := by
    rw [sum_filter, Fin.sum_univ_eq_sum_range
      (fun k => if k ≤ m then ρ ^ (2 * (m - k)) * D ρ k else 0) n, ← sum_filter]
    congr 1
    ext k; simp only [mem_filter, mem_range]; omega
  rw [hsum, sum_geom_D, mul_one]

theorem det_L : (L ρ n).det = 1 := by
  have hlow : (L ρ n).IsLowerTriangular := by
    intro i k hik
    have hik' : i < k := hik
    simp only [L, of_apply]
    rw [ite_eq_right (not_le.2 (Fin.lt_def.1 hik'))]
  rw [det_of_isLowerTriangular _ hlow]
  simp [L]

/-- **`det K = (1 - ρ²)^{n-1}`**: the product of the innovation variances. -/
theorem det_kms (n : ℕ) : (kms ρ (n + 1)).det = (1 - ρ ^ 2) ^ n := by
  rw [kms_eq, det_mul, det_mul, det_transpose, det_L, det_diagonal, Fin.prod_univ_succ]
  simp [D]

/-- **For `|ρ| < 1` the KMS matrix is positive definite**, so it is a valid covariance. -/
theorem posDef_kms (hρ : ρ ^ 2 < 1) : (kms ρ n).PosDef := by
  rw [kms_eq, ← conjTranspose_eq_transpose_of_trivial]
  refine PosDef.mul_mul_conjTranspose_same (posDef_diagonal_iff.2 fun k => ?_) ?_
  · simp only [D]; split_ifs <;> linarith
  · rw [vecMul_injective_iff_isUnit, isUnit_iff_isUnit_det, det_L]; exact isUnit_one

end KacMurdockSzego
