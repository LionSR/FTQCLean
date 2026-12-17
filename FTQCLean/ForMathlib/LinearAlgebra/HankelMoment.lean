/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real

/-!
# Hankel moment matrices

For the discrete measure `μ = ∑_i w_i δ_{x_i}` with moments `m_k = ∑_i w_i x_i^k`, the Hankel
matrix `H_jk = m_{j+k}` encodes `∫ p² dμ` for polynomials `p`.

* `hankel_eq`: `H = Vᵀ diag(w) V` with `V_ij = x_i^j`.
* `dot_hankel_mulVec`: `vᵀ H v = ∑_i w_i p(x_i)²` for `p(t) = ∑_j v_j t^j`.
* `posSemidef_hankel`: the Hankel matrix of a nonnegative measure is positive semidefinite,
  the easy half of the Hamburger moment problem.
* `det_hankel`, `det_hankel_pos`: with `n` atoms,
  `det H = ∏ w_i · ∏_{i<j} (x_j - x_i)² > 0` for distinct atoms and positive weights.

These are the Gram matrices behind Gaussian quadrature and orthogonal polynomials, and behind
sum-of-squares certificates.

## References

* N. I. Akhiezer, *The Classical Moment Problem*, Oliver & Boyd (1965), Ch. 1.
* G. Szegő, *Orthogonal Polynomials*, AMS (1939), §2.1.
-/

open Matrix Finset

namespace HankelMoment

variable {m n : ℕ}

/-- The `k`-th moment `∑_i w_i x_i^k` of the discrete measure `∑_i w_i δ_{x_i}`. -/
def moment (w x : Fin m → ℝ) (k : ℕ) : ℝ := ∑ i, w i * x i ^ k

/-- The `n × n` Hankel moment matrix `H_jk = m_{j+k}`. -/
def hankel (w x : Fin m → ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j k => moment w x ((j : ℕ) + k)

/-- The rectangular Vandermonde matrix `V_ij = x_i^j`. -/
def V (x : Fin m → ℝ) (n : ℕ) : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j => x i ^ (j : ℕ)

/-- **Factorisation**: `H = Vᵀ diag(w) V`. -/
theorem hankel_eq (w x : Fin m → ℝ) : hankel w x n = (V x n)ᵀ * diagonal w * V x n := by
  ext j k
  simp only [hankel, moment, V, of_apply, Matrix.mul_apply, transpose_apply, diagonal_apply,
    mul_ite, mul_zero]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_ite_eq' univ i, ite_eq_left (mem_univ i), pow_add]
  ring

/-- The quadratic form is `vᵀ H v = ∑_i w_i p(x_i)²` with `p(t) = ∑_j v_j t^j`. -/
theorem dot_hankel_mulVec (w x : Fin m → ℝ) (v : Fin n → ℝ) :
    v ⬝ᵥ (hankel w x n *ᵥ v) = ∑ i, w i * (∑ j, v j * x i ^ (j : ℕ)) ^ 2 := by
  rw [hankel_eq, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  simp only [dotProduct, mulVec_diagonal]
  simp only [V, mulVec, dotProduct, of_apply]
  refine sum_congr rfl fun i _ => ?_
  simp only [mul_comm (v _)]
  ring

/-- **Hankel moment matrices of nonnegative measures are positive semidefinite.** -/
theorem posSemidef_hankel {w x : Fin m → ℝ} (hw : ∀ i, 0 ≤ w i) : (hankel w x n).PosSemidef := by
  rw [hankel_eq, ← conjTranspose_eq_transpose_of_trivial]
  exact (posSemidef_diagonal_iff.2 hw).conjTranspose_mul_mul_same _

/-- For `n` atoms and the `n × n` Hankel matrix:
`det H = ∏_i w_i · ∏_{i<j} (x_j - x_i)²`. -/
theorem det_hankel (w x : Fin n → ℝ) :
    (hankel w x n).det = (∏ i, w i) * (∏ i, ∏ j ∈ Ioi i, (x j - x i)) ^ 2 := by
  rw [hankel_eq, det_mul, det_mul, det_transpose, det_diagonal]
  change (vandermonde x).det * _ * (vandermonde x).det = _
  rw [det_vandermonde]
  ring

/-- So the Hankel matrix of `n` distinct atoms with positive weights is positive definite
(nonsingular). -/
theorem det_hankel_pos {w x : Fin n → ℝ} (hw : ∀ i, 0 < w i) (hx : Function.Injective x) :
    0 < (hankel w x n).det := by
  rw [det_hankel]
  have hne : ∏ i, ∏ j ∈ Ioi i, (x j - x i) ≠ 0 :=
    prod_ne_zero_iff.2 fun i _ => prod_ne_zero_iff.2 fun j hj =>
      sub_ne_zero.2 fun e => (mem_Ioi.1 hj).ne' (hx e)
  exact mul_pos (prod_pos fun i _ => hw i) (lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 hne).symm)

end HankelMoment
