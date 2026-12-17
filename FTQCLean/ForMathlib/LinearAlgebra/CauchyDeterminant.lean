/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Rat.Cast.Order

/-!
# The Cauchy determinant and the Hilbert matrix

* `det_eq_mul_det_schur`: one step of Gaussian elimination,
  `det A = A₀₀ · det (A_{i+1,j+1} - A_{i+1,0} A_{0,j+1} / A₀₀)`.
* `det_cauchy` (**Cauchy 1841**): for `C_ij = 1/(x_i + y_j)`,
  `det C = ∏_{i<j} (x_j - x_i)(y_j - y_i) / ∏_{i,j} (x_i + y_j)`.
  The Schur complement of a Cauchy matrix is a diagonally rescaled Cauchy matrix:
  `1/(a+b) - (x₀+y₀)/((a+y₀)(x₀+b)) = (x₀-a)(y₀-b) / ((a+b)(a+y₀)(x₀+b))`.
* `det_cauchy_ne_zero`: Cauchy matrices with distinct nodes are invertible.
* `det_hilbert_ne_zero`: the Hilbert matrix `1/(i + j + 1)` is invertible.

Cauchy matrices give MDS codes (Cauchy Reed–Solomon) and the Hilbert matrix is the standard
example of an ill-conditioned matrix.

## References

* A. L. Cauchy, *Mémoire sur les fonctions alternées et sur les sommes alternées*, Exercices
  d'analyse et de phys. math. 2 (1841).
* D. E. Knuth, *The Art of Computer Programming*, Vol. 1, §1.2.3, Ex. 41.
-/

open Matrix Finset

namespace CauchyDeterminant

variable {K : Type*} [Field K] {n : ℕ}

/-- **One step of Gaussian elimination**: if `A₀₀ ≠ 0` then
`det A = A₀₀ · det (A_{i+1, j+1} - A_{i+1, 0} A_{0, j+1} / A₀₀)`. -/
theorem det_eq_mul_det_schur (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (h : A 0 0 ≠ 0) :
    A.det = A 0 0 * (Matrix.of fun i j : Fin n =>
      A i.succ j.succ - A i.succ 0 * A 0 j.succ / A 0 0).det := by
  set E : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
    Matrix.of fun i k => if k = 0 ∧ i ≠ 0 then -(A i 0 / A 0 0) else 0 with hE
  set L : Matrix (Fin (n + 1)) (Fin (n + 1)) K := 1 + E with hL
  have hLdet : L.det = 1 := by
    have hlow : L.IsLowerTriangular := by
      intro i k hik
      have hik' : i < k := hik
      have h1 : i ≠ k := hik'.ne
      have h2 : k ≠ 0 := Fin.pos_iff_ne_zero.1 (lt_of_le_of_lt (Fin.zero_le i) hik')
      simp [hL, hE, Matrix.add_apply, one_apply_ne h1, h2]
    rw [det_of_isLowerTriangular _ hlow]
    refine prod_eq_one fun i _ => ?_
    simp only [hL, hE, Matrix.add_apply, one_apply_eq, of_apply]
    by_cases hi : i = 0 <;> simp [hi]
  have hLA : ∀ i j, (L * A) i j = if i = 0 then A i j else A i j - A i 0 * A 0 j / A 0 0 := by
    intro i j
    rw [hL, Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.mul_apply,
      sum_eq_single (0 : Fin (n + 1)) (fun k _ hk => by simp [hE, hk]) (by simp)]
    by_cases hi : i = 0
    · simp [hE, hi]
    · simp only [hE, of_apply, hi, ne_eq, not_false_eq_true, and_self, ite_true, ite_false]
      ring
  have h := det_mul L A
  rw [hLdet, one_mul] at h
  rw [← h, det_succ_column_zero, Fin.sum_univ_succ, sum_eq_zero fun i _ => by
    rw [hLA, ite_eq_right (Fin.succ_ne_zero i)]; field_simp; ring]
  simp only [Fin.val_zero, pow_zero, one_mul, add_zero, Fin.succAbove_zero]
  rw [hLA, ite_eq_left rfl]
  congr 2
  ext i j
  simp only [submatrix_apply, of_apply, hLA, ite_eq_right (Fin.succ_ne_zero i)]

/-- The Cauchy matrix `C_ij = 1 / (x_i + y_j)`. -/
def cauchy (x y : Fin n → K) : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => (x i + y j)⁻¹

/-- The numerator `∏_{i < j} (x_j - x_i)(y_j - y_i)`. -/
def num (x y : Fin n → K) : K := ∏ i, ∏ j, if i < j then (x j - x i) * (y j - y i) else 1

/-- The denominator `∏_{i, j} (x_i + y_j)`. -/
def den (x y : Fin n → K) : K := ∏ i, ∏ j, (x i + y j)

theorem num_succ (x y : Fin (n + 1) → K) :
    num x y = (∏ k : Fin n, (x k.succ - x 0) * (y k.succ - y 0)) *
      num (fun i => x i.succ) (fun j => y j.succ) := by
  simp only [num, Fin.prod_univ_succ, ite_false, Fin.succ_pos, ite_true, one_mul,
    Fin.succ_lt_succ_iff, not_lt_zero]

theorem den_succ (x y : Fin (n + 1) → K) :
    den x y = (x 0 + y 0) * (∏ k : Fin n, (x 0 + y k.succ)) * (∏ i : Fin n, (x i.succ + y 0)) *
      den (fun i => x i.succ) (fun j => y j.succ) := by
  simp only [den, Fin.prod_univ_succ, prod_mul_distrib]
  ring

theorem den_ne_zero {x y : Fin n → K} (h : ∀ i j, x i + y j ≠ 0) : den x y ≠ 0 :=
  prod_ne_zero_iff.2 fun i _ => prod_ne_zero_iff.2 fun j _ => h i j

/-- **The Cauchy determinant**: `det (1 / (x_i + y_j)) = ∏_{i<j} (x_j - x_i)(y_j - y_i) /
∏_{i,j} (x_i + y_j)`. -/
theorem det_cauchy (x y : Fin n → K) (h : ∀ i j, x i + y j ≠ 0) :
    (cauchy x y).det = num x y / den x y := by
  induction n with
  | zero => simp [num, den]
  | succ n ih =>
    have h00 : (cauchy x y) 0 0 ≠ 0 := by simp [cauchy, h 0 0]
    rw [det_eq_mul_det_schur _ h00]
    set x' : Fin n → K := fun i => x i.succ
    set y' : Fin n → K := fun j => y j.succ
    set u : Fin n → K := fun i => (x 0 - x' i) / (x' i + y 0)
    set v : Fin n → K := fun j => (y 0 - y' j) / (x 0 + y' j)
    have hS : (Matrix.of fun i j : Fin n => cauchy x y i.succ j.succ -
        cauchy x y i.succ 0 * cauchy x y 0 j.succ / cauchy x y 0 0) =
        diagonal u * cauchy x' y' * diagonal v := by
      ext i j
      simp only [cauchy, of_apply, diagonal_mul, mul_diagonal, u, v, x', y']
      have h1 := h i.succ j.succ
      have h2 := h i.succ 0
      have h3 := h 0 j.succ
      have h4 := h 0 0
      field_simp
      ring
    rw [hS, det_mul, det_mul, det_diagonal, det_diagonal,
      ih x' y' fun i j => h i.succ j.succ, num_succ, den_succ]
    have hd' := den_ne_zero (x := x') (y := y') fun i j => h i.succ j.succ
    have hA : ∏ k : Fin n, (x 0 + y' k) ≠ 0 := prod_ne_zero_iff.2 fun k _ => h 0 k.succ
    have hB : ∏ i : Fin n, (x' i + y 0) ≠ 0 := prod_ne_zero_iff.2 fun i _ => h i.succ 0
    have huv : (∏ i, u i) * ∏ j, v j = (∏ k : Fin n, (x k.succ - x 0) * (y k.succ - y 0)) /
        ((∏ i : Fin n, (x' i + y 0)) * ∏ k : Fin n, (x 0 + y' k)) := by
      simp only [u, v, prod_div_distrib]
      rw [div_mul_div_comm, ← prod_mul_distrib]
      congr 1
      exact prod_congr rfl fun k _ => by ring
    have h00' : cauchy x y 0 0 = (x 0 + y 0)⁻¹ := rfl
    rw [h00', show ∀ a b c d : K, a * (b * c * d) = a * (b * d) * c by intros; ring, huv]
    have h0 := h 0 0
    simp only [x', y'] at hd' hA hB ⊢
    field_simp

/-- A Cauchy matrix with distinct `x_i`, distinct `y_j` and all `x_i + y_j ≠ 0` is
invertible. -/
theorem det_cauchy_ne_zero {x y : Fin n → K} (hx : Function.Injective x)
    (hy : Function.Injective y) (h : ∀ i j, x i + y j ≠ 0) : (cauchy x y).det ≠ 0 := by
  rw [det_cauchy x y h]
  refine div_ne_zero (prod_ne_zero_iff.2 fun i _ => prod_ne_zero_iff.2 fun j _ => ?_)
    (den_ne_zero h)
  split_ifs with hij
  · exact mul_ne_zero (sub_ne_zero.2 fun e => hij.ne (hx e).symm)
      (sub_ne_zero.2 fun e => hij.ne (hy e).symm)
  · exact one_ne_zero

/-- **The Hilbert matrix** `H_ij = 1 / (i + j + 1)` is invertible. -/
theorem det_hilbert_ne_zero :
    (Matrix.of fun i j : Fin n => (((i : ℕ) + (j : ℕ) + 1 : ℕ) : ℚ)⁻¹).det ≠ 0 := by
  have : (Matrix.of fun i j : Fin n => (((i : ℕ) + (j : ℕ) + 1 : ℕ) : ℚ)⁻¹) =
      cauchy (fun i => ((i : ℕ) : ℚ)) (fun j => ((j : ℕ) : ℚ) + 1) := by
    ext i j; simp [cauchy, add_assoc]
  rw [this]
  refine det_cauchy_ne_zero (fun a b e => Fin.ext (by exact_mod_cast e))
    (fun a b e => Fin.ext (by simpa using e)) fun i j => ?_
  positivity

end CauchyDeterminant
