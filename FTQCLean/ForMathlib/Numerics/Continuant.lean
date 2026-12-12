/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Numerics.ChristoffelDarboux
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Tridiagonal determinants (continuants) and Jacobi matrices

* `tridiag a b c n` : the `n × n` tridiagonal matrix with diagonal `a`, superdiagonal `b` and
  subdiagonal `c`;
* `det_tridiag_succ_succ` : the continuant recurrence
  `det T_{n+2} = a_{n+1} det T_{n+1} - b_n c_n det T_n`;
* `charpoly_jacobi` : the polynomials of the three-term recurrence
  `p_{k+2} = (X - α_{k+1}) p_{k+1} - β_{k+1} p_k` are characteristic polynomials of the Jacobi
  matrices with diagonal `α`, superdiagonal `1` and subdiagonal `β_{k+1}`; so the zeros of `pₙ`
  are the eigenvalues of the `n × n` Jacobi matrix (the basis of Gauss quadrature by
  Golub–Welsch).
-/

open Matrix Finset Polynomial

namespace Continuant

variable {R : Type*} [CommRing R]

/-- The tridiagonal matrix with diagonal `a`, superdiagonal `b` and subdiagonal `c`. -/
def tridiag (a b c : ℕ → R) (n : ℕ) : Matrix (Fin n) (Fin n) R := fun i j =>
  if (i : ℕ) = j then a i else if (j : ℕ) = i + 1 then b i else if (i : ℕ) = j + 1 then c j
    else 0

theorem tridiag_castSucc (a b c : ℕ → R) (n : ℕ) :
    (tridiag a b c (n + 1)).submatrix Fin.castSucc Fin.castSucc = tridiag a b c n := by
  ext i j
  simp [tridiag]

theorem det_tridiag_zero (a b c : ℕ → R) : (tridiag a b c 0).det = 1 := det_isEmpty

theorem det_tridiag_one (a b c : ℕ → R) : (tridiag a b c 1).det = a 0 := by
  rw [det_unique]
  simp [tridiag]

/-- **The continuant recurrence.** -/
theorem det_tridiag_succ_succ (a b c : ℕ → R) (n : ℕ) :
    (tridiag a b c (n + 2)).det =
      a (n + 1) * (tridiag a b c (n + 1)).det - b n * c n * (tridiag a b c n).det := by
  set T := tridiag a b c (n + 2)
  rw [det_succ_row T (Fin.last _), Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have hz : ∀ j : Fin n, T (Fin.last _) j.castSucc.castSucc = 0 := by
    intro j
    simp only [T, tridiag, Fin.val_last, Fin.val_castSucc]
    have := j.isLt
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  simp only [hz, mul_zero, zero_mul, sum_const_zero, zero_add, Fin.succAbove_last]
  have hT1 : T.submatrix Fin.castSucc Fin.castSucc = tridiag a b c (n + 1) :=
    tridiag_castSucc a b c (n + 1)
  rw [hT1]
  -- the minor obtained by deleting the last row and the column `n`
  set M := T.submatrix Fin.castSucc (Fin.last n).castSucc.succAbove
  have hM : M.det = b n * (tridiag a b c n).det := by
    rw [det_succ_column M (Fin.last _), Fin.sum_univ_castSucc]
    have hz' : ∀ i : Fin n, M i.castSucc (Fin.last _) = 0 := by
      intro i
      simp only [M, T, tridiag, submatrix_apply, Fin.val_castSucc]
      rw [Fin.succAbove_of_lt_succ _ _ (by simp [Fin.lt_def])]
      simp only [Fin.val_succ, Fin.val_last]
      have := i.isLt
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [hz', mul_zero, zero_mul, sum_const_zero, zero_add, Fin.succAbove_last]
    have hM1 : M.submatrix Fin.castSucc Fin.castSucc = tridiag a b c n := by
      ext i j
      simp only [M, T, tridiag, submatrix_apply, Fin.val_castSucc]
      rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def])]
      simp
    have hMl : M (Fin.last n) (Fin.last n) = b n := by
      simp only [M, T, tridiag, submatrix_apply, Fin.val_castSucc, Fin.val_last]
      rw [Fin.succAbove_of_lt_succ _ _ (by simp [Fin.lt_def])]
      simp
    rw [hM1, hMl, Fin.val_last, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [hM]
  have hTl : T (Fin.last _) (Fin.last _) = a (n + 1) := by simp [T, tridiag]
  have hTn : T (Fin.last _) (Fin.last n).castSucc = c n := by
    simp [T, tridiag]
    omega
  rw [hTl, hTn]
  simp only [Fin.val_last, Fin.val_castSucc]
  rw [show n + 1 + (n + 1) = 2 * (n + 1) by ring, pow_mul, neg_one_sq, one_pow,
    show n + 1 + n = 2 * n + 1 by ring, pow_succ, pow_mul, neg_one_sq, one_pow]
  ring

theorem charmatrix_tridiag (a b c : ℕ → R) (n : ℕ) :
    charmatrix (tridiag a b c n) =
      tridiag (fun i => X - C (a i)) (fun i => -C (b i)) (fun i => -C (c i)) n := by
  ext i j
  rw [charmatrix_apply]
  by_cases hij : i = j
  · subst hij; simp [tridiag]
  · have hij' : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
    simp only [tridiag, diagonal_apply_ne _ hij, ite_eq_right hij', zero_sub]
    split_ifs <;> simp

/-- **Jacobi matrices**: the three-term-recurrence polynomials are their characteristic
polynomials. -/
theorem charpoly_jacobi (α β : ℕ → ℝ) :
    ∀ n, (tridiag α (fun _ => 1) (fun i => β (i + 1)) n).charpoly = ChristoffelDarboux.p α β n
  | 0 => by rw [charpoly, charmatrix_tridiag, det_tridiag_zero]; rfl
  | 1 => by rw [charpoly, charmatrix_tridiag, det_tridiag_one]; rfl
  | k + 2 => by
    have h1 := charpoly_jacobi α β (k + 1)
    have h0 := charpoly_jacobi α β k
    rw [charpoly, charmatrix_tridiag] at h1 h0 ⊢
    rw [det_tridiag_succ_succ, h1, h0, ChristoffelDarboux.p_succ_succ]
    simp only [map_one]
    ring

end Continuant
