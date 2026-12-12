/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Numerics.Continuant
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Real, simple roots of three-term-recurrence polynomials

Let `pₙ` satisfy `p_{k+2} = (X - α_{k+1}) p_{k+1} - β_{k+1} p_k` with all `βₖ > 0` (as for the
monic orthogonal polynomials of a positive measure).

* `jacobi_eq_conj` : the Jacobi matrix `tridiag α 1 β` equals `D S D⁻¹` with `S` the symmetric
  Jacobi matrix (off-diagonal `√βₖ`) and `D = diag (√γᵢ)`;
* `charpoly_symm` : hence `pₙ = charpoly S`;
* `splits` : `pₙ` splits over `ℝ` (all its roots are real);
* `nodup_roots` : its roots are simple (by the confluent Christoffel–Darboux formula);
* `card_roots` : `pₙ` has exactly `n` distinct real roots — the Gauss quadrature nodes.
-/

open Matrix Polynomial Finset

namespace JacobiRoots

open Continuant ChristoffelDarboux

variable (α β : ℕ → ℝ)

/-- The symmetric Jacobi matrix with off-diagonal entries `√β_{i+1}`. -/
noncomputable def S (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  tridiag α (fun i => √(β (i + 1))) (fun i => √(β (i + 1))) n

theorem S_isHermitian (n : ℕ) : (S α β n).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, star_trivial, S, tridiag]
  split_ifs <;> first | rfl | (exfalso; omega) | congr 1

/-- The diagonal scaling `dᵢ = √γᵢ`. -/
noncomputable def d (i : ℕ) : ℝ := √(γ β i)

theorem d_succ {β : ℕ → ℝ} (hβ : ∀ k, 0 < β (k + 1)) (i : ℕ) :
    d β (i + 1) = d β i * √(β (i + 1)) := by
  rw [d, d, γ_succ, Real.sqrt_mul (γ_pos hβ i).le]

theorem d_pos {β : ℕ → ℝ} (hβ : ∀ k, 0 < β (k + 1)) (i : ℕ) : 0 < d β i :=
  Real.sqrt_pos.2 (γ_pos hβ i)

theorem jacobi_eq_conj {β : ℕ → ℝ} (hβ : ∀ k, 0 < β (k + 1)) (n : ℕ) :
    tridiag α (fun _ => 1) (fun i => β (i + 1)) n =
      diagonal (fun i : Fin n => d β i) * S α β n * diagonal (fun i : Fin n => (d β i)⁻¹) := by
  ext i j
  rw [mul_diagonal, diagonal_mul]
  simp only [S, tridiag]
  have hdi := (d_pos hβ i).ne'
  have hdj := (d_pos hβ j).ne'
  by_cases hij : (i : ℕ) = j
  · rw [ite_eq_left hij, ite_eq_left hij, Fin.ext hij]; field_simp
  · rw [ite_eq_right hij, ite_eq_right hij]
    by_cases h2 : (j : ℕ) = i + 1
    · rw [ite_eq_left h2, ite_eq_left h2, h2, d_succ hβ]
      have hs := Real.sqrt_pos.2 (hβ i)
      field_simp
    · rw [ite_eq_right h2, ite_eq_right h2]
      by_cases h3 : (i : ℕ) = j + 1
      · rw [ite_eq_left h3, ite_eq_left h3, h3, d_succ hβ]
        have hs := Real.sq_sqrt (hβ j).le
        field_simp
        rw [hs]
      · rw [ite_eq_right h3, ite_eq_right h3]; ring

theorem charpoly_symm {β : ℕ → ℝ} (hβ : ∀ k, 0 < β (k + 1)) (n : ℕ) :
    (S α β n).charpoly = p α β n := by
  rw [← charpoly_jacobi, jacobi_eq_conj α hβ, charpoly_mul_comm, ← mul_assoc,
    diagonal_mul_diagonal]
  have : (fun i : Fin n => (d β i)⁻¹ * d β i) = fun _ => 1 :=
    funext fun i => inv_mul_cancel₀ (d_pos hβ i).ne'
  rw [this, diagonal_one, one_mul]

theorem natDegree_p {β : ℕ → ℝ} (hβ : ∀ k, 0 < β (k + 1)) (n : ℕ) :
    (p α β n).natDegree = n := by
  rw [← charpoly_symm α hβ, charpoly_natDegree_eq_dim, Fintype.card_fin]

theorem p_ne_zero {β : ℕ → ℝ} (hβ : ∀ k, 0 < β (k + 1)) (n : ℕ) : p α β n ≠ 0 := by
  rw [← charpoly_symm α hβ]
  exact (charpoly_monic _).ne_zero

/-- All roots of `pₙ` are real. -/
theorem splits {β : ℕ → ℝ} (hβ : ∀ k, 0 < β (k + 1)) (n : ℕ) : (p α β n).Splits := by
  rw [← charpoly_symm α hβ]
  exact (S_isHermitian α β n).splits_charpoly

/-- The roots of `pₙ` are simple. -/
theorem nodup_roots {β : ℕ → ℝ} (hβ : ∀ k, 0 < β (k + 1)) (n : ℕ) : (p α β n).roots.Nodup := by
  classical
  rw [Multiset.nodup_iff_count_le_one]
  intro r
  rw [count_roots]
  by_contra h
  push Not at h
  obtain ⟨hr, hd⟩ := (one_lt_rootMultiplicity_iff_isRoot (p_ne_zero α hβ n)).1 h
  cases n with
  | zero => simp [p] at hr
  | succ m => exact derivative_ne_zero_of_root α β hβ m hr hd

/-- **`pₙ` has exactly `n` distinct real roots.** -/
theorem card_roots {β : ℕ → ℝ} (hβ : ∀ k, 0 < β (k + 1)) (n : ℕ) :
    (p α β n).roots.toFinset.card = n := by
  rw [Multiset.toFinset_card_of_nodup (nodup_roots α hβ n)]
  conv_rhs => rw [← natDegree_p α hβ n]
  exact (splits α hβ n).natDegree_eq_card_roots.symm

end JacobiRoots
