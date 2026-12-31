/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import FTQCLean.Binary.F2

/-!
# Functions of finitely many signs as sums of monomials

A function `E` of the signs `σ : B → Bool` (`true` is `−1`) is a sum of the monomials
`χ_C σ = ∏_{v ∈ C} sign(σ v)` over `C ⊆ B`, with coefficients of total modulus at most
`∑_τ |E τ|`. For the factor of a pair of locations of a bath (`docs/research/
noncommuting_bath_proof.md`, Lemma 3) the signs are those of the ket and of the bra at the two
locations, `#B ≤ 4`, and a monomial is the insertion of `Z` at the locations of `C`, a unitary.

The proof uses only `[σ = τ] = ∏_v (1 + sign(σ v) sign(τ v)) / 2`, no orthogonality.

* `expand`: `E σ = ∑_C coef E C · χ_C σ`.
* `sum_norm_coef_le`: `∑_C |coef E C| ≤ ∑_τ |E τ|`.
-/

open Finset

namespace SignExpansion

variable {B : Type*} [Fintype B] [DecidableEq B]

/-- The monomial of the signs in `C`. -/
def chi (C : Finset B) (σ : B → Bool) : ℂ := ∏ v ∈ C, F2.boolSign ℂ (σ v)

/-- The coefficient of the monomial of `C`. -/
noncomputable def coef (E : (B → Bool) → ℂ) (C : Finset B) : ℂ :=
  ((2 : ℂ) ^ Fintype.card B)⁻¹ * ∑ τ, E τ * chi C τ

theorem sgn_mul_self (b : Bool) : F2.boolSign ℂ b * F2.boolSign ℂ b = 1 := by cases b <;>
  simp [F2.boolSign]

omit [Fintype B] [DecidableEq B] in
theorem norm_chi (C : Finset B) (σ : B → Bool) : ‖chi C σ‖ = 1 := by
  rw [chi, norm_prod]
  exact prod_eq_one fun v _ => by cases σ v <;> simp [F2.boolSign]

omit [DecidableEq B] in
/-- The indicator of `σ = τ` as a product over the signs. -/
theorem prod_one_add_sgn (σ τ : B → Bool) :
    ∏ v, (1 + F2.boolSign ℂ (τ v) * F2.boolSign ℂ (σ v)) = if σ =
      τ then (2 : ℂ) ^ Fintype.card B else 0 := by
  split_ifs with h
  · subst h
    rw [prod_congr rfl fun v _ => by rw [sgn_mul_self]]
    simp only [prod_const, card_univ]
    norm_num
  · obtain ⟨v, hv⟩ := Function.ne_iff.1 h
    refine prod_eq_zero (mem_univ v) ?_
    cases hσ : σ v <;> cases hτ : τ v <;> simp_all [F2.boolSign]

/-- **A function of signs is the sum of its monomials.** -/
theorem expand (E : (B → Bool) → ℂ) (σ : B → Bool) :
    E σ = ∑ C : Finset B, coef E C * chi C σ := by
  have h1 : ∀ τ : B → Bool, ∑ C : Finset B, chi C τ * chi C σ =
      ∏ v, (1 + F2.boolSign ℂ (τ v) * F2.boolSign ℂ (σ v)) := by
    intro τ
    rw [prod_one_add, ← powerset_univ]
    refine sum_congr rfl fun C _ => ?_
    rw [chi, chi, ← prod_mul_distrib]
  have h2 : ∑ C : Finset B, coef E C * chi C σ =
      ((2 : ℂ) ^ Fintype.card B)⁻¹ * ∑ τ, E τ * ∑ C : Finset B, chi C τ * chi C σ := by
    simp only [coef, mul_sum, sum_mul, mul_assoc]
    rw [sum_comm]
  rw [h2]
  simp only [h1, prod_one_add_sgn, mul_ite, mul_zero]
  rw [sum_ite_eq univ σ fun τ => E τ * (2 : ℂ) ^ Fintype.card B, ite_eq_left (mem_univ σ)]
  field_simp

/-- **The coefficients have total modulus at most `∑_τ |E τ|`.** -/
theorem sum_norm_coef_le (E : (B → Bool) → ℂ) :
    ∑ C : Finset B, ‖coef E C‖ ≤ ∑ τ, ‖E τ‖ := by
  have h : ∀ C : Finset B, ‖coef E C‖ ≤ ((2 : ℝ) ^ Fintype.card B)⁻¹ * ∑ τ, ‖E τ‖ := by
    intro C
    rw [coef, norm_mul, norm_inv, norm_pow, Complex.norm_two]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (le_of_eq ?_)) (by positivity)
    exact sum_congr rfl fun τ _ => by rw [norm_mul, norm_chi, mul_one]
  refine (sum_le_sum fun C _ => h C).trans (le_of_eq ?_)
  rw [sum_const, card_univ, Fintype.card_finset, nsmul_eq_mul, ← mul_assoc]
  push_cast
  rw [mul_inv_cancel₀ (by positivity), one_mul]

end SignExpansion
