/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Coding.TransitionFilter
import FTQCLean.ForMathlib.Algebra.GridExtrapolation
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Suppressing binomial weights by polynomials

The square of a normalized Dirichlet kernel is bounded by one and
falls at least inversely with distance from zero. Its `r`-th power
compensates a binomial weight at cost exponential in `r` alone.
Interpolation extends this estimate to an exponential envelope on
the entire half-line.
-/

open Finset Real

namespace Polynomial.HammingFilter

variable {N r j D ℓ : ℕ}

private theorem choose_mul_pow_le {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hj : (j : ℝ) * u ≤ r) :
    ((j + r).choose r : ℝ) * u ^ r ≤ exp (2 * (r : ℝ)) := by
  calc
    _ ≤ (u + 1) ^ (j + r) := by
      rw [add_pow, mul_comm]
      simp only [one_pow, mul_one]
      exact single_le_sum (f := fun m => u ^ m * ((j + r).choose m : ℝ))
        (fun _ _ => by positivity) (mem_range.mpr (by omega))
    _ ≤ exp u ^ (j + r) := pow_le_pow_left₀ (by positivity) (add_one_le_exp _) _
    _ ≤ _ := by
      rw [← Real.exp_natCast_mul, exp_le_exp, Nat.cast_add, add_mul]
      linarith [mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) r) hu']

/-- The degree budget includes the pinned sites. There is no extra
factor for the volume of the shell or the size of the alphabet. -/
theorem exists_binomial_filter (hr : r ≤ N) :
    ∃ p : ℝ[X], (r + p.natDegree) ^ 2 ≤ 9 * r * N ∧ p.eval 0 = 1 ∧
      (∀ j : ℕ, 0 ≤ p.eval (j : ℝ)) ∧
      ∀ j : ℕ, j ≤ N → ((j + r).choose r : ℝ) * p.eval (j : ℝ) ≤ exp (2 * (r : ℝ)) := by
  rcases Nat.eq_zero_or_pos r with h | hr'
  · subst r
    exact ⟨1, by simp, by simp, by simp, by simp⟩
  let h := Nat.sqrt (N / r)
  have hh : 1 ≤ h :=
    Nat.le_sqrt.mpr ((Nat.le_div_iff_mul_le hr').mpr (by simpa using hr))
  have h₁ : h * h * r ≤ N := (Nat.le_div_iff_mul_le hr').mp (Nat.sqrt_le _)
  have h₂ : N ≤ (2 * h + 1) ^ 2 * r := by
    have hh' := (Nat.div_lt_iff_lt_mul hr').mp (Nat.lt_succ_sqrt (N / r))
    exact hh'.le.trans (Nat.mul_le_mul_right _ (by
      change (h + 1) * (h + 1) ≤ _
      rw [sq]
      gcongr <;> omega))
  obtain ⟨f, hf, h0, hb⟩ := exists_transition_filter N 0 h
  let a := 2 * (h : ℝ) + 1
  let p := C (a ^ 2)⁻¹ * f ^ 2
  have ha : 0 < a := by unfold a; positivity
  have he (x : ℝ) : p.eval x = f.eval x ^ 2 / a ^ 2 := by
    simp only [p, eval_mul, eval_C, eval_pow, inv_mul_eq_div]
  refine ⟨p ^ r, ?_, ?_, ?_, fun j hj => ?_⟩
  · have hp : p.natDegree ≤ 2 * h := by
      refine (natDegree_C_mul_le _ _).trans ?_
      rw [natDegree_pow]
      exact Nat.mul_le_mul_left 2 hf
    rw [natDegree_pow]
    calc
      _ ≤ (3 * r * h) ^ 2 := Nat.pow_le_pow_left (by
        nlinarith [Nat.mul_le_mul_left r hh, Nat.mul_le_mul_left r hp]) _
      _ = 9 * r * (h * h * r) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h₁
  · rw [Nat.cast_zero] at h0
    rw [eval_pow, he, h0]
    change (a ^ 2 / a ^ 2) ^ r = 1
    rw [div_self (by positivity), one_pow]
  · intro j
    rw [eval_pow, he]
    positivity
  · obtain ⟨hu, hu'⟩ := hb j (Nat.zero_le _) hj
    rw [Nat.cast_zero, sub_zero] at hu'
    rw [eval_pow, he]
    refine choose_mul_pow_le (by positivity) ((div_le_one (by positivity)).mpr hu) ?_
    rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm (r : ℝ)]
    refine hu'.trans ?_
    unfold a
    exact_mod_cast h₂

/-- Apply grid extrapolation to the product of the polynomial with
the rising binomial weight. The pinned degree has already been counted. -/
theorem binomial_filter_extrapolate (hD : 0 < D) {p : ℝ[X]} (hd : r + p.natDegree ≤ ℓ)
    (hp : ∀ j : ℕ, 0 ≤ p.eval (j : ℝ))
    (hf : ∀ j : ℕ, j ≤ 2 * D * (ℓ + 1) →
      ((j + r).choose r : ℝ) * p.eval (j : ℝ) ≤ exp (2 * (r : ℝ))) {j : ℕ} (hj : 0 < j) :
    ((j + r).choose r : ℝ) * p.eval (j : ℝ) ≤ exp (2 * (r : ℝ)) * 2 ^ (j / D) := by
  let q := C (r.factorial : ℝ)⁻¹ * (descPochhammer ℝ r).comp (X + C (r : ℝ))
  let a := exp (2 * (r : ℝ))
  let f := C a⁻¹ * (q * p)
  have ha : 0 < a := exp_pos _
  have he (i : ℕ) : f.eval (i : ℝ) = ((i + r).choose r : ℝ) * p.eval (i : ℝ) / a := by
    simp only [f, q, eval_mul, eval_C, eval_comp, eval_add, eval_X,
      Nat.cast_choose_eq_descPochhammer_div, Nat.cast_add, inv_mul_eq_div]
  have hg : f.natDegree ≤ ℓ := by
    refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
    refine le_trans (Nat.add_le_add_right ((natDegree_C_mul_le _ _).trans ?_) _) hd
    rw [natDegree_comp, descPochhammer_natDegree, natDegree_add_C, natDegree_X, mul_one]
  have ht : |f.eval (j : ℝ)| ≤ (2 : ℝ) ^ (j / D) := by
    refine abs_eval_nat_le_pow_two_div hD hg ?_ hj
    intro i _ hi
    rw [he, abs_of_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hp _)) ha.le)]
    exact (div_le_one ha).mpr (hf i hi)
  rw [he] at ht
  rw [mul_comm (exp _)]
  exact (div_le_iff₀ ha).mp (le_trans (le_abs_self _) ht)

end Polynomial.HammingFilter
