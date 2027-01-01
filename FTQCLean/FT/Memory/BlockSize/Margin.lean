/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Memory.BlockSize.RateUpper

/-!
# Finite estimates for the block exponent

For load `a = gp` below one the binary exponent per step is
`−log a − 1 + a` up to a relative error at most `2/(g−1)`.
This estimate is uniform all the way up to the critical load, where
the exponent vanishes quadratically.
-/

open Real BernoulliShift IsLocalStochastic.Count

namespace StabCode.Memory

variable {g n t : ℕ} {a p : ℝ}

/-- Limiting exponent at load `a`. -/
noncomputable def penalty (a : ℝ) := -log a - 1 + a

theorem penalty_lower (ha : 0 < a) (ha' : a ≤ 1) :
    (1 - a)^2 / (1 + a) ≤ penalty a := by
  have h := le_log_one_add_of_nonneg (div_nonneg (sub_nonneg.mpr ha') ha.le)
  rw [show 1 + (1 - a)/a = a⁻¹ by field_simp; ring, log_inv] at h
  have he : 2 * ((1 - a)/a) / ((1 - a)/a + 2) = (1 - a)^2 / (1 + a) + 1 - a := by
    field_simp
    ring
  rw [he] at h
  unfold penalty
  linarith

theorem penalty_pos (ha : 0 < a) (ha' : a < 1) : 0 < penalty a :=
  lt_of_lt_of_le (div_pos (pow_pos (sub_pos.mpr ha') 2) (by positivity))
    (penalty_lower ha ha'.le)

theorem penalty_upper (ha : 0 < a) : penalty a ≤ (1 - a)^2 / a := by
  have h := log_le_sub_one_of_pos (inv_pos.mpr ha)
  rw [log_inv] at h
  rw [penalty,div_eq_inv_mul]
  refine le_trans (b := a⁻¹ - 1 - 1 + a) (by linarith) (le_of_eq ?_)
  field_simp
  ring

theorem margin_exact (hg : 1 < g) (hp : 0 < p) :
    margin g p = -log (g * p) +
      ((g : ℝ) - 1) * (log (1 - (g : ℝ)⁻¹) - log (1 - p)) := by
  rw [margin,divergence,mul_add,← mul_assoc,← mul_assoc,mul_inv_cancel₀ (by positivity),
    mul_sub _ 1, mul_inv_cancel₀ (by positivity),log_inv,log_mul (by positivity) hp.ne']
  ring

private theorem log_fraction {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x * (log y - log x) ≤ y - x := by
  rw [← log_div hy.ne' hx.ne']
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hy hx)) hx.le
  rwa [mul_sub,mul_div_cancel₀ _ hx.ne',mul_one] at h

theorem margin_lower (hg : 1 < g) (hp : 0 < p) (hp' : p < 1) :
    penalty (g * p) ≤ margin g p := by
  have hg' : (1 : ℝ) < g := by exact_mod_cast hg
  have h := log_fraction (sub_pos.mpr (inv_lt_one_of_one_lt₀ hg')) (sub_pos.mpr hp')
  have ht := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) g)
  rw [← mul_assoc,mul_sub _ 1,mul_one,mul_inv_cancel₀ (by positivity),mul_sub (g : ℝ),
    mul_sub _ 1,mul_sub _ 1,mul_inv_cancel₀ (by positivity)] at ht
  rw [margin_exact hg hp,penalty]
  linarith

/-- Useful for numerical lower bounds with only one logarithm. -/
theorem margin_upper (hg : 1 < g) (hp : 0 < p) (ha : (g : ℝ) * p ≤ 1) :
    margin g p ≤ penalty (g * p) + (1 - g * p)^2 / ((g : ℝ) - g * p) := by
  have hg' : (1 : ℝ) < g := by exact_mod_cast hg
  have hp' : p < 1 := by nlinarith
  have hh := log_fraction (sub_pos.mpr hp') (sub_pos.mpr (inv_lt_one_of_one_lt₀ hg'))
  have hl : log (1 - (g : ℝ)⁻¹) - log (1 - p) ≤ (p - (g : ℝ)⁻¹)/(1 - p) := by
    rw [le_div_iff₀ (sub_pos.mpr hp')]
    linarith only [hh]
  rw [margin_exact hg hp]
  refine le_trans (add_le_add_right (mul_le_mul_of_nonneg_left hl
    (by linarith : (0 : ℝ) ≤ g - 1)) _) (le_of_eq ?_)
  rw [penalty,show (g : ℝ) - g * p = g * (1 - p) by ring]
  have := sub_pos.mpr hp'
  field_simp
  ring

/-- Multiplicative accuracy even for vanishing exponents. -/
theorem margin_bounds (hg : 1 < g) (hp : 0 < p) (ha : (g : ℝ) * p ≤ 1) :
    penalty (g * p) ≤ margin g p ∧
      margin g p ≤ (1 + 2 / ((g : ℝ) - 1)) * penalty (g * p) := by
  have hg' : (1 : ℝ) < g := by exact_mod_cast hg
  have h₁ : 0 < (g : ℝ) - 1 := by linarith
  have hh : (1 - g * p)^2 / 2 ≤ penalty (g * p) :=
    (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)).trans
      (penalty_lower (by positivity) ha)
  refine ⟨margin_lower hg hp (by nlinarith), (margin_upper hg hp ha).trans ?_⟩
  rw [add_mul,one_mul]
  refine add_le_add le_rfl ((div_le_div_of_nonneg_left (sq_nonneg _) h₁ (by linarith)).trans ?_)
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by linarith) h₁.le

/-- Round the exponential argument up to an integer to get a fully
rational test for a count tail. -/
theorem sharp_tilt (ht : 1 ≤ t) (hn : t ≤ n) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (ha : 0 ≤ a) {b : ℕ} (hb : n * p * a ≤ b) :
    sharp n t p ≤ (2.72 : ℝ)^b / (1 + a)^t := by
  obtain ⟨w,hw,he⟩ := (greatest_tail (X := Fin n) (by simpa) ht hp hp').1
  have h := hw.count_exponential hp (r := t) ha
  simp only [Nat.cast_le,Fintype.card_fin] at h he
  rw [he,exp_sub,exp_natCast_mul,exp_log (by positivity)] at h
  refine h.trans (div_le_div_of_nonneg_right ?_ (by positivity))
  refine (exp_le_exp.mpr hb).trans ?_
  rw [← mul_one (b : ℝ),exp_natCast_mul]
  exact pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_one_lt_d9]) _

end StabCode.Memory
