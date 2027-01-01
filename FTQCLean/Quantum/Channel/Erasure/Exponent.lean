/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Erasure.Error

/-!
# Finite bounds on the erasure reliability exponent

Tilt the whole capped error sum, including the low-loss layers, and
compare with the finite all-code lower bound. The cap is dominated
by any exponential with slope between zero and `log 4`. This permits
the same change of measure on the two sides of the estimate.
-/

open Finset Real BernoulliShift

namespace Capacity.Erasure

noncomputable section

variable {n k : ℕ} {p r : ℝ}

/-- Normalized half-redundancy. -/
def cutoff (n k : ℕ) : ℝ := (1 - (k : ℝ) / n) / 2

/-- Negative log optimal error per use, in nats. -/
def exponent (n k : ℕ) (p : ℝ) := -log (error n k p) / n

/-- The tilted loss rate at which the likelihood slope reaches `log 4`. -/
def critical (p : ℝ) := 4 * p / (1 + 3*p)

theorem critical_iff (hp : 0 < p) (hp' : p < 1) (hr : 0 < r) (hr' : r < 1) :
    r ≤ critical p ↔ slope p r ≤ log 4 := by
  have h₁ := sub_pos.mpr hp'
  have h₂ := sub_pos.mpr hr'
  rw [critical,le_div_iff₀ (by positivity),BernoulliShift.slope,← log_div hr.ne' hp.ne',
    ← log_div h₂.ne' h₁.ne',← log_div (by positivity) (by positivity),
    log_le_log_iff (by positivity) (by norm_num)]
  field_simp
  constructor <;> intro h <;> linarith only [h]

theorem cutoff_mul (hn : 0 < n) (k : ℕ) : n * cutoff n k = (n - (k : ℝ)) / 2 := by
  unfold cutoff
  field_simp

theorem capped_le {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ log 4) (n k j : ℕ) :
    capped n k j ≤ exp (((j : ℝ) - (n-k : ℝ)/2) * s) := by
  rw [capped_eq]
  rcases le_total 0 ((j : ℝ) - (n-k : ℝ)/2) with h|h
  · exact (min_le_left _ _).trans (one_le_exp (mul_nonneg h hs))
  exact (min_le_right _ _).trans (exp_le_exp.mpr (mul_le_mul_of_nonpos_left hs' h))

/-- Tilted achievability, without a polynomial prefactor. -/
theorem tilted_error (hn : 0 < n) (hk : k ≤ n) (hp : 0 < p) (hpr : p ≤ r)
    (hr : r < 1) (hc : r ≤ critical p) :
    error n k p ≤ exp (-(n * (divergence p r + (cutoff n k - r) * slope p r))) := by
  have hp' := hpr.trans_lt hr
  have hr₀ := hp.trans_le hpr
  have hslope := (critical_iff hp hp' hr₀ hr).mp hc
  refine (error_le_capped hp.le hp'.le hk).trans ?_
  conv_rhs => rw [← mul_one (exp _),← sum_erasureWeight (ι := Fin n) r,mul_sum]
  refine sum_le_sum fun S _ => ?_
  refine (mul_le_mul_of_nonneg_right (capped_le (slope_nonneg hp hpr hr) hslope n k S.card)
    (erasureWeight_nonneg hp.le hp'.le S)).trans_eq ?_
  rw [erasureWeight_eq,erasureWeight_eq,Fintype.card_fin,change_measure hp hp' hr₀ hr
    (by simpa using S.card_le_univ),← mul_assoc (exp _) (exp _),
    ← Real.exp_add,← cutoff_mul hn k]
  ring_nf

theorem exponent_lower (hk : 1 ≤ k) (hk' : k ≤ n) (hp : 0 < p) (hpr : p ≤ r)
    (hr : r < 1) (hc : r ≤ critical p) :
    divergence p r + (cutoff n k - r) * slope p r ≤ exponent n k p := by
  have hn : 0 < n := hk.trans hk'
  have h := (log_le_iff_le_exp (error_pos hp (hpr.trans hr.le) hk hk')).mpr
    (tilted_error hn hk' hp hpr hr hc)
  rw [exponent,le_div_iff₀ (by positivity)]
  linarith only [h]

theorem exponent_upper (hk : 1 ≤ k) (hk' : k ≤ n) (hp : 0 < p) (hpr : p ≤ r)
    (hr : r < 1) (hb : (n : ℝ) < 2 * (n * r - √n) + k) :
    exponent n k p ≤ divergence p r + slope p r / √n + log 8 / n := by
  have hn : 0 < n := hk.trans hk'
  have hp' := hpr.trans hr.le
  have hvar : 4 * n * r * (1 - r) ≤ √(n : ℝ) ^ 2 := by
    rw [sq_sqrt (by positivity)]
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg (2*r-1))]
  have hh := erasure_lower_band hn hp hpr hr (sqrt_pos_of_pos (by positivity)) hvar hb
  have he : exp (-(n * divergence p r + √n * slope p r + log 8)) ≤ error n k p := by
    apply le_error hp.le hp' hk'
    intro C
    have h := hh.trans (mul_le_mul_of_nonneg_left (C.erasure_tail_le hp.le hp' hk)
      (exp_pos _).le)
    rw [exp_neg,Real.exp_add,exp_log (by norm_num),inv_le_iff_one_le_mul₀ (by positivity)]
    linarith only [h]
  have he' := (le_log_iff_exp_le (error_pos hp hp' hk hk')).mpr he
  rw [exponent,div_le_iff₀ (by positivity)]
  have hz : slope p r / √n * n = √n * slope p r := by
    have h : 0 < √(n : ℝ) := by positivity
    field_simp
    rw [sq_sqrt (by positivity)]
  rw [add_mul,add_mul,hz,div_mul_cancel₀ _ (by positivity)]
  linarith only [he']

end

end Capacity.Erasure
