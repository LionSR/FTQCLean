/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Combinatorics.Additive.AP.Three.Behrend

/-!
# A tuned finite Behrend bound

Use Mathlib's `Behrend.bound_aux`, the sphere construction of
Behrend (1946), with dimension `k = ⌈√(2 log N / log 2)⌉` and
`d = ⌈(exp(log N / k) − 1)/2⌉` digits. The logarithmic loss is at
most `2√(2 log 2 log N) + log(log N + 1)/2 + 4`. This refinement
of the explicit finite constants uses the same leading term as
the classical Behrend sphere argument. All logs are natural.
-/

open Real

namespace Behrend

private theorem digit_log {x d : ℝ} (hx : 0 < x) (hd : (exp x - 1) / 2 ≤ d) :
    x - log 2 - 1 / x ≤ log d := by
  have hp : 0 < exp x - 1 := by linarith [add_one_le_exp x]
  have he := log_le_sub_one_of_pos (by positivity : 0 < exp x / (exp x - 1))
  rw [log_div (exp_pos _).ne' hp.ne', log_exp, div_sub_one hp.ne',
    sub_sub_cancel] at he
  have hh := log_le_log (by positivity) hd
  rw [log_div hp.ne' (by norm_num)] at hh
  linarith [one_div_le_one_div_of_le hx (show x ≤ exp x - 1 by linarith [add_one_le_exp x])]

private theorem loss {L k d : ℝ} (hl : 0 < L) (hk : 2 ≤ k)
    (hk₁ : √(2 * L / log 2) ≤ k) (hk₂ : k < √(2 * L / log 2) + 1)
    (hd : (exp (L / k) - 1) / 2 ≤ d) :
    L ≤ (k - 2) * log d - log k + 2 * √(2 * L * log 2) + log (L + 1) / 2 + 4 := by
  let b := √(2 * L / log 2)
  have ht : 0 < log 2 := log_pos (by norm_num)
  have hb : 0 < b := by unfold b; positivity
  have h₁ : b ≤ k := hk₁
  have h₂ : k < b + 1 := hk₂
  have h₃ : b ^ 2 * log 2 = 2 * L := by
    rw [show b ^ 2 = _ from sq_sqrt (by positivity : 0 ≤ 2 * L / log 2),
      div_mul_cancel₀ _ ht.ne']
  have h₄ : b ^ 2 ≤ 3 * L := by
    nlinarith [mul_le_mul_of_nonneg_left (show 2 / 3 ≤ log 2 by linarith [log_two_gt_d9])
      (sq_nonneg b)]
  have h₅ : √(2 * L * log 2) = b * log 2 := by
    rw [← h₃, mul_assoc, ← sq, ← mul_pow, sqrt_sq (by positivity)]
  have h₆ : 2 * (L / k) ≤ b * log 2 := by
    rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ b * log 2 by positivity)]
  have h₇ : (k - 2) * (1 / (L / k)) ≤ 3 := by
    rw [one_div, inv_div, ← mul_div_assoc, div_le_iff₀ hl]
    nlinarith [sq_nonneg (k - 1), mul_self_le_mul_self (by linarith : 0 ≤ k - 1)
      (by linarith : k - 1 ≤ b)]
  have h₈ : log k ≤ log (L + 1) / 2 + log 3 := by
    have hh : k ≤ 3 * √(L + 1) := by
      have hv : b ≤ 2 * √(L + 1) := by
        nlinarith [sq_sqrt (by positivity : 0 ≤ L + 1), sqrt_nonneg (L + 1)]
      linarith [(le_sqrt (by norm_num) (by positivity : 0 ≤ L + 1)).mpr
        (by linarith : (1 : ℝ) ^ 2 ≤ L + 1)]
    have := log_le_log (by linarith) hh
    rwa [log_mul (by norm_num) (by positivity), log_sqrt (by positivity), add_comm] at this
  have h₉ := mul_le_mul_of_nonneg_left
    (digit_log (div_pos hl (by linarith)) hd) (sub_nonneg.mpr hk)
  have hk' : k * (L / k) = L := mul_div_cancel₀ _ (by linarith)
  rw [h₅]
  linarith only [h₆, h₇, h₈, h₉, hk', mul_lt_mul_of_pos_right h₂ ht,
    log_two_gt_d9, log_three_lt_d9]

/-- Explicit finite logarithmic form of Behrend's lower bound,
using the optimal leading square-root coefficient of the
elementary sphere estimate. -/
theorem log_roth {N : ℕ} (hn : 2 ≤ N) :
    0 < rothNumberNat N ∧ log N ≤ log (rothNumberNat N) +
      2 * √(2 * log N * log 2) + log (log N + 1) / 2 + 4 := by
  let L := log N
  let k := ⌈√(2 * L / log 2)⌉₊
  have hl : log 2 ≤ L := log_le_log (by norm_num) (by exact_mod_cast hn)
  have ht : 0 < log 2 := log_pos (by norm_num)
  have hp : 0 < L := ht.trans_le hl
  have hk : 2 ≤ k := by
    have hh : (1 : ℝ) < √(2 * L / log 2) := by
      rw [lt_sqrt (by norm_num), one_pow, lt_div_iff₀ ht]
      linarith
    exact Nat.lt_ceil.mpr (by simpa)
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk₀ : 0 < (k : ℝ) := by linarith
  let x := exp (L / k)
  let d := ⌈(x - 1) / 2⌉₊
  have hx : 0 < (x - 1) / 2 := by
    unfold x
    exact div_pos (sub_pos.mpr (one_lt_exp_iff.mpr (by positivity))) (by norm_num)
  have hd : 0 < d := Nat.ceil_pos.mpr hx
  have he : (2 * d - 1) ^ k ≤ N := by
    have hv : (((2 * d - 1 : ℕ) : ℝ)) ≤ x := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      have : (d : ℝ) < (x - 1) / 2 + 1 := Nat.ceil_lt_add_one hx.le
      linarith
    have hh := pow_le_pow_left₀ (Nat.cast_nonneg _) hv k
    unfold x at hh
    rw [← exp_natCast_mul, mul_div_cancel₀ _ hk₀.ne', show L = log N from rfl,
      exp_log (by positivity)] at hh
    exact_mod_cast hh
  have hh := (bound_aux hd.ne' hk).trans (Nat.cast_le.mpr (rothNumberNat.mono he))
  refine ⟨Nat.cast_pos (α := ℝ) |>.mp (lt_of_lt_of_le (by positivity) hh), ?_⟩
  have h := log_le_log (by positivity) hh
  rw [log_div (by positivity) hk₀.ne', log_pow, Nat.cast_sub hk, Nat.cast_ofNat] at h
  have hs := loss hp hk' (Nat.le_ceil _) (Nat.ceil_lt_add_one (by positivity))
    (d := d) (Nat.le_ceil _)
  change L ≤ _
  linarith only [h, hs]

end Behrend
