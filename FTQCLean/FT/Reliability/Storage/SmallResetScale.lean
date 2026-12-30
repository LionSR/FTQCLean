/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Choosing the two lengths in the small-supply regime

Put z = √(n/k). Use K times the ceiling of z for the extra
radial increment w, and K times w for the number t of rounds
in a group. At sufficiently large widths, a fraction at most 1/K
of the register suffices for the active code. The other losses
in the normalized time estimate are also of order 1/K.
-/

open Real

namespace Reliability.ExactMemory.LocalFaults.Supply

variable {n k z K t w M S v : ℝ}

/-- The width and timing estimates in real variables, so that only
the two simple rounding inequalities on w are needed. -/
theorem small_parameters (hK : 4 ≤ K) (hk : 0 < k) (hz : K ≤ z)
    (he : n = k * z ^ 2) (hs : 160000 * K ^ 9 * n ≤ k ^ 2)
    (hw₀ : 0 ≤ w) (hw : w ≤ 2 * K * z) (ht : t = K * w) :
    4 * K * √n ≤ k ∧ 5 * K ^ 3 ≤ k ∧ t ≤ 2 * K ^ 2 * z ∧
      K * (256 * (2 * t + 1) ^ 4) ≤ n := by
  have hp : 0 < K := by linarith
  have hp' : 1 ≤ K := by linarith
  have hr : 1 ≤ z := hp'.trans hz
  have hz' : 0 < z := by linarith
  have hn : 0 < n := by rw [he]; positivity
  have hb : 160000 * K ^ 9 * z ^ 2 ≤ k := by
    apply le_of_mul_le_mul_left _ hk
    rw [he] at hs
    linarith only [hs]
  have hc : 5 * K ^ 3 ≤ k := by
    have hu := pow_le_pow_right₀ hp' (by decide : 3 ≤ 9)
    exact le_trans (b := 160000 * K ^ 9) (by linarith only [hu, pow_pos hp 3])
      ((le_mul_of_one_le_right (by positivity) (one_le_pow₀ hr)).trans hb)
  have hu : t ≤ 2 * K ^ 2 * z := by
    rw [ht]
    linarith only [mul_le_mul_of_nonneg_left hw hp.le]
  refine ⟨?_, hc, hu, ?_⟩
  · have hh : 16 * K ^ 2 ≤ 160000 * K ^ 9 := by
      linarith only [pow_le_pow_right₀ hp' (by decide : 2 ≤ 9), pow_pos hp 2]
    apply le_of_sq_le_sq _ hk.le
    rw [mul_pow, sq_sqrt hn.le]
    linarith only [mul_le_mul_of_nonneg_right hh hn.le, hs]
  have hs' : 1 ≤ K ^ 2 * z := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hp') hr
  have ht' : 2 * t + 1 ≤ 5 * K ^ 2 * z := by linarith only [hu, hs']
  have ht₀ : 0 ≤ 2 * t + 1 := by
    rw [ht]
    positivity
  calc
    _ ≤ K * (256 * (5 * K ^ 2 * z) ^ 4) := by gcongr
    _ = 160000 * K ^ 9 * z ^ 2 * z ^ 2 := by ring
    _ ≤ k * z ^ 2 := mul_le_mul_of_nonneg_right hb (sq_nonneg _)
    _ = n := he.symm

private theorem offset (hp : 0 < K) (hz : 0 < z) (hw : K * z ≤ w) :
    (v - 1 / K) / z ≤ w / (2 * w + 1) - (1 / 2 - v / z) := by
  have hw' : 0 < w := (mul_pos hp hz).trans_le hw
  have hu : 1 / (4 * w + 2) ≤ 1 / (K * z) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  rw [show w / (2 * w + 1) = 1 / 2 - 1 / (4 * w + 2) by field_simp; ring,
    sub_div, show 1 / K / z = 1 / (K * z) by ring]
  linarith only [hu]

/-- Recover the usable time after charging for the active block,
the extra radial increments and the incomplete last group. -/
theorem small_time (hK : 4 ≤ K) (hk : 0 < k) (hz : K ≤ z) (he : n = k * z ^ 2)
    (hw : K * z ≤ w) (ht : t = K * w) (hv : v ≤ 1) (hm : 0 ≤ M)
    (h₁ : 5 * K ^ 3 ≤ k) (h₂ : t ≤ 2 * K ^ 2 * z) (h₃ : K * M ≤ n)
    (h : (w / (2 * w + 1) - (1 / 2 - v / z)) * (n - M) ≤
      (1 + w / t) * (S + t) + 1) :
    (v - 4 / K) * (k * z) ≤ S := by
  have hp : 0 < K := by linarith
  have hr : 0 < z := hp.trans_le hz
  have hw' : 0 < w := (mul_pos hp hr).trans_le hw
  have ht' : 0 < t := by rw [ht]; positivity
  have hm' : M ≤ n := by linarith only [h₃, mul_le_mul_of_nonneg_right hK hm, hm]
  have hd := (mul_le_mul_of_nonneg_right (offset (v := v) hp hr hw)
    (sub_nonneg.mpr hm')).trans h
  have h₄ : (v - 1 / K) / z * n = (v - 1 / K) * (k * z) := by
    rw [he]
    field_simp
  have h₅ : (v - 1 / K) / z * M ≤ k * z / K := by
    refine le_trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (by linarith [one_div_pos.mpr hp] : v - 1 / K ≤ 1) hr.le) hm) ?_
    field_simp
    linarith only [h₃, he]
  have h₆ : (1 + w / t) * t + 1 ≤ k * z / K := by
    have ht'' : 1 ≤ K ^ 2 * z := one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (by linarith)) (by linarith)
    have hw'' : w ≤ t := by rw [ht]; exact le_mul_of_one_le_left hw'.le (by linarith)
    rw [add_mul, one_mul, div_mul_cancel₀ _ ht'.ne', le_div_iff₀ hp]
    exact (mul_le_mul_of_nonneg_right
      (by linarith only [h₂, hw'', ht''] : t + w + 1 ≤ 5 * K ^ 2 * z) hp.le).trans
      (by linarith only [mul_le_mul_of_nonneg_right h₁ hr.le])
  rw [mul_sub, h₄, mul_add] at hd
  have hu : (v - 3 / K) * (k * z) ≤ (1 + w / t) * S := by
    simp only [div_eq_mul_inv] at hd h₅ h₆ ⊢
    linarith only [hd, h₅, h₆]
  have hc : 1 + w / t = 1 + 1 / K := by rw [ht]; field_simp
  rw [hc] at hu
  apply le_of_mul_le_mul_left _ (show 0 < 1 + 1 / K by positivity)
  refine le_trans ?_ hu
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hv hp.le]

end Reliability.ExactMemory.LocalFaults.Supply
