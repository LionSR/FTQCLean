/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.Tricolor.Behrend
import FTQCLean.Binary.WeightFloor.ThirdLayer
import FTQCLean.ForMathlib.Combinatorics.BehrendLog

/-!
# Quantitative binary tri-colored capacity

A finite version of Kleinberg–Sawin–Speyer, Theorems 2 and 13
(arXiv:1607.00047), for binary groups. The exact degree bound
`C(2q,q) ≤ 4^q` is smaller than the vertex count used to estimate
the modulus in the general proof. The coefficient in the loss
for dimension `r=3q` is `4 log 2 / √3` on `√r`.
-/

open Real

namespace F2.Tricolor

/-- Square-root loss coefficient in natural units. -/
noncomputable def penalty : ℝ := 4 * log 2 / √3

theorem penalty_pos : 0 < penalty := by unfold penalty; positivity

theorem penalty_sq : penalty ^ 2 = 16 * log 2 ^ 2 / 3 := by
  rw [penalty, div_pow, sq_sqrt (by norm_num)]
  ring

theorem penalty_lt : penalty < 2 := by
  have : log 2 < 7 / 10 := by linarith [log_two_lt_d9]
  nlinarith [penalty_sq, log_pos (by norm_num : (1 : ℝ) < 2)]

/-- Exact denominator and finite terms prior to simplifying
the degree and layer sizes. -/
theorem match_raw (q : ℕ) :
    let L := log (3 * (2 * q).choose q : ℕ)
    ∃ m, Size m (3 * q) ∧ 0 < m ∧
      (3 * q : ℕ) * rate ≤ log m + log 24 + 2 * √(2 * L * log 2) +
        log (L + 1) / 2 + 4 + log (6 * q + 1 : ℝ) / 2 := by
  let D := (2 * q).choose q
  let B := (3 * q).choose q
  have hd : 0 < D := Nat.choose_pos (by omega)
  have hb : 0 < B := Nat.choose_pos (by omega)
  obtain ⟨m, hm, hh⟩ := from_roth q
  obtain ⟨hn, hl⟩ := Behrend.log_roth (show 2 ≤ 3 * D by omega)
  have hp : 0 < m := Nat.pos_of_ne_zero fun h => by
    rw [h, mul_zero] at hh
    exact (Nat.mul_pos hb hn).not_ge hh
  have he : (B : ℝ) * rothNumberNat (3 * D) ≤ (24 * (m : ℝ)) * ((3 * D : ℕ) : ℝ) := by
    exact_mod_cast (show B * rothNumberNat (3 * D) ≤ 24 * m * (3 * D) by
      convert hh using 1
      unfold D
      ring)
  have hs := log_le_log (by positivity) he
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by norm_num) (by positivity)] at hs
  have ht := log_le_log (by positivity) (third_lower q)
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow, log_exp] at ht
  change (2 : ℕ) * ((3 * q : ℕ) * rate) ≤ log (6 * q + 1 : ℝ) + (2 : ℕ) * log B at ht
  refine ⟨m, hm, hp, ?_⟩
  change (3 * q : ℕ) * rate ≤ log m + log 24 + 2 * √(2 * log (3 * D : ℕ) * log 2) +
    log (log (3 * D : ℕ) + 1) / 2 + 4 + log (6 * q + 1 : ℝ) / 2
  norm_num only [Nat.cast_ofNat] at ht
  linarith only [hs, ht, hl]

private theorem layer_cost {L r : ℝ} (hr : 0 ≤ r) (hl : 0 ≤ L)
    (hu : L ≤ log 3 + (2 / 3) * r * log 2) :
    log 24 + 2 * √(2 * L * log 2) + log (L + 1) / 2 + 4 + log (2 * r + 1) / 2 ≤
      penalty * √r + log (r + 1) + 11 := by
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have h₃ : log 3 < 11 / 10 := by linarith [log_three_lt_d9]
  have ha : log 24 ≤ 16 / 5 := by
    rw [show (24 : ℝ) = 3 * 2 ^ 3 by norm_num, log_mul (by norm_num) (by norm_num), log_pow]
    push_cast
    linarith [log_two_lt_d9]
  have hv : 2 * √(2 * L * log 2) ≤ penalty * √r + 5 / 2 := by
    have ht : 2 * L * log 2 ≤ 25 / 16 + 4 / 3 * log 2 ^ 2 * r := by
      nlinarith [mul_le_mul_of_nonneg_right hu h₂.le,
        mul_le_mul h₃.le (show log 2 ≤ 7 / 10 by linarith [log_two_lt_d9]) h₂.le (by norm_num)]
    have hw : (penalty * √r) ^ 2 = (16 * log 2 ^ 2 / 3) * r := by
      rw [mul_pow, penalty_sq, sq_sqrt hr]
    have hp := mul_nonneg penalty_pos.le (sqrt_nonneg r)
    nlinarith [sq_sqrt (show 0 ≤ 2 * L * log 2 by positivity)]
  have hx : L + 1 ≤ 3 * (r + 1) := by
    nlinarith [mul_le_mul_of_nonneg_left (show log 2 ≤ 1 by linarith [log_two_lt_d9]) hr]
  have h₁ := log_le_log (by positivity) hx
  have h₄ := log_le_log (by positivity) (show 2 * r + 1 ≤ 2 * (r + 1) by linarith)
  rw [log_mul (by norm_num) (by positivity)] at h₁ h₄
  linarith [log_two_lt_d9]

/-- **Finite binary lower bound.** A subexponential loss with
fully specified constants for every multiple of three. -/
theorem match_layer (q : ℕ) :
    ∃ m, Size m (3 * q) ∧ 0 < m ∧ (3 * q : ℕ) * rate ≤ log m +
      penalty * √((3 * q : ℕ) : ℝ) + log (((3 * q : ℕ) : ℝ) + 1) + 11 := by
  obtain ⟨m, hm, hp, hh⟩ := match_raw q
  have hd := Nat.choose_pos (by omega : q ≤ 2 * q)
  have he := log_le_log (by positivity : 0 < (((3 * (2 * q).choose q : ℕ)) : ℝ))
    (Nat.cast_le.mpr (Nat.mul_le_mul_left 3 (Nat.choose_le_two_pow (2 * q) q)))
  have hl : 0 ≤ log (3 * (2 * q).choose q : ℕ) :=
    log_nonneg (by exact_mod_cast (by omega : 1 ≤ 3 * (2 * q).choose q))
  have hu := layer_cost (r := ((3 * q : ℕ) : ℝ)) (by positivity) hl (by
    rw [Nat.cast_mul 3 (2 ^ (2 * q)), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat,
      log_mul (by norm_num) (by positivity), log_pow] at he
    push_cast at he ⊢
    linarith)
  rw [show 2 * (((3 * q : ℕ)) : ℝ) = 6 * q by push_cast; ring] at hu
  exact ⟨m, hm, hp, by linarith only [hh, hu]⟩

end F2.Tricolor
