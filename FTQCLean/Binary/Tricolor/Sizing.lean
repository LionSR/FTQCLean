/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.Tricolor.Capacity

/-!
# Sizing binary tri-colored matchings by the number of triples

A direct inverse to the finite selection estimate. Rounding the
dimension to a multiple of three and solving the square-root
inequality preserve the square-root coefficient. The additive
constants are uniform, including at one triple.
-/

open Real

namespace F2.Tricolor

theorem rate_lower : 5 / 8 < rate := by
  rw [rate_eq]
  linarith [log_three_gt_d9, log_two_lt_d9]

theorem rate_upper : rate < 2 / 3 := by
  rw [rate_eq]
  linarith [log_three_lt_d9, log_two_gt_d9]

theorem penalty_upper : penalty < 5 / 3 := by
  have ht : log 2 < 7 / 10 := by linarith [log_two_lt_d9]
  nlinarith [penalty_sq, log_pos (by norm_num : (1 : ℝ) < 2)]

private theorem log_hundred : log 100 ≤ 5 := by
  have h := log_le_log (by norm_num : (0 : ℝ) < 100)
    (by norm_num : (100 : ℝ) ≤ 2 ^ 7)
  rw [log_pow] at h
  push_cast at h
  linarith [log_two_lt_d9]

theorem sq_scale {L : ℝ} (hL : 0 ≤ L) : √(L / rate) ^ 2 * rate = L := by
  have := rate_pos
  rw [sq_sqrt (by positivity), div_mul_cancel₀ _ rate_pos.ne']

theorem log_scale {L : ℝ} (hL : 0 ≤ L) : log (L + 1) ≤ 2 * √(L / rate) := by
  let x := √(L / rate)
  have hx : 0 ≤ x := sqrt_nonneg _
  have he : x ^ 2 * rate = L := sq_scale hL
  have hh : L + 1 ≤ (x + 1) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left (show rate ≤ 1 by linarith [rate_upper]) (sq_nonneg x)]
  have := log_le_log (by positivity) hh
  rw [log_pow] at this
  push_cast at this
  change log (L + 1) ≤ 2 * x
  linarith [log_le_sub_one_of_pos (by positivity : 0 < x + 1)]

theorem rounding {L : ℝ} (hl : 0 ≤ L) :
    ∃ q : ℕ, L + penalty * √((3 * q : ℕ) : ℝ) + log (((3 * q : ℕ) : ℝ) + 1) + 11 ≤
        (3 * q : ℕ) * rate ∧
      (3 * q : ℕ) * rate ≤ L + penalty * √(L / rate) + log (L + 1) + 30 := by
  let x := √(L / rate)
  let b := L + penalty * x + log (L + 1) + 28
  have hx : 0 ≤ x := sqrt_nonneg _
  have ha := rate_pos
  have hb : 0 ≤ b := by
    unfold b
    have := log_nonneg (show 1 ≤ L + 1 by linarith)
    have := penalty_pos
    positivity
  let q := ⌈b / (3 * rate)⌉₊
  let r : ℝ := ((3 * q : ℕ) : ℝ)
  have hr : 0 ≤ r := Nat.cast_nonneg _
  have hr₁ : b ≤ r * rate := by
    have he := (div_le_iff₀ (by positivity : 0 < 3 * rate)).mp (Nat.le_ceil (b / (3 * rate)))
    change b ≤ (q : ℝ) * (3 * rate) at he
    unfold r
    push_cast
    linarith
  have hr₂ : r * rate ≤ b + 2 := by
    have ht : (q : ℝ) < b / (3 * rate) + 1 := Nat.ceil_lt_add_one (by positivity)
    have he := (lt_div_iff₀ (by positivity : 0 < 3 * rate)).mp
      (show (q : ℝ) - 1 < b / (3 * rate) by linarith)
    unfold r
    push_cast
    linarith [rate_upper]
  have he : x ^ 2 * rate = L := sq_scale hl
  have h₁ : r ≤ (x + 7) ^ 2 := by
    apply le_of_mul_le_mul_right _ rate_pos
    have hlog : log (L + 1) ≤ 2 * x := log_scale hl
    unfold b at hr₂
    nlinarith [rate_lower, mul_le_mul_of_nonneg_right penalty_upper.le hx,
      mul_le_mul_of_nonneg_right rate_lower.le hx]
  have h₂ : √r ≤ x + 7 := sqrt_le_iff.mpr ⟨by positivity, h₁⟩
  have h₃ : log (r + 1) ≤ 5 + log (L + 1) := by
    have hh : r + 1 ≤ 100 * (L + 1) := by
      nlinarith [sq_nonneg (x - 7), mul_le_mul_of_nonneg_left rate_lower.le (sq_nonneg x)]
    have hv := log_le_log (by positivity) hh
    rw [log_mul (by norm_num) (by positivity)] at hv
    linarith [log_hundred]
  refine ⟨q, le_trans ?_ hr₁, by unfold b x at hr₂; linarith⟩
  change L + penalty * √r + log (r + 1) + 11 ≤ b
  unfold b
  linarith [mul_le_mul_of_nonneg_left h₂ penalty_pos.le, penalty_upper]

/-- Given the required number of triples, a uniform upper bound
on the number of bits needed for a matching. -/
theorem sized (n : ℕ) :
    ∃ r, Size n r ∧ r * rate ≤ log n + penalty * √(log n / rate) + log (log n + 1) + 30 := by
  have hl : 0 ≤ log n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    exact log_nonneg (by exact_mod_cast hn)
  obtain ⟨q, hq, ht⟩ := rounding hl
  obtain ⟨m, hm, hp, he⟩ := match_layer q
  refine ⟨_, hm.take ?_, ht⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · omega
  have h : log n ≤ log m := by linarith
  exact Nat.cast_le.mp ((log_le_log_iff (by positivity) (by positivity)).mp h)

end F2.Tricolor
