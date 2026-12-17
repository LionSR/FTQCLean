/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exponential moving averages and Adam's bias correction

The exponential moving average with decay `β` of a sequence `g₀, g₁, …` started at `0` is
`m₀ = 0`, `m_{t+1} = β m_t + (1 - β) g_t`, as used for both moments in Adam.

* `EMA.ema_eq`: the closed form `m_t = (1 - β) ∑_{s < t} β^{t-1-s} g_s`.
* `EMA.sum_weights`: the weights sum to `1 - β^t`, not to `1`: the zero initialization biases
  the average towards `0`.
* `EMA.ema_const`, `EMA.bias_corrected_const` (**Adam's bias correction**): for a constant
  sequence `m_t = (1 - β^t) c`, so the corrected estimate `m̂_t = m_t / (1 - β^t)` is exactly
  `c` for every `t ≥ 1`.
* `EMA.abs_ema_le`, `EMA.abs_bias_corrected_le`: if `|g_s| ≤ G` then `|m_t| ≤ (1 - β^t) G`
  and `|m̂_t| ≤ G`: the corrected estimate is a convex combination of the observations.

## References

* D. P. Kingma, J. Ba, *Adam: a method for stochastic optimization*, ICLR (2015), §3.
-/

open Finset

namespace EMA

/-- The exponential moving average with decay `β`, started at `0`. -/
def ema (β : ℝ) (g : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => β * ema β g t + (1 - β) * g t

/-- **The closed form of the moving average.** -/
theorem ema_eq (β : ℝ) (g : ℕ → ℝ) (t : ℕ) :
    ema β g t = (1 - β) * ∑ s ∈ range t, β ^ (t - 1 - s) * g s := by
  induction t with
  | zero => simp [ema]
  | succ t ih =>
    rw [ema, ih, sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul, mul_add,
      mul_sum, mul_sum, mul_sum]
    congr 1
    refine sum_congr rfl fun s hs => ?_
    have hs' : s < t := mem_range.1 hs
    rw [show t - s = (t - 1 - s) + 1 by omega, pow_succ]
    ring

/-- **The weights sum to `1 - β^t`.** -/
theorem sum_weights (β : ℝ) (t : ℕ) : (1 - β) * ∑ s ∈ range t, β ^ (t - 1 - s) = 1 - β ^ t := by
  have h' : ema β (fun _ => 1) t = 1 - β ^ t := by
    induction t with
    | zero => simp [ema]
    | succ t ih => rw [ema, ih]; ring
  have h := ema_eq β (fun _ => 1) t
  simpa [h'] using h.symm

/-- The moving average of a constant sequence. -/
theorem ema_const (β c : ℝ) (t : ℕ) : ema β (fun _ => c) t = (1 - β ^ t) * c := by
  induction t with
  | zero => simp [ema]
  | succ t ih => rw [ema, ih]; ring

theorem one_sub_pow_pos {β : ℝ} (h0 : 0 ≤ β) (h1 : β < 1) {t : ℕ} (ht : 1 ≤ t) :
    0 < 1 - β ^ t := by
  have : β ^ t < 1 := pow_lt_one₀ h0 h1 (by omega)
  linarith

/-- **Adam's bias correction is exact for constant inputs.** -/
theorem bias_corrected_const {β : ℝ} (h0 : 0 ≤ β) (h1 : β < 1) (c : ℝ) {t : ℕ} (ht : 1 ≤ t) :
    ema β (fun _ => c) t / (1 - β ^ t) = c := by
  have := (one_sub_pow_pos h0 h1 ht).ne'
  rw [ema_const]
  field_simp

/-- Bounded inputs give a bounded moving average. -/
theorem abs_ema_le {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) {g : ℕ → ℝ} {G : ℝ}
    (hg : ∀ s, |g s| ≤ G) (t : ℕ) : |ema β g t| ≤ (1 - β ^ t) * G := by
  rw [ema_eq, ← sum_weights β t, mul_assoc, mul_sum, sum_mul, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => ?_)
  rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - β),
    abs_of_nonneg (pow_nonneg h0 _)]
  have := mul_le_mul_of_nonneg_left (hg s) (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - β)
    (pow_nonneg h0 (t - 1 - s)))
  linarith

/-- **The bias-corrected estimate is bounded by the observations.** -/
theorem abs_bias_corrected_le {β : ℝ} (h0 : 0 ≤ β) (h1 : β < 1) {g : ℕ → ℝ} {G : ℝ}
    (hg : ∀ s, |g s| ≤ G) {t : ℕ} (ht : 1 ≤ t) : |ema β g t / (1 - β ^ t)| ≤ G := by
  have hpos := one_sub_pow_pos h0 h1 ht
  rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos, mul_comm]
  exact abs_ema_le h0 h1.le hg t

end EMA
