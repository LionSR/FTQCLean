/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.RowContrast.Exponent

/-!
# A joint rate, distance, runtime and accuracy bound

The probability of an entire correct word is constrained twice.
The first power counts independent readout columns, the second
counts fresh decisions. The target error is at most one quarter.
-/

open Finset

namespace SurfaceComputation.ToggleLaw

variable {x p ε : ℝ} {w d k : ℕ}

theorem amplify (a : 0 ≤ x) (b : x ≤ 1) (n : ℕ) :
    x ^ n * (1 + n * (1 - x)) ≤ 1 := by
  refine (mul_le_mul_of_nonneg_left (one_add_mul_le_pow (by linarith : -2 ≤ 1 - x) n)
    (pow_nonneg a n)).trans ?_
  rw [← mul_pow]
  exact pow_le_one₀ (by nlinarith) (by nlinarith)

theorem penalty (a : 0 ≤ x) (b : x ≤ 1) (hk : 1 ≤ k) (he : ε ≤ 1 / 4)
    (h : 1 - ((1 + x ^ d) / 2) ^ k ≤ ε) :
    (k : ℝ) * d * (1 - x) ≤ 8 * ε := by
  let s := (1 + x ^ d) / 2
  have y : 0 ≤ s := by unfold s; positivity
  have u : s ≤ 1 := by unfold s; linarith only [pow_le_one₀ a b (n := d)]
  have z : 3 / 4 ≤ s ^ k := by change 1 - s ^ k ≤ ε at h; linarith
  have cap := (amplify y u k)
  have loss : 3 * k * (1 - x ^ d) ≤ 8 * ε := by
    have m := mul_le_mul_of_nonneg_right z (show 0 ≤ (k : ℝ) * (1 - s) from
      mul_nonneg (by positivity) (sub_nonneg.mpr u))
    change 1 - s ^ k ≤ ε at h
    unfold s at *
    linarith only [cap, m, h]
  have kd : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have gl : 1 / 3 ≤ x ^ d := by
    have v := mul_le_mul_of_nonneg_right kd (sub_nonneg.mpr (pow_le_one₀ a b (n := d)))
    linarith only [v, he, loss]
  have order := mul_le_mul_of_nonneg_right gl (show 0 ≤ (d : ℝ) * (1 - x) from
    mul_nonneg (by positivity) (sub_nonneg.mpr b))
  have residual : (d : ℝ) * (1 - x) ≤ 3 * (1 - x ^ d) := by
    linarith only [order, amplify a b d]
  linarith only [mul_le_mul_of_nonneg_left residual (Nat.cast_nonneg (α := ℝ) k), loss]

theorem needed (hp : 0 < p) (hu : p ≤ 1 / 2) (hk : 1 ≤ k) (he : ε ≤ 1 / 4)
    (h : 1 - ((1 + contrast p (Fin w) ^ d) / 2) ^ k ≤ ε) :
    (k : ℝ) * d * p * coefficient p ^ w ≤ 8 * ε * (w + 1 : ℝ) := by
  obtain ⟨a, b⟩ := range_contrast p (Fin w) hp (by linarith)
  have v := penalty a b.le hk he h
  have e := (limits hp.le hu w).1
  unfold overlap at e
  linarith only [mul_le_mul_of_nonneg_left e (show 0 ≤ (k : ℝ) * d by positivity),
    mul_le_mul_of_nonneg_right v (show 0 ≤ (w + 1 : ℝ) by positivity)]

end SurfaceComputation.ToggleLaw
