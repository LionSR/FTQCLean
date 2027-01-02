/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.Protocol.Theorem

/-!
# Exponential decay at superlogarithmic distance

The threshold theorems of this directory bound a failure probability by a polynomial in the block
length times `ρ ^ d` with `ρ < 1`. Such a bound tends to zero when the distance grows faster than
the logarithm of the block length.

## Main results

* `tendsto_card_pow_mul_pow_zero_of_superlog`: `n_m ^ k * ρ ^ d_m → 0`.
* `tendsto_zero_of_le_card_div_mul_pow`: the same for a sequence dominated by such a product.
-/

/-- `n_m ^ k * ρ ^ d_m → 0` for `0 ≤ ρ < 1`, `n_m ≥ 2` and `d_m / log n_m → ∞`. -/
theorem tendsto_card_pow_mul_pow_zero_of_superlog {n d : ℕ → ℕ} {ρ : ℝ} (k : ℕ)
    (hn : ∀ m, 2 ≤ n m) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hsuper : Filter.Tendsto (fun m => (d m : ℝ) / Real.log (n m : ℝ))
      Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun m => (n m : ℝ) ^ k * ρ ^ d m) Filter.atTop (nhds 0) := by
  have hd : Filter.Tendsto (fun m => (d m : ℝ) / Real.log ((n m : ℝ) + 2))
      Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono (fun m => ?_) (hsuper.atTop_div_const two_pos)
    have h2 : (2 : ℝ) ≤ n m := by exact_mod_cast hn m
    have hlog : Real.log ((n m : ℝ) + 2) ≤ 2 * Real.log (n m) := by
      rw [show 2 * Real.log (n m) = Real.log ((n m : ℝ) ^ 2) by rw [Real.log_pow]; norm_num]
      exact Real.log_le_log (by linarith) (by nlinarith)
    rw [div_div, mul_comm (Real.log _)]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Real.log_pos (by linarith)) hlog
  simpa using ConstantOverhead.tendsto_rpow_mul_pow_zero_of_superlog (C := 1) (β := k)
    (fun m => two_pos.trans_le (hn m)) hd zero_le_one hρ0 hρ1

/-- A nonnegative sequence bounded by `N_m / A * ρ ^ d_m`, with `N_m` polynomial in `n_m`, tends to
zero when `0 ≤ ρ < 1` and `d_m / log n_m → ∞`. -/
theorem tendsto_zero_of_le_card_div_mul_pow {f : ℕ → ℝ} {N n d : ℕ → ℕ} {A C_B ρ : ℝ} {k : ℕ}
    (hf0 : ∀ m, 0 ≤ f m) (hf : ∀ m, f m ≤ (N m : ℝ) / A * ρ ^ d m) (hA : 0 ≤ A)
    (hN : ∀ m, (N m : ℝ) ≤ C_B * (n m : ℝ) ^ k) (hn : ∀ m, 2 ≤ n m) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hsuper : Filter.Tendsto (fun m => (d m : ℝ) / Real.log (n m : ℝ))
      Filter.atTop Filter.atTop) :
    Filter.Tendsto f Filter.atTop (nhds 0) := by
  have h := (tendsto_card_pow_mul_pow_zero_of_superlog k hn hρ0 hρ1 hsuper).const_mul (C_B / A)
  rw [mul_zero] at h
  refine squeeze_zero hf0 (fun m => (hf m).trans ?_) h
  calc (N m : ℝ) / A * ρ ^ d m ≤ C_B * (n m : ℝ) ^ k / A * ρ ^ d m := by
        gcongr; exact hN m
    _ = C_B / A * ((n m : ℝ) ^ k * ρ ^ d m) := by ring
