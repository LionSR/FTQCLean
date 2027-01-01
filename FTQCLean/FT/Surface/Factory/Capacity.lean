/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Register.Thresholds.Uniform

/-!
# Choosing a size budget for noisy waiting rounds

The factory size grows as the eighth power of the logarithmic
distance bound. A larger auxiliary budget M can absorb all the
extra register sweeps while changing the logarithm by only a
constant factor. The final location count uses the actual layout,
without charging unused capacity up to M.

-/

open Finset Matrix SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory

open Logical

namespace Sweep.Latency

private noncomputable def scale (A : ℝ) := 190023 * A ^ 8 * 2 ^ 8 * (Nat.factorial 8 : ℝ)

private theorem exp_majorant {A t : ℝ} (ha : 1 ≤ A) (ht : 0 ≤ t) :
    190023 * (A * t) ^ 8 ≤ scale A * Real.exp (t / 2) := by
  have h := Real.pow_div_factorial_le_exp (t / 2) (by positivity) 8
  calc
    _ = scale A * ((t / 2) ^ 8 / (Nat.factorial 8 : ℝ)) := by
      unfold scale
      norm_num
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by unfold scale; positivity)

private theorem fit {A x ε M : ℝ} (ha : 1 ≤ A) (hx : 0 ≤ x)
    (hε : 0 < ε) (hm : 0 < M) (hf : ε ≤ M)
    (cap : (3 * scale A ^ 2 + 1) * x ^ 2 / ε ≤ M) :
    190023 * (A * (1 + Real.log (M / ε))) ^ 8 * x ≤ M := by
  let t := 1 + Real.log (M / ε)
  have ht : 0 ≤ t := add_nonneg zero_le_one (Real.log_nonneg ((one_le_div hε).mpr hf))
  have sq : Real.exp (t / 2) ^ 2 ≤ 3 * (M / ε) := by
    rw [pow_two, ← Real.exp_add, add_halves]
    unfold t
    rw [Real.exp_add, Real.exp_log (div_pos hm hε)]
    exact mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le (by positivity)
  refine (mul_le_mul_of_nonneg_right (exp_majorant ha ht) hx).trans
    (le_of_sq_le_sq ?_ hm.le)
  calc
    _ = scale A ^ 2 * Real.exp (t / 2) ^ 2 * x ^ 2 := by rw [mul_pow, mul_pow]
    _ ≤ scale A ^ 2 * (3 * (M / ε)) * x ^ 2 := by gcongr
    _ = (3 * scale A ^ 2 * x ^ 2 / ε) * M := by ring
    _ ≤ ((3 * scale A ^ 2 + 1) * x ^ 2 / ε) * M := by gcongr; linarith
    _ ≤ M ^ 2 := by rw [pow_two M]; exact mul_le_mul_of_nonneg_right cap hm.le

/-- Choose a larger site budget to absorb waiting for a complete
factory. Its logarithm stays within a constant factor of the original scale. -/
theorem capacity (A : ℝ) (ha : 1 ≤ A) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ (N : ℕ) (ε : ℝ), 1 ≤ N → 0 < ε → ε ≤ 1 →
      ∃ M : ℕ, 1 ≤ M ∧ A * (1 + Real.log (M / ε)) ≤ L * (1 + Real.log (N / ε)) ∧
        190023 * (A * (1 + Real.log (M / ε))) ^ 8 * N ≤ M := by
  let D := 3 * scale A ^ 2 + 1
  have hd : 1 ≤ D := le_add_of_nonneg_left (by positivity)
  have hd' : 1 ≤ 2 * D := by linarith
  have ld := Real.log_nonneg hd'
  refine ⟨A * (2 + Real.log (2 * D)), one_le_mul_of_one_le_of_one_le ha (by linarith), ?_⟩
  intro N ε hN hε he
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have lz := Real.log_nonneg ((one_le_div hε).mpr (he.trans hn))
  let y := D * (N : ℝ) ^ 2 / ε
  have hy : 1 ≤ y := (one_le_div hε).mpr
    (he.trans (one_le_mul_of_one_le_of_one_le hd (one_le_pow₀ hn)))
  let M := ⌈y⌉₊
  have hm : y ≤ (M : ℝ) := Nat.le_ceil y
  have hm' := hy.trans hm
  refine ⟨M, by exact_mod_cast hm', ?_, fit ha (by positivity) hε
    (zero_lt_one.trans_le hm') (he.trans hm') hm⟩
  have hu : (M : ℝ) ≤ 2 * y := by
    have h : (M : ℝ) < y + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hq : (M : ℝ) / ε ≤ 2 * D * ((N : ℝ) / ε) ^ 2 := by
    calc
      _ ≤ 2 * y / ε := div_le_div_of_nonneg_right hu hε.le
      _ = _ := by unfold y; ring
  have hh := Real.log_le_log (by positivity) hq
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hh
  rw [mul_assoc A]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  push_cast at hh
  linarith [mul_nonneg ld lz]

end Sweep.Latency

end LatticeSurgery.Seam.Parallel.Register.Factory
