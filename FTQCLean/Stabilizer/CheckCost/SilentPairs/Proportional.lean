/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.SilentPairs.Scaling

/-!
# Scaling with a constant factor on the pair allowance

Rounding and fixed positive factors do not change the leading
price. In particular the room reserved for higher-order errors
can be taken as a constant fraction of the target probability.
-/

open Real Filter
open scoped Topology

namespace StabCode

variable {n : ℕ} {u c : ℝ}

/-- A polynomial pair budget with an arbitrary constant coefficient. -/
noncomputable def scaledPairs (c u : ℝ) (n : ℕ) := ⌊c * (n : ℝ) ^ (1 + u)⌋₊

theorem pairScale_proportional (hc : 0 < c) (hu : 0 ≤ u) (hv : u ≤ 1) (hn : 2 ≤ n) :
    min 1 c * (n : ℝ) ^ u ≤ pairScale n (scaledPairs c u n) ∧
      pairScale n (scaledPairs c u n) ≤ (1 + 2 * c) * (n : ℝ) ^ u := by
  have hp : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hq : (0 : ℝ) < n := by linarith
  have h₁ : (1 : ℝ) ≤ n := by linarith
  have ht := one_le_rpow h₁ hu
  have hh : (n : ℝ) ^ (1 + u) = n * (n : ℝ) ^ u := by rw [rpow_add hq, rpow_one]
  have hf : (scaledPairs c u n : ℝ) ≤ c * (n * (n : ℝ) ^ u) := by
    rw [← hh]
    exact Nat.floor_le (by positivity)
  have hg : c * (n * (n : ℝ) ^ u) < (scaledPairs c u n : ℝ) + 1 := by
    rw [← hh]
    exact Nat.lt_floor_add_one _
  rw [pairScale]
  constructor
  · apply le_min
    · apply le_trans (mul_le_of_le_one_left (by positivity) (min_le_left _ _))
      simpa using rpow_le_rpow_of_exponent_le h₁ hv
    apply le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
    rw [← sub_le_iff_le_add', le_div_iff₀ hq]
    linarith only [hg, hp, show (0 : ℝ) ≤ scaledPairs c u n by positivity]
  refine (min_le_right _ _).trans ?_
  rw [← le_sub_iff_add_le', div_le_iff₀ hq]
  linarith only [hf, mul_le_mul_of_nonneg_left ht hq.le]

theorem silentRank_proportional (hc : 0 < c) (hu : 0 ≤ u) (hv : u ≤ 1) :
    Tendsto (fun n : ℕ => (silentRank n (scaledPairs c u n) : ℝ) / (log n / log 2))
      atTop (𝓝 (silentCoefficient u)) := by
  apply silentRank_limit_of_scale
  have hl : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hh (a : ℝ) : Tendsto (fun n : ℕ => log a / log n + u) atTop (𝓝 u) := by
    simpa using (hl.const_div_atTop (log a)).add_const u
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (hh (min 1 c)) (hh (1 + 2 * c))
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hp : 0 < n := by omega
    have ht : 0 < log n := log_pos (by exact_mod_cast (show 1 < n by omega))
    have he := log_le_log (by positivity) (pairScale_proportional hc hu hv hn).1
    rw [log_mul (by positivity) (by positivity), log_rpow (by positivity)] at he
    rw [le_div_iff₀ ht, add_mul, div_mul_cancel₀ _ ht.ne']
    exact he
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hp : 0 < n := by omega
  have ht : 0 < log n := log_pos (by exact_mod_cast (show 1 < n by omega))
  have he := log_le_log (lt_of_lt_of_le (by norm_num) (pairScale_ge hp _))
    (pairScale_proportional hc hu hv hn).2
  rw [log_mul (by positivity) (by positivity), log_rpow (by positivity)] at he
  rw [div_le_iff₀ ht, add_mul, div_mul_cancel₀ _ ht.ne']
  exact he

end StabCode
