/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Memory.MandatoryAnswer.ProtectedRank
import FTQCLean.Stabilizer.CheckCost.SilentPairs.Proportional

/-!
# Sharp check scaling at a prescribed silent-failure probability

In the sparse regime `n²p ≤ n^u`, a per-stage unconditional
silent-error allowance between `n^(1+u) p²` and a constant times
that amount costs exactly `u + (1-u)/H₂(1/3)` independent checks
per address bit to leading order. The noise can vary with `n`.
For `m` stages, divide the target by `m` before applying this rule.
-/

open Filter Real
open scoped Topology

namespace StabCode.Memory

variable {n : ℕ} {p δ c u : ℝ}

/-- Reserving half the silent-error allowance for triples and
larger supports suffices in this range of rates. -/
theorem protectedRank_band (hn : 2 ≤ n) (hu : u ≤ 1)
    (hp : 0 < p) (hs : (n : ℝ) ^ 2 * p ≤ (n : ℝ) ^ u)
    (hl : (n : ℝ) ^ (1 + u) * p ^ 2 ≤ δ)
    (hh : δ ≤ c * (n : ℝ) ^ (1 + u) * p ^ 2) (he : δ < 1) :
    silentRank n (scaledPairs c u n) ≤ protectedRank n p δ ∧
      protectedRank n p δ ≤ silentRank n (scaledPairs (1 / 2) u n) := by
  have h₁ : 1 ≤ n := by omega
  have h₂ : (0 : ℝ) < n := by positivity
  have ht : (n : ℝ) ^ u ≤ n := by
    simpa using rpow_le_rpow_of_exponent_le
      (by exact_mod_cast h₁ : (1 : ℝ) ≤ n) hu
  have hs' : (n : ℝ) * p ≤ 1 := by
    apply le_of_mul_le_mul_left _ h₂
    linarith only [hs, ht]
  constructor
  · refine protectedRank_lower hp.le (by exact le_trans (by positivity) hl) he ?_ ?_
    · exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le n 1)) hp.le).trans hs'
    exact hh.trans_lt (mul_lt_mul_of_pos_right (Nat.lt_floor_add_one _) (by positivity))
  apply protectedRank_upper
  have hb : (scaledPairs (1 / 2) u n : ℝ) ≤ 1 / 2 * (n : ℝ) ^ (1 + u) :=
    Nat.floor_le (by positivity)
  have hv := Nat.choose_le_pow_div (α := ℝ) 3 n
  rw [show Nat.factorial 3 = 6 by decide, Nat.cast_ofNat] at hv
  have hw : (n.choose 3 : ℝ) * p ≤ 1 / 2 * (n : ℝ) ^ (1 + u) := by
    rw [rpow_add h₂, rpow_one]
    linarith only [mul_le_mul_of_nonneg_right hv hp.le,
      mul_le_mul_of_nonneg_left hs h₂.le, show 0 ≤ (n : ℝ) * (n : ℝ) ^ u by positivity]
  linarith only [hl, mul_le_mul_of_nonneg_right (add_le_add hb hw) (sq_nonneg p)]

/-- **Operational interpolation theorem.** Optimize over all
binary stabilizers and all valid detectors. No smoothness or
independence condition on the rate sequence is needed. -/
theorem protectedRank_limit {P D : ℕ → ℝ}
    (hc : 0 < c) (hu : 0 ≤ u) (hv : u ≤ 1)
    (hp : ∀ᶠ n : ℕ in atTop, 0 < P n ∧ (n : ℝ) ^ 2 * P n ≤ (n : ℝ) ^ u)
    (hd : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (1 + u) * P n ^ 2 ≤ D n ∧
      D n ≤ c * (n : ℝ) ^ (1 + u) * P n ^ 2 ∧ D n < 1) :
    Tendsto (fun n : ℕ => (protectedRank n (P n) (D n) : ℝ) / (log n / log 2))
      atTop (𝓝 (silentCoefficient u)) := by
  have hh : ∀ᶠ n : ℕ in atTop, silentRank n (scaledPairs c u n) ≤ protectedRank n (P n) (D n) ∧
      protectedRank n (P n) (D n) ≤ silentRank n (scaledPairs (1 / 2) u n) := by
    filter_upwards [eventually_ge_atTop 2, hp, hd] with n hn h₁ h₂
    exact protectedRank_band hn hv h₁.1 h₁.2 h₂.1 h₂.2.1 h₂.2.2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (silentRank_proportional hc hu hv)
    (silentRank_proportional (by norm_num : (0 : ℝ) < 1 / 2) hu hv)
  · filter_upwards [eventually_gt_atTop 1, hh] with n hn h
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h.1)
      (div_nonneg (log_nonneg (by exact_mod_cast hn.le)) (log_nonneg (by norm_num)))
  filter_upwards [eventually_gt_atTop 1, hh] with n hn h
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h.2)
    (div_nonneg (log_nonneg (by exact_mod_cast hn.le)) (log_nonneg (by norm_num)))

end StabCode.Memory
