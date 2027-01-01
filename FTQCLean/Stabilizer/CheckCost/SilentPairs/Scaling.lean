/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.SilentPairs.Sizing

/-!
# Exact check-cost continuum for single correction with flags

For a budget of order `n^(1+u)` silent double supports, the
optimal redundancy per binary address bit converges to
`u + (1-u)/H₂(1/3)` throughout `0 ≤ u ≤ 1`. The general
limit theorem only assumes a growth exponent for the allowed
average degree plus one. Flags carry no promise of recovery.
-/

open Real Filter F2.Triangles F2.Tricolor
open scoped Topology

namespace StabCode

variable {n b : ℕ} {u : ℝ}

/-- Leading coefficient in independent checks per address bit. -/
noncomputable def silentCoefficient (u : ℝ) := u + (1 - u) * log 2 / rate

theorem silentCoefficient_eq (u : ℝ) :
    silentCoefficient u = (1 - gap * u) * (log 2 / rate) := by
  unfold silentCoefficient
  have := rate_pos
  field_simp
  linarith only [congrArg (fun a => u * a) gap_log]

theorem silentCoefficient_strictAnti : StrictAnti silentCoefficient := by
  intro u v huv
  rw [silentCoefficient_eq, silentCoefficient_eq]
  exact mul_lt_mul_of_pos_right (sub_lt_sub_left (mul_lt_mul_of_pos_left huv gap_pos) _)
    (div_pos (log_pos (by norm_num)) rate_pos)

private theorem small_remainder (hn : 1 < n) (b : ℕ) :
    ((silentRank n b : ℝ) * rate - (log n - gap * log (pairScale n b))) / log n ≤
      (4 / rate) / √(log n / rate) + 48 / log n := by
  have hp := Nat.zero_lt_of_lt hn
  have hl : 0 < log n := log_pos (by exact_mod_cast hn)
  have ha := rate_pos
  have hx : 0 < √(log n / rate) := by positivity
  have he := sq_scale hl.le
  have ht : (4 / rate) / √(log n / rate) = 4 * √(log n / rate) / log n := by
    field_simp
    linarith
  rw [ht, ← add_div, div_le_div_iff_of_pos_right hl]
  have hq := pairScale_ge hp b
  have hq' : 0 < pairScale n b := by linarith
  have hm := log_nonneg ((one_le_div hq').mpr (pairScale_le n b))
  have hu := log_le_log (by positivity) (div_le_self (Nat.cast_nonneg (α := ℝ) n) hq)
  have hs := sqrt_le_sqrt (div_le_div_of_nonneg_right hu ha.le)
  linarith only [silentRank_upper hp b, log_scale hm, hs,
    mul_le_mul_of_nonneg_right penalty_lt.le (sqrt_nonneg (log (n / pairScale n b) / rate))]

/-- The approximation error vanishes uniformly over the choice
of the budget sequence, even if its growth exponent oscillates. -/
theorem silentRank_remainder (B : ℕ → ℕ) :
    Tendsto (fun n : ℕ => ((silentRank n (B n) : ℝ) * rate -
      (log n - gap * log (pairScale n (B n)))) / log n) atTop (𝓝 0) := by
  have hl : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hs : Tendsto (fun n : ℕ => √(log n / rate)) atTop atTop :=
    tendsto_sqrt_atTop.comp (hl.atTop_div_const rate_pos)
  have hh : Tendsto (fun n : ℕ => (4 / rate) / √(log n / rate) + 48 / log n)
      atTop (𝓝 0) := by
    simpa using (hs.const_div_atTop (4 / rate)).add (hl.const_div_atTop 48)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
  · filter_upwards [eventually_gt_atTop 1] with n hn
    exact div_nonneg (sub_nonneg.mpr (silentRank_lower (Nat.zero_lt_of_lt hn) _))
      (log_pos (by exact_mod_cast hn)).le
  filter_upwards [eventually_gt_atTop 1] with n hn using small_remainder hn _

/-- General check law for a varying number of tolerated supports. -/
theorem silentRank_limit_of_scale {B : ℕ → ℕ}
    (h : Tendsto (fun n : ℕ => log (pairScale n (B n)) / log n) atTop (𝓝 u)) :
    Tendsto (fun n : ℕ => (silentRank n (B n) : ℝ) / (log n / log 2)) atTop
      (𝓝 (silentCoefficient u)) := by
  have hh := ((silentRank_remainder B).add
    (tendsto_const_nhds (x := (1 : ℝ)) |>.sub (h.const_mul gap))).mul_const (log 2 / rate)
  rw [zero_add, ← silentCoefficient_eq] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop 1] with n hn
  have := rate_pos
  have : 0 < log n := log_pos (by exact_mod_cast hn)
  have : 0 < log 2 := log_pos (by norm_num)
  field_simp
  ring

/-- A concrete polynomial allowance, rounded down to whole supports. -/
noncomputable def pairBudget (u : ℝ) (n : ℕ) := ⌊(n : ℝ) ^ (1 + u)⌋₊

theorem pairScale_power (hu : 0 ≤ u) (hv : u ≤ 1) (hn : 0 < n) :
    (n : ℝ) ^ u ≤ pairScale n (pairBudget u n) ∧
      pairScale n (pairBudget u n) ≤ 3 * (n : ℝ) ^ u := by
  have hp : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hq : (0 : ℝ) < n := by positivity
  have ht := one_le_rpow hp hu
  have hh : (n : ℝ) ^ (1 + u) = n * (n : ℝ) ^ u := by rw [rpow_add hq, rpow_one]
  have hf : ((pairBudget u n : ℕ) : ℝ) ≤ n * (n : ℝ) ^ u := by
    rw [← hh]
    exact Nat.floor_le (by positivity)
  have hg : (n : ℝ) * (n : ℝ) ^ u < (pairBudget u n : ℝ) + 1 := by
    rw [← hh]
    exact Nat.lt_floor_add_one _
  rw [pairScale]
  constructor
  · apply le_min
    · simpa using rpow_le_rpow_of_exponent_le hp hv
    rw [← sub_le_iff_le_add', le_div_iff₀ hq]
    nlinarith
  refine (min_le_right _ _).trans ?_
  rw [← le_sub_iff_add_le', div_le_iff₀ hq]
  nlinarith

theorem pairScale_limit (hu : 0 ≤ u) (hv : u ≤ 1) :
    Tendsto (fun n : ℕ => log (pairScale n (pairBudget u n)) / log n) atTop (𝓝 u) := by
  have hl : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hh : Tendsto (fun n : ℕ => log 3 / log n + u) atTop (𝓝 u) := by
    simpa using (hl.const_div_atTop (log 3)).add_const u
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
  · filter_upwards [eventually_gt_atTop 1] with n hn
    have hp := Nat.zero_lt_of_lt hn
    have he := log_le_log (by positivity) (pairScale_power hu hv hp).1
    rw [log_rpow (by positivity)] at he
    exact (le_div_iff₀ (log_pos (by exact_mod_cast hn))).mpr he
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hp := Nat.zero_lt_of_lt hn
  have he := log_le_log (lt_of_lt_of_le (by norm_num) (pairScale_ge hp _))
    (pairScale_power hu hv hp).2
  rw [log_mul (by norm_num) (by positivity), log_rpow (by positivity)] at he
  have hk : 0 < log n := log_pos (by exact_mod_cast hn)
  rw [div_le_iff₀ hk, add_mul, div_mul_cancel₀ _ hk.ne']
  exact he

/-- **Optimal check cost throughout the power-law range.**
Allowing `⌊n^(1+u)⌋` vulnerable double supports costs exactly
`u + (1-u)/H₂(1/3)` independent checks per address bit in the limit. -/
theorem silentRank_limit (hu : 0 ≤ u) (hv : u ≤ 1) :
    Tendsto (fun n : ℕ => (silentRank n (pairBudget u n) : ℝ) / (log n / log 2))
      atTop (𝓝 (silentCoefficient u)) :=
  silentRank_limit_of_scale (pairScale_limit hu hv)

end StabCode
