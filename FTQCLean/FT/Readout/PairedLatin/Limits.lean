/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.PairedLatin.Frontier

/-!
# Sharp resource constants with unrestricted code and circuit choice

At the paired Latin budget, the least possible depth is
`3√k+O(1)`. Even at the exact optimal work the minimum
number of additional wires has leading coefficient six.
Deadlines at or above the constructed clock preserve the
work coefficient, uniformly over the permitted widths.
-/

open Filter Real Topology StabCode.Work Symp.Checks.PairedLatin

noncomputable section

namespace PauliReadout

/-- At the paired budget the best possible saving in depth
over the constructed clock is bounded by an absolute constant. -/
theorem depthAtPremium_band {k : ℕ} (hk : 1122 ≤ k.sqrt.sqrt) :
    3 * k.sqrt ≤ depthAtPremium k (cost k) + 18765 ∧
      depthAtPremium k (cost k) ≤ 3 * k.sqrt + 1 := by
  have hs := slack_large (k := k) le_rfl (by omega)
  have ht : 1122 * k.sqrt.sqrt ≤ k.sqrt := by
    linarith only [Nat.mul_le_mul_right k.sqrt.sqrt hk, Nat.sqrt_le' k.sqrt]
  have hc : slack k (cost k) ^ 2 ≤ 10404 * k.sqrt := by
    linarith only [Nat.pow_le_pow_left hs 2, Nat.sqrt_le' k.sqrt]
  have hh := depthAtPremium_constant (Fits.paired k).premium_le (by omega) hc
  have hu := (depthAtPremium_bounds k).2
  rw [ticks, ite_eq_left (show 256 ≤ k.sqrt / 6 by omega)] at hu
  omega

/-- The true optimum over all lengths and control counts. -/
theorem depthAtPremium_limit :
    Tendsto (fun k : ℕ => (depthAtPremium k (cost k) : ℝ) / √(k : ℝ)) atTop (𝓝 3) := by
  have h : Tendsto (fun k : ℕ => (depthAtPremium k (cost k) : ℝ) / √(k : ℝ)) atTop
      (𝓝 ((3 : ℕ) / (1 : ℝ))) := by
    refine Nat.tendsto_of_fourth_root_error (a := 1) (b := 3) (c := 0) (d := 18765)
      (by decide) ?_
    filter_upwards [eventually_ge_atTop ((1122 ^ 2) ^ 2)] with k hk
    have := depthAtPremium_band (Nat.le_sqrt'.mpr (Nat.le_sqrt'.mpr hk))
    omega
  simpa using h

/-- This limit applies to the paired Latin budget, the exact
optimal work and every point in between. -/
theorem wiresAtPremium_limit {e : ℕ → ℕ}
    (he : ∀ᶠ k in atTop, premium k ≤ e k ∧ e k ≤ cost k) :
    Tendsto (fun k : ℕ => (wiresAtPremium k (e k) : ℝ) / √(k : ℝ)) atTop (𝓝 6) := by
  have h : Tendsto (fun k : ℕ => (wiresAtPremium k (e k) : ℝ) / √(k : ℝ)) atTop
      (𝓝 ((6 : ℕ) / (1 : ℝ))) := by
    refine Nat.tendsto_of_fourth_root_error (a := 1) (b := 6) (c := 14256) (d := 45738)
      (by decide) ?_
    filter_upwards [he] with k ⟨hl, hu⟩
    have := wiresAtPremium_bounds hl
    have hx : spare k (e k) ≤ onset k := spare_anti le_rfl hl
    have := (onset_bounds k).2
    have := (premium_paired k).2
    have := slack_bound hu
    omega
  simpa using h

theorem optimal_wires_limit :
    Tendsto (fun k : ℕ => (wiresAtPremium k (premium k) : ℝ) / √(k : ℝ)) atTop (𝓝 6) :=
  wiresAtPremium_limit (Eventually.of_forall fun k => ⟨le_rfl, (Fits.paired k).premium_le⟩)

/-- Deadlines at or above the constructed clock, optimizing
over all lengths and control counts. -/
theorem freeExcess_limit {T : ℕ → ℕ} (ht : ∀ᶠ k in atTop, ticks k ≤ T k) :
    Tendsto (fun k : ℕ => (freeExcess k (T k) : ℝ) / √(k : ℝ)) atTop (𝓝 (23 / 3)) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' premium_limit cost_limit
  · filter_upwards [ht] with k hk
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (freeExcess_paired hk).1)
      (Real.sqrt_nonneg _)
  filter_upwards [ht] with k hk
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (freeExcess_paired hk).2)
    (Real.sqrt_nonneg _)

/-- Prescribed physical length and budgets, even if their
growth rates differ. -/
theorem deadlineGates_limit {n A T : ℕ → ℕ}
    (h : ∀ᶠ k in atTop, k + room k ≤ n k ∧ n k - k ≤ A k ∧ ticks k ≤ T k) :
    Tendsto (fun k => ((deadlineGates (n k) k (A k) (T k) - (n k + 2 * k) : ℕ) : ℝ) /
      √(k : ℝ)) atTop (𝓝 (23 / 3)) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' premium_limit cost_limit
  · filter_upwards [h] with k ⟨hn, ha, ht⟩
    obtain ⟨hl, hg, -⟩ := paired_prices hn ha ht
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (Real.sqrt_nonneg _)
  filter_upwards [h] with k ⟨hn, ha, ht⟩
  have := (paired_prices hn ha ht).2.2.1
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (Real.sqrt_nonneg _)

end PauliReadout
