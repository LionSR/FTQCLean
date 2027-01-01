/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.TotalGates.CubicPrice

/-!
# Rounding a readout budget to individual units

When `g³/k` stays bounded we can keep the rounding to a single
resource unit. Write `A = g²/√k`. Test the ceiling of
`3√k + 7/3 - (3/14)A - x`. Taking the ceiling before comparing
the two prices is important at the endpoints of the intervals.
-/

open Filter Real Topology StabCode.Work.CubicSurplus
open Symp.Checks.TripartiteLatin hiding first

namespace StabCode.Work.Whole

variable {g : ℕ → ℝ} (h : GateSurplus g)

/-- Continuous reference cap for each of the three resources. -/
noncomputable def center (g : ℕ → ℝ) (k : ℕ) : ℝ :=
  3 * √(k : ℝ) + 7 / 3 - 3 / 14 * first g k

/-- The proposed integer cap. Positive `x` makes it tighter. -/
noncomputable def roundedCap (g : ℕ → ℝ) (x : ℝ) (k : ℕ) :=
  ⌈center g k - x⌉₊

/-- Saving at the proposed cap (`j=0`) or one unit farther (`j=1`). -/
noncomputable def cut (g : ℕ → ℝ) (x : ℝ) (j k : ℕ) :=
  3 * k.sqrt + 1 - roundedCap g x k + j

include h

theorem first_large : Tendsto (first g) atTop atTop := by
  apply (h.above.atTop_mul_atTop₀ h.above).congr
  intro k
  rw [← sq, div_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
  rfl

theorem first_small :
    Tendsto (fun k => first g k / g k) atTop (𝓝 0) ∧
    Tendsto (fun k => first g k / √(k : ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun k => first g k / k.sqrt) atTop (𝓝 0) := by
  have hf : Tendsto (fun k => first g k / √(k : ℝ)) atTop (𝓝 0) := by
    have hh := h.below.pow 2
    norm_num at hh
    exact hh.congr fun k => by rw [first, div_pow, sq (√(k : ℝ)), div_div]
  refine ⟨h.below.congr' ?_, hf, ?_⟩
  · filter_upwards [h.unbounded.eventually (eventually_gt_atTop 0)] with k hg
    unfold first
    field_simp
  have ht := hf.div FastWindow.floor_ratio one_ne_zero
  rw [zero_div] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with k hk
  exact div_div_div_cancel_right₀ (by positivity : √(k : ℝ) ≠ 0) _ _

theorem center_large : Tendsto (center g) atTop atTop := by
  apply tendsto_atTop_mono' _ _ (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [(first_small h).2.1.eventually (gt_mem_nhds zero_lt_one),
    eventually_gt_atTop 0] with k hk hp
  change √(k : ℝ) ≤ center g k
  unfold center
  linarith only [(div_lt_one (by positivity)).mp hk, Real.sqrt_nonneg (k : ℝ)]

variable (x : ℝ) (j : ℕ)

theorem rounded_range :
    ∀ᶠ k in atTop, 1 ≤ roundedCap g x k ∧ roundedCap g x k ≤ 3 * k.sqrt + 1 ∧
      center g k - x ≤ (roundedCap g x k : ℝ) ∧ (roundedCap g x k : ℝ) < center g k - x + 1 := by
  filter_upwards [(center_large h).eventually (eventually_gt_atTop x),
    (first_large h).eventually (eventually_gt_atTop (28 - 14 / 3 * x))] with k hc ha
  have hp := sub_pos.mpr hc
  refine ⟨Nat.ceil_pos.mpr hp, Nat.ceil_le.mpr ?_, Nat.le_ceil _, Nat.ceil_lt_add_one hp.le⟩
  push_cast
  unfold center
  linarith only [ha, Real.real_sqrt_le_nat_sqrt_succ (a := k)]

theorem cut_eq :
    ∀ᶠ k in atTop, cut g x j k + roundedCap g x k = 3 * k.sqrt + 1 + j := by
  filter_upwards [rounded_range h x] with k hk
  unfold cut
  omega

theorem cut_ratio :
    Tendsto (fun k => (cut g x j k : ℝ) / first g k) atTop (𝓝 (3 / 14)) := by
  have hs (c : ℝ) : Tendsto (fun k => 3 / 14 + c / first g k) atTop (𝓝 (3 / 14)) := by
    simpa using ((first_large h).const_div_atTop c).const_add (3 / 14)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hs (x + j - 6)) (hs (x + j)) ?_ ?_
  all_goals
    filter_upwards [cut_eq h x j, rounded_range h x, (first_large h).eventually
      (eventually_gt_atTop 0)] with k he hc hf
    have ht : (cut g x j k : ℝ) + roundedCap g x k = 3 * (k.sqrt : ℝ) + 1 + j := by
      exact_mod_cast he
    unfold center at hc
    first | rw [le_div_iff₀ hf, add_mul, div_mul_cancel₀ _ hf.ne']
          | rw [div_le_iff₀ hf, add_mul, div_mul_cancel₀ _ hf.ne']
    linarith only [hc.2.2.1, hc.2.2.2, ht, Real.real_sqrt_le_nat_sqrt_succ (a := k),
      Real.nat_sqrt_le_real_sqrt (a := k)]

theorem cut_pos : ∀ᶠ k in atTop, 1 ≤ cut g x j k := by
  filter_upwards [(cut_ratio h x j).eventually_const_lt (by norm_num : (0 : ℝ) < 3 / 14),
    (first_large h).eventually (eventually_gt_atTop 0)] with k hk hf
  have hp : (0 : ℝ) < cut g x j k := by simpa using (lt_div_iff₀ hf).mp hk
  exact_mod_cast hp

theorem cut_small {u : ℕ → ℝ} (hu : Tendsto (fun k => first g k / u k) atTop (𝓝 0)) :
    Tendsto (fun k => (cut g x j k : ℝ) / u k) atTop (𝓝 0) := by
  have ht := (cut_ratio h x j).mul hu
  rw [mul_zero] at ht
  apply ht.congr'
  filter_upwards [(first_large h).eventually (eventually_gt_atTop 0)] with k hk
  exact div_mul_div_cancel₀ hk.ne'

theorem room : ∀ᶠ k in atTop, 65536 * (cut g x j k + 2) ≤ k.sqrt :=
  FastWindow.eventually_room (cut_small h x j (first_small h).2.2)

end StabCode.Work.Whole
