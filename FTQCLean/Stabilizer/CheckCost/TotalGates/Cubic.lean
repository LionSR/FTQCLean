/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.TotalGates.Surplus

/-!
# The next scale in the inverse readout price

For a surcharge `g` growing faster than the cube root and
slower than the square root, examine the improvement beyond
`(3/14)g²/√k` savings. At this precision the new scale `g³/k`
diverges, but the original rounding and the position within
a square interval have bounded effect on the saving.
-/

open Filter Real Topology Symp.Checks.TripartiteLatin

namespace StabCode.Work

/-- The first and second scales of savings both diverge. -/
structure CubicSurplus (g : ℕ → ℝ) : Prop where
  above : Tendsto (fun k : ℕ => g k ^ 3 / k) atTop atTop
  below : Tendsto (fun k : ℕ => g k / √(k : ℝ)) atTop (𝓝 0)

namespace CubicSurplus

/-- Leading scale in whole units of depth, width or spare space. -/
noncomputable def first (g : ℕ → ℝ) (k : ℕ) := g k ^ 2 / √(k : ℝ)

/-- Scale of the additional savings. -/
noncomputable def second (g : ℕ → ℝ) (k : ℕ) := g k ^ 3 / k

/-- A trial a fixed number of second-order units above the leading prediction. -/
noncomputable def trial (g : ℕ → ℝ) (b : ℝ) (k : ℕ) :=
  ⌊3 / 14 * first g k + b * second g k⌋₊

variable {g : ℕ → ℝ}

theorem scales (g : ℕ → ℝ) (k : ℕ) : second g k * √(k : ℝ) = first g k * g k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [first, second]
  unfold first second
  field_simp
  rw [Real.sq_sqrt (by positivity)]

theorem cube (g : ℕ → ℝ) (k : ℕ) : first g k ^ 3 = second g k ^ 2 * √(k : ℝ) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [first, second]
  unfold first second
  field_simp
  rw [show √(k : ℝ) ^ 4 = (k : ℝ) ^ 2 by rw [show 4 = 2 * 2 by rfl, pow_mul, Real.sq_sqrt
    (by positivity)]]

variable (h : CubicSurplus g)
include h

theorem positive : ∀ᶠ k in atTop, 0 < g k := by
  filter_upwards [h.above.eventually (eventually_gt_atTop 0), eventually_gt_atTop 0] with k hh hk
  have hp := (lt_div_iff₀ (by positivity : 0 < (k : ℝ))).mp hh
  rw [zero_mul] at hp
  exact (show Odd 3 by decide).pow_pos_iff.mp hp

theorem first_tends : Tendsto (first g) atTop atTop := by
  apply tendsto_atTop_mono' _ _ h.above
  filter_upwards [h.below.eventually (gt_mem_nhds zero_lt_one), eventually_gt_atTop 0]
    with k ha hk
  have hg := (div_lt_one (by positivity)).mp ha
  apply le_of_mul_le_mul_right _ (by positivity : 0 < √(k : ℝ))
  exact (scales g k).le.trans (mul_le_mul_of_nonneg_left hg.le (by unfold first; positivity))

theorem ratios : Tendsto (fun k => second g k / first g k) atTop (𝓝 0) ∧
    Tendsto (fun k => first g k / g k) atTop (𝓝 0) ∧
    Tendsto (fun k => first g k / k.sqrt) atTop (𝓝 0) := by
  refine ⟨h.below.congr' ?_, h.below.congr' ?_, ?_⟩
  · filter_upwards [eventually_gt_atTop 0, h.positive] with k hk hg
    rw [div_eq_div_iff (by positivity) (by unfold first; positivity), mul_comm (g k), scales]
  · filter_upwards [h.positive, eventually_gt_atTop 0] with k hg hk
    unfold first
    field_simp
  have ht := (h.below.pow 2).div FastWindow.floor_ratio one_ne_zero
  norm_num at ht
  apply ht.congr'
  filter_upwards [FastWindow.root_tends.eventually (eventually_gt_atTop 0), eventually_gt_atTop 0]
    with k ht hk
  simp only [Pi.div_apply, first]
  field_simp

variable (b : ℝ)

private theorem raw_ratio :
    Tendsto (fun k => (3 / 14 * first g k + b * second g k) / first g k) atTop (𝓝 (3 / 14)) := by
  have hh := (h.ratios.1.const_mul b).const_add (3 / 14)
  rw [mul_zero, add_zero] at hh
  apply hh.congr'
  filter_upwards [h.first_tends.eventually (eventually_gt_atTop 0)] with k hk
  field_simp

private theorem raw_tends :
    Tendsto (fun k => 3 / 14 * first g k + b * second g k) atTop atTop := by
  apply ((h.raw_ratio b).pos_mul_atTop (by norm_num) h.first_tends).congr'
  filter_upwards [h.first_tends.eventually (eventually_gt_atTop 0)] with k hk
  exact div_mul_cancel₀ _ hk.ne'

theorem trial_tends : Tendsto (trial g b) atTop atTop :=
  tendsto_nat_floor_atTop.comp (h.raw_tends b)

theorem trial_first : Tendsto (fun k => (trial g b k : ℝ) / first g k) atTop (𝓝 (3 / 14)) := by
  have hh := (tendsto_nat_floor_div_atTop.comp (h.raw_tends b)).mul (h.raw_ratio b)
  rw [one_mul] at hh
  apply hh.congr'
  filter_upwards [(h.raw_tends b).eventually (eventually_gt_atTop 0)] with k hk
  exact div_mul_div_cancel₀ hk.ne'

theorem trial_second :
    Tendsto (fun k => ((trial g b k : ℝ) - 3 / 14 * first g k) / second g k) atTop (𝓝 b) := by
  have hh := (h.above.const_div_atTop 1).const_sub b
  rw [sub_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hh tendsto_const_nhds ?_ ?_
  · filter_upwards [h.above.eventually (eventually_gt_atTop 0)] with k hk
    change 0 < second g k at hk
    change b - 1 / second g k ≤ _
    rw [le_div_iff₀ hk, sub_mul, div_mul_cancel₀ _ hk.ne', trial]
    linarith only [Nat.lt_floor_add_one (3 / 14 * first g k + b * second g k)]
  filter_upwards [h.above.eventually (eventually_gt_atTop 0),
    (h.raw_tends b).eventually (eventually_ge_atTop 0)] with k hk hp
  change 0 < second g k at hk
  rw [div_le_iff₀ hk, trial]
  exact sub_le_iff_le_add'.mpr (Nat.floor_le hp)

theorem trial_small {u : ℕ → ℝ} (hu : Tendsto (fun k => first g k / u k) atTop (𝓝 0)) :
    Tendsto (fun k => (trial g b k : ℝ) / u k) atTop (𝓝 0) := by
  have hh := (h.trial_first b).mul hu
  rw [mul_zero] at hh
  apply hh.congr'
  filter_upwards [h.first_tends.eventually (eventually_gt_atTop 0)] with k hk
  exact div_mul_div_cancel₀ hk.ne'

theorem room : ∀ᶠ k in atTop, 65536 * (trial g b k + 2) ≤ k.sqrt :=
  FastWindow.eventually_room (h.trial_small b h.ratios.2.2)

end CubicSurplus

end StabCode.Work
