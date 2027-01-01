/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.TotalGates.CubicTransfer

/-!
# The two exact starting prices

At both true minima the fourth-root residual changes the leading
scale of the saving. In their difference only one term remains,
proportional to the difference between the minima after charging
`3k + 3⌊√k⌋ + 1` for the reference register.
-/

open Filter Real Topology

namespace StabCode.Work

/-- The amount by which the total optimum exceeds the optimal
premium charged on a reference register with `3⌊√k⌋+1` spares. -/
noncomputable def lengthMargin (k : ℕ) :=
  totalWork k - (3 * k + (3 * k.sqrt + 1) + premium k)

namespace CubicSurplus

/-- Residual of the premium at the true optimum. -/
noncomputable def base (k : ℕ) := correction k (premium k)

theorem base_bounds :
    ∀ᶠ k in atTop, 0 ≤ base k ∧ base k ≤ 5 * √√(k : ℝ) := by
  filter_upwards [TotalGates.eventually_room, TotalGates.eventually_between,
    TotalGates.fourth_tends.eventually (eventually_ge_atTop 2),
    eventually_correction (f := premium)
      (Eventually.of_forall fun k => ⟨le_rfl, (Fits.paired k).premium_le⟩)] with k hr ht hh he
  unfold base
  exact ⟨by linarith only [he.1, hh], by linarith only [TotalGates.lower hr, ht.2, hh]⟩

theorem margin_bounds :
    ∀ᶠ k in atTop, -2 ≤ totalCorrection k - base k - lengthMargin k ∧
      totalCorrection k - base k - lengthMargin k ≤ 1 ∧
      (lengthMargin k : ℝ) ≤ 5 * √√(k : ℝ) := by
  filter_upwards [TotalGates.eventually_room, TotalGates.eventually_between,
    TotalGates.fourth_tends.eventually (eventually_ge_atTop 2), base_bounds] with k hk ht hh he
  have hp : totalCorrection k - base k - lengthMargin k =
      3 * (k.sqrt : ℝ) + 1 - 3 * √(k : ℝ) := by
    unfold totalCorrection base correction lengthMargin
    rw [Nat.cast_sub (totalWork_lower hk)]
    push_cast
    ring
  have hl : -2 ≤ totalCorrection k - base k - lengthMargin k :=
    by linarith only [hp, Real.real_sqrt_le_nat_sqrt_succ (a := k)]
  exact ⟨hl, by linarith only [hp, Real.nat_sqrt_le_real_sqrt (a := k)],
    by linarith only [hl, ht.2, he.1, hh]⟩

variable {g : ℕ → ℝ} (h : CubicSurplus g)
include h

theorem add_base {p : ℕ → ℝ} (hp : ∀ᶠ k in atTop, 0 ≤ p k ∧ p k ≤ 5 * √√(k : ℝ)) :
    Tendsto (fun k => (g k + p k) / g k) atTop (𝓝 1) := by
  have hh := (h.gateSurplus.above.const_div_atTop 5).const_add 1
  rw [add_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
  · filter_upwards [hp, h.positive] with k hk hg
    exact (one_le_div hg).mpr (le_add_of_nonneg_right hk.1)
  filter_upwards [hp, h.positive] with k hk hg
  rw [add_div, div_self hg.ne', div_div_eq_mul_div]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right hk.2 hg.le)

/-- The quadratic terms in the two fourth-root residuals contribute only
a bounded number of units. Replacing the real reference length by the
integer one changes the saving by at most a bounded amount as well. -/
theorem min_shift :
    Tendsto (fun k =>
      (3 / 14 * (first (fun k => g k + totalCorrection k) k -
        first (fun k => g k + base k) k) - 3 / 7 * g k * lengthMargin k / √(k : ℝ)) /
          second g k) atTop (𝓝 0) := by
  have ht (a : ℝ) : Tendsto (fun k => a / second g k) atTop (𝓝 0) := h.above.const_div_atTop a
  have he : ∀ᶠ k in atTop,
      let x := 3 / 14 * (first (fun k => g k + totalCorrection k) k -
        first (fun k => g k + base k) k) - 3 / 7 * g k * lengthMargin k / √(k : ℝ)
      (-7 : ℝ) ≤ x ∧ x ≤ 7 := by
    filter_upwards [TotalGates.eventually_between, margin_bounds, base_bounds,
      h.below.eventually (gt_mem_nhds zero_lt_one), h.positive, eventually_gt_atTop 0]
      with k ht hm hb hh hg hk
    have hp := (div_lt_one (by positivity)).mp hh
    have hl := mul_le_mul_of_nonneg_left hm.1 hg.le
    have hu := mul_le_mul_of_nonneg_left hm.2.1 hg.le
    have h₁ := pow_le_pow_left₀ hb.1 hb.2 2
    have h₂ := pow_le_pow_left₀ ((Real.sqrt_nonneg _).trans ht.1) ht.2 2
    rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _)] at h₁ h₂
    dsimp only [first]
    rw [← sub_div, ← mul_div_assoc, ← sub_div, le_div_iff₀ (by positivity),
      div_le_iff₀ (by positivity)]
    constructor <;> linarith only [hl, hu, hp, h₁, h₂, sq_nonneg (base k),
      sq_nonneg (totalCorrection k), Real.sqrt_nonneg (k : ℝ)]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (ht (-7)) (ht 7) ?_ ?_
  · filter_upwards [he, h.above.eventually (eventually_gt_atTop 0)] with k hk hu
    exact div_le_div_of_nonneg_right hk.1 hu.le
  filter_upwards [he, h.above.eventually (eventually_gt_atTop 0)] with k hk hu
  exact div_le_div_of_nonneg_right hk.2 hu.le

end CubicSurplus

end StabCode.Work
