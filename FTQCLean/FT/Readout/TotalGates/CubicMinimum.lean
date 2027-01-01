/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.TotalGates.CubicTransfer
import FTQCLean.Stabilizer.CheckCost.TotalGates.CubicMinimum

/-!
# Equal extra gates above the two actual minima

Write `Δ` for the nonnegative margin of the total optimum over
the premium optimum on the reference register. The difference
of optimized resource costs at the same extra `d` gates is

`(3/7)dΔ/√k + Θ(d³/k)`.

The second term is strictly positive. No estimate of the
relative oscillation of the two optimum prices is needed.
-/

open Filter Real Topology Asymptotics StabCode.Work StabCode.Work.CubicSurplus

namespace PauliReadout.Cubic

/-- The contribution of the different starting prices to the
resource gap. Computed using the two integer minima. -/
noncomputable def credit (d : ℕ → ℕ) (k : ℕ) :=
  3 / 7 * (d k : ℝ) * lengthMargin k / √(k : ℝ)

/-- Difference between the optimal costs per unit weight when
both budgets have exactly `d k` gates to spend above their minima. -/
noncomputable def extraGap (d : ℕ → ℕ) (R S : ℕ → ℕ → ℕ → ℕ) (w u k : ℕ) :=
  (resourceAtPremium k (premium k + d k) R : ℝ) / w -
    (resourceAtGates k (totalWork k + d k) S : ℝ) / u

variable {d : ℕ → ℕ} {w u : ℕ} {R S : ℕ → ℕ → ℕ → ℕ}
  (h : CubicSurplus (fun k => (d k : ℝ))) (r : ResourceCost R w) (hw : 0 < w)
  (s : ResourceCost S u) (hu : 0 < u)

private theorem exact_premium (d : ℕ → ℕ) (k : ℕ) :
    premiumBudget (fun i => (d i : ℝ) + base i) k = premium k + d k := by
  rw [premiumBudget, base, correction, show 23 / 3 * √(k : ℝ) +
    (d k + ((premium k : ℝ) - 23 / 3 * √(k : ℝ))) = ((premium k + d k : ℕ) : ℝ) by
    push_cast; ring, Nat.floor_natCast]

private theorem exact_total (d : ℕ → ℕ) (k : ℕ) :
    totalBudget (fun i => (d i : ℝ) + totalCorrection i) k = totalWork k + d k := by
  rw [totalBudget, totalCorrection, show 3 * (k : ℝ) + 32 / 3 * √(k : ℝ) +
    (d k + ((totalWork k : ℝ) - (3 * k + 32 / 3 * √(k : ℝ)))) =
      ((totalWork k + d k : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]

include h r hw s hu

theorem extra_bounds :
    Band (fun k => (extraGap d R S w u k - credit d k) / ((d k : ℝ) ^ 3 / k))
      (27 / 686) (99 / 686) := by
  have ht : ∀ᶠ k in atTop, 0 ≤ totalCorrection k ∧ totalCorrection k ≤ 5 * √√(k : ℝ) := by
    filter_upwards [TotalGates.eventually_between] with k hk
    exact ⟨(Real.sqrt_nonneg _).trans hk.1, by linarith only [hk.2, Real.sqrt_nonneg √(k : ℝ)]⟩
  have hh := (adjusted h r hw s hu (h.add_base base_bounds) (h.add_base ht)).shift h.min_shift
  rw [add_zero, add_zero] at hh
  apply hh.congr
  refine Eventually.of_forall fun k => ?_
  dsimp only [second, extraGap, credit]
  rw [exact_premium, exact_total]
  ring

/-- The gap dominates the full cubic scale even if the two
optima come from different physical lengths. -/
theorem extra_interval :
    ∀ᶠ k in atTop, credit d k + 1 / 26 * ((d k : ℝ) ^ 3 / k) < extraGap d R S w u k ∧
      extraGap d R S w u k < credit d k + 1 / 6 * ((d k : ℝ) ^ 3 / k) := by
  have hh := extra_bounds h r hw s hu
  filter_upwards [hh.1 (1 / 26) (by norm_num), hh.2 (1 / 6) (by norm_num),
    h.above.eventually (eventually_gt_atTop 0)] with k hl hu hk
  exact ⟨by linarith only [(lt_div_iff₀ hk).mp hl], by linarith only [(div_lt_iff₀ hk).mp hu]⟩

theorem extra_unbounded : Tendsto (extraGap d R S w u) atTop atTop := by
  apply tendsto_atTop_mono' _ _ (h.above.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 26))
  filter_upwards [extra_interval h r hw s hu] with k hk
  exact (le_add_of_nonneg_left (show 0 ≤ credit d k by unfold credit; positivity)).trans hk.1.le

theorem extra_theta :
    extraGap d R S w u =Θ[atTop] (fun k => (d k : ℝ) ^ 3 / k + credit d k) := by
  have hp := extra_interval h r hw s hu
  constructor
  · refine IsBigO.of_bound 1 ?_
    filter_upwards [hp, (extra_unbounded h r hw s hu).eventually (eventually_ge_atTop 0)]
      with k hk hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hx]
    have hl : 0 ≤ (d k : ℝ) ^ 3 / k := by positivity
    linarith only [hk.2, hl, le_abs_self ((d k : ℝ) ^ 3 / k + credit d k)]
  refine IsBigO.of_bound 26 ?_
  filter_upwards [hp] with k hk
  have hc : 0 ≤ credit d k := by unfold credit; positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity :
    0 ≤ (d k : ℝ) ^ 3 / k + credit d k)]
  linarith only [hk.1, hc, le_abs_self (extraGap d R S w u k)]

/-- When the saving scale already dominates the fourth root, the
baseline correction can be absorbed. This includes `d = ⌈k^(3/8)⌉`. -/
theorem extra_cubic (hd : ∀ᶠ k : ℕ in atTop, √√(k : ℝ) ≤ first (fun i => (d i : ℝ)) k) :
    extraGap d R S w u =Θ[atTop] (fun k => (d k : ℝ) ^ 3 / k) := by
  apply (extra_theta h r hw s hu).trans
  have hp : ∀ᶠ k in atTop, credit d k ≤ 3 * ((d k : ℝ) ^ 3 / k) := by
    filter_upwards [hd, margin_bounds, eventually_gt_atTop 0] with k hk hm hx
    have he := mul_le_mul_of_nonneg_left (hm.2.2.trans (mul_le_mul_of_nonneg_left hk
      (by norm_num : (0 : ℝ) ≤ 5))) (Nat.cast_nonneg (α := ℝ) (d k))
    have hs := scales (fun i => (d i : ℝ)) k
    change (d k : ℝ) ^ 3 / k * √(k : ℝ) = _ at hs
    rw [credit, div_le_iff₀ (by positivity), mul_assoc 3, hs]
    linarith only [he, mul_nonneg (Nat.cast_nonneg (α := ℝ) (d k))
      (Nat.cast_nonneg (α := ℝ) (lengthMargin k))]
  constructor
  · refine IsBigO.of_bound 4 ?_
    filter_upwards [hp] with k hk
    have hc : 0 ≤ credit d k := by unfold credit; positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      abs_of_nonneg (by positivity)]
    linarith only [hk]
  refine IsBigO.of_bound 1 ?_
  filter_upwards with k
  have hc : 0 ≤ credit d k := by unfold credit; positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity), one_mul]
  exact le_add_of_nonneg_right hc

end PauliReadout.Cubic
