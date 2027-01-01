/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.TotalGates.CubicDemand
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Premium.PanelPrice

/-!
# The smaller errors in the two price bounds

On the trial scale `ρ ∼ (3/14)g²/√k` the panel correction is
at most a constant times `√ρ`. The quadratic terms in the
price are `O(ρ²/√k)`. Neither contributes to the linear
saving in the gate budget.
-/

open Filter Real Topology Symp.Checks.TripartiteLatin

namespace StabCode.Work.CubicSurplus

/-- Common error in three times the premium. This also absorbs
the one-unit rounding of the reference length. -/
noncomputable def overhead (k ρ : ℕ) :=
  200 + 60 * ((reducedSpan k.sqrt ρ).sqrt.sqrt.sqrt.sqrt : ℝ) + 3 * (ρ : ℝ) ^ 2 / k.sqrt

variable {k ρ : ℕ}

/-- Keep the full linear credit coming from the reduced board. -/
theorem panel (hρ : 1 ≤ ρ) (hk : 65536 + 5500 * ρ ≤ k.sqrt) (ht : 172000 ≤ k.sqrt) :
    3 * (panelPrice k ρ : ℝ) + 51 / 7 * ρ + 3 ≤
      23 * k.sqrt + √(peakDemand k ρ : ℝ) + overhead k ρ := by
  have hp : 21 * (panelPrice k ρ : ℝ) + 51 * ρ ≤
      161 * k.sqrt + 7 * ((peakDemand k ρ).sqrt : ℝ) +
        420 * ((reducedSpan k.sqrt ρ).sqrt.sqrt.sqrt.sqrt : ℝ) + 1267 +
        8 * ((2 * ρ ^ 2 / k.sqrt : ℕ) : ℝ) := by exact_mod_cast panelPrice_bound hρ hk ht
  have hl : ((2 * ρ ^ 2 / k.sqrt : ℕ) : ℝ) ≤ 2 * (ρ : ℝ) ^ 2 / k.sqrt := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self _ _
  unfold overhead
  rw [mul_div_assoc]
  rw [mul_div_assoc] at hl
  linarith only [hp, hl, Real.nat_sqrt_le_real_sqrt (a := peakDemand k ρ),
    show 0 ≤ (ρ : ℝ) ^ 2 / k.sqrt by positivity]

theorem shift (hk : 0 < k.sqrt) : 72 + (shiftCost k.sqrt ρ : ℝ) ≤ overhead k ρ := by
  have ht : ((3 * ρ ^ 2 / (2 * k.sqrt) : ℕ) : ℝ) ≤ 3 * (ρ : ℝ) ^ 2 / k.sqrt := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast (Nat.mul_le_mul_left (3 * ρ ^ 2 / (2 * k.sqrt))
      (show k.sqrt ≤ 2 * k.sqrt by omega)).trans (Nat.div_mul_le_self _ _)
  unfold shiftCost overhead
  push_cast
  linarith only [ht, Nat.cast_nonneg (α := ℝ) (reducedSpan k.sqrt ρ).sqrt.sqrt.sqrt.sqrt]

private theorem panel_small (hρ : 6 ≤ ρ) (hk : 65536 + 5500 * ρ ≤ k.sqrt)
    (ht : k.sqrt ≤ (6 * ρ) ^ 3) :
    (reducedSpan k.sqrt ρ).sqrt.sqrt.sqrt.sqrt ^ 2 ≤ ρ := by
  have hb := (Offset.reducedSpan_le (by omega) hk).trans
    (Nat.mul_le_mul (by omega : 1 + 3 * ρ ≤ 4 * ρ) ((Nat.sub_le _ _).trans ht))
  apply le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) (Nat.zero_le _)
  rw [← pow_mul]
  apply ((sixteenth_le _).trans hb).trans
  nlinarith only [Nat.mul_le_mul_right (ρ ^ 4) (Nat.pow_le_pow_left hρ 4), Nat.zero_le (ρ ^ 4)]

variable {g : ℕ → ℝ} (h : CubicSurplus g) (b : ℝ)
include h

private theorem height : ∀ᶠ k in atTop, k.sqrt ≤ (6 * trial g b k) ^ 3 := by
  filter_upwards [h.above.eventually (eventually_ge_atTop 1),
    h.first_tends.eventually (eventually_gt_atTop 0),
    (h.trial_first b).eventually (lt_mem_nhds (by norm_num : (1 / 6 : ℝ) < 3 / 14))]
    with k hk hp ht
  change 1 ≤ second g k at hk
  have ha : first g k ≤ 6 * (trial g b k : ℝ) := by linarith only [(lt_div_iff₀ hp).mp ht]
  have hb : √(k : ℝ) ≤ first g k ^ 3 := by
    rw [cube]
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hk)
  exact_mod_cast ((Real.nat_sqrt_le_real_sqrt (a := k)).trans hb).trans
    (pow_le_pow_left₀ hp.le ha 3)

private theorem rounding :
    Tendsto (fun k => ((reducedSpan k.sqrt (trial g b k)).sqrt.sqrt.sqrt.sqrt : ℝ) /
      first g k) atTop (𝓝 0) := by
  have ht : Tendsto (fun k => √(trial g b k : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (h.trial_tends b))
  have hu := (h.trial_first b).div_atTop ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [h.first_tends.eventually (eventually_gt_atTop 0)] with k hk
    exact div_nonneg (by positivity) hk.le
  filter_upwards [h.height b, h.room b, (h.trial_tends b).eventually (eventually_ge_atTop 6),
    h.first_tends.eventually (eventually_gt_atTop 0)] with k hh hk hr hp
  have hw := panel_small hr (by omega) hh
  have hs : ((reducedSpan k.sqrt (trial g b k)).sqrt.sqrt.sqrt.sqrt : ℝ) ≤ √(trial g b k : ℝ) :=
    (Real.le_sqrt (by positivity) (by positivity)).mpr (by exact_mod_cast hw)
  have hx : 0 < √(trial g b k : ℝ) := by positivity
  rw [div_right_comm]
  apply div_le_div_of_nonneg_right _ hp.le
  rw [le_div_iff₀ hx]
  exact (mul_le_mul_of_nonneg_right hs hx.le).trans_eq (Real.mul_self_sqrt (by positivity))

theorem overhead_small :
    Tendsto (fun k => overhead k (trial g b k) / first g k) atTop (𝓝 0) := by
  have hh := ((h.first_tends.const_div_atTop 200).add ((h.rounding b).const_mul 60)).add
    (((h.trial_first b).mul (h.trial_small b h.ratios.2.2)).const_mul 3)
  norm_num at hh
  apply hh.congr
  intro k
  unfold overhead
  simp only [div_eq_mul_inv]
  ring

end StabCode.Work.CubicSurplus
