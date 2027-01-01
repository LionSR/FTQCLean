/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.TotalGates.Rates

/-!
# Oscillation of the absolute minimum

The single-panel family still attains the sharp lower envelope
after charging for the register. The upper envelope dominates
the unrestricted premium's upper envelope. The normalized
total cost has a full interval of subsequential limits.
-/

open Filter Real Topology Symp.Checks.TripartiteLatin

namespace StabCode.Work

open TotalGates

/-- The extra cost of the single panel over the minimum is
bounded uniformly, including the change in length. -/
theorem totalWork_single_gap {v : ℕ} (hv : 1 ≤ v)
    (hp : 56 ≤ (Sharp.logical v).sqrt.sqrt.sqrt) :
    3 * Sharp.logical v + (3 * Sharp.width v + 1) + Sharp.cost v ≤
      totalWork (Sharp.logical v) + 179 := by
  have := Sharp.gap hv
  have := Sharp.width_le hv
  have := totalWork_lower hp
  omega

theorem totalWork_single :
    Tendsto (totalScaled ∘ Sharp.logical) atTop (𝓝 (√14 / 3)) := by
  have hu := (fourth_tends.const_div_atTop 4).const_add (√14 / 3)
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (lower_limit.comp Sharp.unbounded)
    (hu.comp Sharp.unbounded) (Sharp.unbounded.eventually scaled_lower) ?_
  filter_upwards [eventually_ge_atTop 3, Sharp.unbounded.eventually (eventually_gt_atTop 0)]
    with v hv hk
  have ht := Sharp.width_le (v := v) (by omega)
  have hf : Fits (Sharp.logical v) (3 * (Sharp.logical v).sqrt + 4) (Sharp.cost v) :=
    (Sharp.design (by omega)).fits.mono (by omega) le_rfl
  have hp : 0 < √√(Sharp.logical v : ℝ) := by positivity
  simp only [Function.comp_apply, totalScaled, div_le_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne']
  linarith only [upper hf, Sharp.upper hv le_rfl]

theorem totalWork_liminf : liminf totalScaled atTop = √14 / 3 := by
  refine le_antisymm (liminf_le_of_le bounded_below fun _ ha =>
    ge_of_tendsto totalWork_single (Sharp.unbounded.eventually ha)) ?_
  exact lower_limit.liminf_eq.symm.le.trans (liminf_le_liminf scaled_lower
    lower_limit.isBoundedUnder_ge bounded_above.isCoboundedUnder_ge)

theorem premium_limsup_le_total :
    limsup (scaled premium) atTop ≤ limsup totalScaled atTop := by
  apply le_limsup_of_le bounded_above
  intro y hy
  have hu := (fourth_tends.const_div_atTop 2).const_add y
  rw [add_zero] at hu
  have hh : ∀ᶠ k in atTop, scaled premium k ≤ y + 2 / √√(k : ℝ) := by
    filter_upwards [hy, eventually_room, eventually_gt_atTop 0] with k hb hp hk
    have ht : 0 < √√(k : ℝ) := by positivity
    rw [totalScaled, div_le_iff₀ ht] at hb
    rw [scaled, div_le_iff₀ ht, add_mul, div_mul_cancel₀ _ ht.ne']
    linarith only [TotalGates.lower hp, hb]
  exact (limsup_le_limsup hh premium_scaled_bounded_below.isCoboundedUnder_le
    hu.isBoundedUnder_le).trans hu.limsup_eq.le

/-- The two envelopes are separated for the absolute budget too. -/
theorem totalWork_oscillation :
    liminf totalScaled atTop = √14 / 3 ∧
    √98 / 6 ≤ limsup totalScaled atTop ∧ limsup totalScaled atTop ≤ 29 * √6 / 18 := by
  have hu := scaled_upper_limit (29 * √6 / 18) 24 170
  exact ⟨totalWork_liminf, premium_oscillation.2.1.trans premium_limsup_le_total,
    (limsup_le_limsup scaled_upper bounded_below.isCoboundedUnder_le
      hu.isBoundedUnder_le).trans hu.limsup_eq.le⟩

theorem totalWork_no_limit (x : ℝ) : ¬ Tendsto totalScaled atTop (𝓝 x) := by
  intro ht
  obtain ⟨hl, hu, _⟩ := totalWork_oscillation
  rw [ht.liminf_eq] at hl
  rw [ht.limsup_eq, hl] at hu
  exact coefficients_differ.not_ge hu

/-- Every intermediate coefficient occurs, even though the
optimizer is free to change length at every payload. -/
theorem totalWork_spectrum (x : ℝ) :
    MapClusterPt x atTop totalScaled ↔ √14 / 3 ≤ x ∧ x ≤ limsup totalScaled atTop := by
  rw [← totalWork_liminf]
  apply mapClusterPt_iff_of_crossings bounded_below bounded_above
  intro ε he
  apply fourth_crossing (f := totalCorrection) (C := 14) _ x ε he
  intro k
  have hd : (totalWork k : ℝ) ≤ totalWork (k + 1) :=
    by exact_mod_cast totalWork_mono (Nat.le_succ k)
  unfold totalCorrection
  have hr := root_step k
  push_cast at hr ⊢
  linarith only [hd, hr]

theorem totalWork_cluster {x : ℝ} (hl : √14 / 3 ≤ x) (hu : x ≤ √98 / 6) :
    MapClusterPt x atTop totalScaled :=
  (totalWork_spectrum x).mpr ⟨hl, hu.trans totalWork_oscillation.2.1⟩

end StabCode.Work
