/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.Line.Comparison

/-!
# A continuum stabilizer capacity for wide pulses

At fixed density θ = wp, the fixed-width capacities have an ordinary
limit as the resolution w increases. This follows from the comparison
of spatial resolutions and requires no monotonicity in w. The limit
is nonincreasing and 2-Lipschitz in the density.
-/

open Filter Real PatternLoss
open scoped Topology

namespace HazardLoss.Line

/-- Limiting stabilizer capacity when the expected number of trigger
starts in one pulse width tends to θ. -/
noncomputable def continuumRate (θ : ℝ) : ℝ :=
  limsup (fun w : ℕ => stabilizerRate w (θ / w)) atTop

variable {θ φ : ℝ}

theorem continuum_limit (hθ : 0 ≤ θ) :
    Tendsto (fun w : ℕ => stabilizerRate w (θ / w)) atTop (𝓝 (continuumRate θ)) := by
  let f (w : ℕ) := stabilizerRate w (θ / w)
  rcases le_total θ 1 with hθ' | hθ'
  · have hb : ∀ᶠ w in atTop, 0 ≤ f w ∧ f w ≤ 1 := by
      filter_upwards [eventually_gt_atTop 0] with w hw
      obtain ⟨hp, hp', _⟩ := rate_density hw hθ hθ'
      exact stabilizerRate_bounds hw hp hp'
    have hl := isBoundedUnder_of_eventually_ge (hb.mono fun _ h => h.1)
    have hu := isBoundedUnder_of_eventually_le (hb.mono fun _ h => h.2)
    refine tendsto_of_le_liminf_of_limsup_le ?_ le_rfl hu hl
    change limsup f atTop ≤ liminf f atTop
    by_contra! h
    let δ := (limsup f atTop - liminf f atTop) / 5
    have hδ : 0 < δ := by unfold δ; linarith
    have hgap : liminf f atTop + 4 * δ < limsup f atTop := by unfold δ; linarith
    have hf := frequently_lt_of_lt_limsup hl.isCoboundedUnder_le hgap
    obtain ⟨d, hd, hd₂, hd'⟩ := (hf.and_eventually ((eventually_ge_atTop 2).and
      (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1 / δ + 1))))).exists
    have h₁ : 1 ≤ (d - 1 : ℝ) * δ := (div_le_iff₀ hδ).mp (by linarith only [hd'])
    have hle : f d - 4 * δ ≤ liminf f atTop := by
      refine le_liminf_of_le hu.isCoboundedUnder_ge ?_
      filter_upwards [eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually
        (eventually_ge_atTop ((d : ℝ) / δ))] with w hw hwd
      exact sub_le_iff_le_add.mpr (rate_resolution hd₂ hw hθ hθ' hδ h₁ ((div_le_iff₀ hδ).mp hwd))
    linarith only [hd, hle]
  have he : Tendsto f atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop θ)] with w hw hw'
    have hp : 0 ≤ θ / w := by positivity
    have hp' := (div_le_one (by positivity : (0 : ℝ) < w)).mpr hw'
    refine (rate_zero_of_coverage hw hp hp' ?_).symm
    linarith only [mul_div_cancel₀ θ (by positivity : (w : ℝ) ≠ 0), hθ', hp]
  change Tendsto f atTop (𝓝 (limsup f atTop))
  rwa [he.limsup_eq]

theorem continuum_order (hθ : 0 ≤ θ) (h : θ ≤ φ) :
    continuumRate φ ≤ continuumRate θ ∧ continuumRate θ - continuumRate φ ≤ 2 * (φ - θ) := by
  have hh : ∀ᶠ w : ℕ in atTop, stabilizerRate w (φ / w) ≤ stabilizerRate w (θ / w) ∧
      stabilizerRate w (θ / w) - stabilizerRate w (φ / w) ≤ 2 * (φ - θ) := by
    filter_upwards [eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop φ)] with w hw hw'
    have hw₀ : (0 : ℝ) < w := by positivity
    obtain ⟨ha, hb⟩ := stabilizerRate_order hw (div_nonneg hθ hw₀.le)
      (div_le_div_of_nonneg_right h hw₀.le) ((div_le_one hw₀).mpr hw')
    rw [mul_assoc, sub_mul, div_mul_cancel₀ _ hw₀.ne', div_mul_cancel₀ _ hw₀.ne'] at hb
    exact ⟨ha, hb⟩
  have ht := continuum_limit hθ
  have hp := continuum_limit (hθ.trans h)
  exact ⟨le_of_tendsto_of_tendsto hp ht (hh.mono fun _ h => h.1),
    le_of_tendsto (ht.sub hp) (hh.mono fun _ h => h.2)⟩

theorem continuum_dist (hθ : 0 ≤ θ) (hφ : 0 ≤ φ) :
    |continuumRate θ - continuumRate φ| ≤ 2 * |θ - φ| := by
  rcases le_total θ φ with h | h
  · obtain ⟨ha, hb⟩ := continuum_order hθ h
    rwa [abs_of_nonneg (sub_nonneg.mpr ha), abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
  obtain ⟨ha, hb⟩ := continuum_order hφ h
  rwa [abs_of_nonpos (sub_nonpos.mpr ha), abs_of_nonneg (sub_nonneg.mpr h), neg_sub]

/-- Convergence is uniform over all physical trigger probabilities.
A fixed finite density grid suffices because both curves are 2-Lipschitz. -/
theorem continuum_uniform {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w : ℕ in atTop, ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
      |stabilizerRate w p - continuumRate (min 1 (w * p))| < ε := by
  let a := ε / 8
  have ha : 0 < a := by unfold a; positivity
  let I := Finset.range (⌊1 / a⌋₊ + 1)
  have hgrid : ∀ᶠ w : ℕ in atTop, ∀ i ∈ I,
      |stabilizerRate w (i * a / w) - continuumRate (i * a)| < a := by
    refine (eventually_all_finset I).mpr fun i _ => ?_
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp
      (continuum_limit (by positivity : 0 ≤ (i : ℝ) * a)) a ha)
  filter_upwards [eventually_gt_atTop 0, hgrid] with w hw h
  intro p hp hp'
  let t := min 1 (w * p)
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : t ≤ 1 := min_le_left _ _
  have he : stabilizerRate w p = stabilizerRate w (t / w) := by
    rcases le_total (w * p) 1 with hθ | hθ
    · rw [show t = w * p from min_eq_right hθ, mul_div_cancel_left₀ _ (by positivity)]
    rw [rate_zero_of_coverage hw hp hp' (by linarith only [hθ, hp])]
    obtain ⟨hu, hu', hc⟩ := rate_density hw ht ht'
    rw [show t = 1 from min_eq_left hθ] at hc hu hu' ⊢
    exact (rate_zero_of_coverage hw hu hu' (by linarith only [hc, hu])).symm
  let i := ⌊t / a⌋₊
  have hi : i ∈ I := Finset.mem_range.mpr (Nat.lt_succ_of_le
    (Nat.floor_mono (div_le_div_of_nonneg_right ht' ha.le)))
  have hi' : i * a ≤ t := (le_div_iff₀ ha).mp (Nat.floor_le (div_nonneg ht ha.le))
  have hdist : |t - i * a| ≤ a := by
    rw [abs_of_nonneg (sub_nonneg.mpr hi')]
    have hc : t < ((i : ℝ) + 1) * a := (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one _)
    linarith only [hc]
  obtain ⟨ht₁, ht₂, ht₃⟩ := rate_density hw ht ht'
  obtain ⟨hi₁, hi₂, hi₃⟩ := rate_density hw (by positivity : 0 ≤ i * a) (hi'.trans ht')
  have hs := stabilizerRate_dist hw ht₁ ht₂ hi₁ hi₂
  rw [ht₃, hi₃] at hs
  have hc := continuum_dist ht (by positivity : 0 ≤ i * a)
  rw [abs_sub_comm (continuumRate t)] at hc
  rw [he]
  change |stabilizerRate w (t / w) - continuumRate t| < ε
  refine (abs_sub_le _ (stabilizerRate w (i * a / w)) _).trans_lt ?_
  have htri := abs_sub_le (stabilizerRate w (i * a / w)) (continuumRate (i * a))
    (continuumRate t)
  linarith only [hs, hdist, hc, h i hi, htri, ha, show ε = 8 * a by unfold a; ring]

end HazardLoss.Line
