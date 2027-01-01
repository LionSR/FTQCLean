/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.Line.Continuum

/-!
# A single density parameter for arbitrary wide-pulse sequences

Even if the trigger density oscillates or is unbounded, its upper
limit after clipping at one determines the stabilizer capacity. The
array can have any length sequence with w → ∞ and w/n → 0.
-/

open Filter PatternLoss Real
open scoped Topology

namespace HazardLoss.Line

variable {w : ℕ → ℕ} {p : ℕ → ℝ} {θ φ δ : ℝ}

private theorem continuum_slack (hθ : 0 ≤ θ) (hφ : 0 ≤ φ) (hδ : 0 ≤ δ) (h : φ ≤ θ + δ) :
    continuumRate θ ≤ continuumRate φ + 2 * δ := by
  rcases le_total θ φ with h' | h'
  · linarith only [(continuum_order hθ h').2, h]
  exact (continuum_order hφ h').1.trans (le_add_of_nonneg_right (by positivity))

/-- Ordinary convergence when the trigger density has a finite limit. -/
theorem rate_density_limit (hw : Tendsto w atTop atTop) (hp : ∀ n, 0 ≤ p n)
    (hp' : ∀ n, p n ≤ 1) (h : Tendsto (fun n => w n * p n) atTop (𝓝 θ)) :
    Tendsto (fun n => stabilizerRate (w n) (p n)) atTop (𝓝 (continuumRate θ)) := by
  have hθ := ge_of_tendsto h (Eventually.of_forall fun n => mul_nonneg (Nat.cast_nonneg _) (hp n))
  have h₁ := (continuum_limit hθ).comp hw
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hw.eventually (eventually_gt_atTop 0),
    (tendsto_natCast_atTop_atTop.comp hw).eventually (eventually_ge_atTop θ),
    Metric.tendsto_nhds.mp h (ε / 4) (by positivity),
    Metric.tendsto_nhds.mp h₁ (ε / 2) (by positivity)] with n hn hw' hd hs
  have h₀ : (0 : ℝ) < w n := by positivity
  have he := stabilizerRate_dist hn (hp n) (hp' n) (div_nonneg hθ h₀.le)
    ((div_le_one h₀).mpr hw')
  rw [mul_div_cancel₀ _ h₀.ne'] at he
  simp only [Function.comp_apply, Real.dist_eq] at hd hs ⊢
  refine (abs_sub_le _ (stabilizerRate (w n) (θ / w n)) _).trans_lt ?_
  linarith only [hd, hs, he]

/-- The upper density relevant to the capacity is well defined even
when the raw densities are unbounded. -/
noncomputable def upperDensity (w : ℕ → ℕ) (p : ℕ → ℝ) : ℝ :=
  limsup (fun n => min 1 (w n * p n)) atTop

theorem rate_liminf_density (hw : Tendsto w atTop atTop)
    (hp : ∀ n, 0 ≤ p n) (hp' : ∀ n, p n ≤ 1) :
    liminf (fun n => stabilizerRate (w n) (p n)) atTop = continuumRate (upperDensity w p) := by
  let f n := stabilizerRate (w n) (p n)
  let g n := min 1 (w n * p n)
  have hg (n) : 0 ≤ g n := le_min zero_le_one (mul_nonneg (Nat.cast_nonneg _) (hp n))
  have hgl : IsBoundedUnder (· ≥ ·) atTop g :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall hg)
  have hgu : IsBoundedUnder (· ≤ ·) atTop g :=
    isBoundedUnder_of_eventually_le (Eventually.of_forall fun _ => min_le_left _ _)
  have hθ : 0 ≤ upperDensity w p :=
    (le_liminf_of_le hgu.isCoboundedUnder_ge (Eventually.of_forall hg)).trans
      (liminf_le_limsup hgu hgl)
  have hb : ∀ᶠ n in atTop, 0 ≤ f n ∧ f n ≤ 1 :=
    (hw.eventually (eventually_gt_atTop 0)).mono fun n hn => stabilizerRate_bounds hn (hp n) (hp' n)
  have hl := isBoundedUnder_of_eventually_ge (hb.mono fun _ h => h.1)
  have hu := (isBoundedUnder_of_eventually_le (hb.mono fun _ h => h.2)).isCoboundedUnder_ge
  have hm (δ) (hδ : 0 < δ) : ∀ᶠ n in atTop, |f n - continuumRate (g n)| < δ :=
    (hw.eventually (continuum_uniform hδ)).mono fun n hn => hn _ (hp n) (hp' n)
  refine le_antisymm ((liminf_le_iff hu hl).mpr ?_) ((le_liminf_iff hu hl).mpr ?_)
  · intro b hb
    let δ := (b - continuumRate (upperDensity w p)) / 4
    have hδ : 0 < δ := by unfold δ; linarith
    have hf := frequently_lt_of_lt_limsup hgl.isCoboundedUnder_le
      (sub_lt_self (upperDensity w p) hδ)
    refine (hf.and_eventually (hm δ hδ)).mono fun n hn => ?_
    have he := continuum_slack (hg n) hθ hδ.le (by linarith only [hn.1])
    linarith only [he, (abs_lt.mp hn.2).2, hδ, show 4 * δ = b - continuumRate
      (upperDensity w p) by unfold δ; ring]
  intro b hb
  let δ := (continuumRate (upperDensity w p) - b) / 4
  have hδ : 0 < δ := by unfold δ; linarith
  have ht := eventually_lt_of_limsup_lt (lt_add_of_pos_right (upperDensity w p) hδ) hgu
  filter_upwards [ht, hm δ hδ] with n hn hn'
  have he := continuum_slack hθ (hg n) hδ.le hn.le
  linarith only [he, (abs_lt.mp hn').1, hδ, show 4 * δ = continuumRate (upperDensity w p) - b by
    unfold δ; ring]

/-- Direct limit of the finite optima when the densities converge. -/
theorem score_density_limit (hw : Tendsto w atTop atTop) (hp : ∀ n, 0 ≤ p n)
    (hp' : ∀ n, p n ≤ 1) (hsize : Tendsto (fun n : ℕ => (w n : ℝ) / n) atTop (𝓝 0))
    (h : Tendsto (fun n => w n * p n) atTop (𝓝 θ)) :
    Tendsto (fun n => score n (w n) (p n)) atTop (𝓝 (continuumRate θ)) := by
  have hs := score_tracks_rate (hw.eventually (eventually_gt_atTop 0)) hp hp' hsize
  simpa only [sub_add_cancel, zero_add] using hs.add (rate_density_limit hw hp hp' h)

/-- **Wide-pulse capacity law.** Arbitrary, even unbounded, oscillations of
the pulse density enter through its clipped upper limit. Every strictly
smaller nonnegative rate admits uniformly sparse checks and square-root
distance and failure exponent in the number of pulse widths. -/
theorem capacity_density (hw : Tendsto w atTop atTop) (hp : ∀ n, 0 ≤ p n)
    (hp' : ∀ n, p n ≤ 1) (hsize : Tendsto (fun n : ℕ => (w n : ℝ) / n) atTop (𝓝 0)) :
    IsGreatest {R : ℝ | StabilizerAchievable (fun n => lost (window n (w n)))
      (fun n => faultWeight (fun _ => p n)) R} (continuumRate (upperDensity w p)) ∧
    ∀ R : ℝ, 0 ≤ R → R < continuumRate (upperDensity w p) →
      ∃ W, SparseRate (fun n => lost (window n (w n))) (fun n => faultWeight fun _ => p n)
        W (fun n => √((n : ℝ) / w n)) R := by
  have hw' := hw.eventually (eventually_gt_atTop 0)
  rw [← rate_liminf_density hw hp hp']
  exact ⟨stabilizer_capacity_varying hw' hp hp' hsize,
    fun _ => sparse_varying hw' hp hp' hsize⟩

end HazardLoss.Line
