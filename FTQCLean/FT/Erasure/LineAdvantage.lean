/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.LinePoissonCapacity
import FTQCLean.FT.Erasure.LineFive

/-!
# Onset of a stabilizer advantage in the wide-pulse limit

The excess over the bare rate is nondecreasing in the trigger density.
The first strict improvement occurs above a single critical intensity,
which lies between the pairing endpoint and a finite two-check
witness. The gain is already strict at a loss fraction of 24/49.
-/

open Filter Finset PatternLoss Real
open scoped Topology

namespace HazardLoss.Line

variable {p u θ φ : ℝ}

theorem advantage_mono (m d : ℕ) (hp : 0 ≤ p) (hu : p ≤ u) (hu' : u ≤ 1) :
    advantage m d p ≤ advantage m d u := by
  have ho (f : Finset (Fin m) → ℝ) (hf : Monotone f) :=
    sum_faultWeight_mono (hf.comp (lost_mono (window m d)))
      (fun _ => hp) (fun _ => hu) (fun _ => hu')
  have he := (stabilizerOptimum_order (X := lost (window m d))
    (Y := lost (window m d)) (u := faultWeight fun _ => p)
    (v := faultWeight fun _ => u) ho).2
  rw [expected_card, expected_card] at he
  unfold advantage score
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, ← add_div]
  exact sub_le_sub (div_le_div_of_nonneg_right (by linarith only [he]) (Nat.cast_nonneg m)) le_rfl

/-- Once there is an improvement, its magnitude cannot decrease. -/
theorem continuum_advantage_mono (hθ : 0 ≤ θ) (h : θ ≤ φ) :
    continuumRate θ - (2 * exp (-θ) - 1) ≤ continuumRate φ - (2 * exp (-φ) - 1) := by
  rw [sub_le_iff_le_add]
  apply (continuum_variational hθ).2
  rintro _ ⟨d, m, hd, hm, rfl⟩
  have hp := (poisson_bounds hθ d).1
  have hu := (poisson_bounds (hθ.trans h) d).2.1
  have he : poisson θ d ≤ poisson φ d := by unfold poisson; gcongr
  have hs := (continuum_variational (hθ.trans h)).1
    (show finiteRate φ d m ∈ _ from ⟨d, m, hd, hm, rfl⟩)
  unfold finiteRate at hs ⊢
  linarith only [hs, advantage_mono m d hp he hu]

/-- A finite-resolution witness suffices even when the gain is arbitrarily
small. The finite array uses the exact Poisson probability at that resolution. -/
theorem continuum_gain_iff (hθ : 0 ≤ θ) :
    2 * exp (-θ) - 1 < continuumRate θ ↔
      ∃ d m : ℕ, 0 < d ∧ 0 < m ∧ 0 < advantage m d (poisson θ d) := by
  have h := continuum_variational hθ
  constructor
  · intro ht
    by_contra he
    apply ht.not_ge
    refine h.2 ?_
    rintro _ ⟨d, m, hd, hm, rfl⟩
    exact add_le_of_nonpos_left (le_of_not_gt fun hp => he ⟨d, m, hd, hm, hp⟩)
  rintro ⟨d, m, hd, hm, hp⟩
  exact (lt_add_of_pos_left _ hp).trans_le (h.1 ⟨d, m, hd, hm, rfl⟩)

/-- At density 2 log(7/5) the loss probability is 24/49 and the
two-check gain is at least 114/84035 above the bare rate of 1/49. -/
theorem continuum_gain_example :
    2 * exp (-(2 * log (7 / 5))) - 1 = 1 / 49 ∧
    1 / 49 + 114 / 84035 ≤ continuumRate (2 * log (7 / 5)) := by
  have hθ : 0 ≤ 2 * log (7 / 5) := mul_nonneg zero_le_two (log_nonneg (by norm_num))
  have hq : exp (-(2 * log (7 / 5) / 2)) = 5 / 7 := by
    rw [mul_div_cancel_left₀ _ (by norm_num), exp_neg, exp_log (by norm_num)]
    norm_num
  have he : 2 * exp (-(2 * log (7 / 5))) - 1 = 1 / 49 := by
    rw [← poisson_survival (by decide : 0 < 2), poisson, Nat.cast_ofNat, sub_sub_cancel, hq]
    norm_num
  exact ⟨he, le_trans (by rw [hq, he]; norm_num) (continuum_five_site hθ)⟩

/-- Last density at which the limiting bare rate is optimal among stabilizers. -/
noncomputable def gainThreshold : ℝ :=
  sSup {θ | 0 ≤ θ ∧ continuumRate θ ≤ 2 * exp (-θ) - 1}

/-- **Onset of a gain from stabilizer coding.** Below and at the threshold
the bare formula is exact for stabilizer encoders. Above it the gain is
strict and has a finite witness. The exact threshold remains open. -/
theorem gain_transition :
    1 / 2 ≤ gainThreshold ∧ gainThreshold < 2 * log (109 / 78) ∧
    ∀ θ : ℝ, 0 ≤ θ → (continuumRate θ = 2 * exp (-θ) - 1 ↔ θ ≤ gainThreshold) := by
  let A := {θ : ℝ | 0 ≤ θ ∧ continuumRate θ ≤ 2 * exp (-θ) - 1}
  have h₀ : (1 / 2 : ℝ) ∈ A := ⟨by norm_num, (continuum_paired (by norm_num) le_rfl).le⟩
  have hθ : 0 ≤ 2 * log (109 / 78) := mul_nonneg zero_le_two (log_nonneg (by norm_num))
  have hgain : 2 * exp (-(2 * log (109 / 78))) - 1 < continuumRate (2 * log (109 / 78)) := by
    refine lt_of_lt_of_le ?_ (continuum_five_site hθ)
    apply lt_add_of_pos_right
    rw [mul_div_cancel_left₀ _ (by norm_num), exp_neg, exp_log (by norm_num)]
    norm_num
  have hupper (t : ℝ) (ht : t ∈ A) : t < 2 * log (109 / 78) := by
    by_contra! h
    linarith only [hgain, ht.2, continuum_advantage_mono hθ h]
  have hb : BddAbove A := ⟨2 * log (109 / 78), fun t ht => (hupper t ht).le⟩
  have hc : ContinuousOn continuumRate (Set.Ici 0) := by
    refine Metric.continuousOn_iff.mpr fun t ht ε hε => ⟨ε / 2, by positivity, ?_⟩
    intro u hu h
    rw [Real.dist_eq] at h ⊢
    exact (continuum_dist hu ht).trans_lt (by linarith only [h])
  have hclosed : IsClosed A := isClosed_Ici.isClosed_le hc
    (show Continuous (fun t : ℝ => 2 * exp (-t) - 1) by fun_prop).continuousOn
  have hs : gainThreshold ∈ A := hclosed.csSup_mem ⟨_, h₀⟩ hb
  refine ⟨le_csSup hb h₀, hupper _ hs, ?_⟩
  intro t ht
  exact ⟨fun he => le_csSup hb ⟨ht, he.le⟩, fun h => le_antisymm
    (by linarith only [hs.2, continuum_advantage_mono ht h]) (continuum_bare ht)⟩

end HazardLoss.Line
