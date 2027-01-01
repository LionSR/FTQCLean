/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.Line.Poisson

/-!
# Exact quantum capacity below half a trigger per width

The Poisson comparison has the exact bulk survival exp(−θ) and is
paired through θ = 1/2. A common-survivor bound at every smaller
intensity applies on arbitrarily late arrays. In particular the
converse holds when the array parameters approach the endpoint from
above or oscillate past it by a vanishing amount.
-/

open Filter Finset Real PatternLoss
open scoped Topology

namespace HazardLoss.Line

variable {d : ℕ} {θ u : ℝ}

private theorem poisson_paired (hd : 0 < d) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1 / 2) :
    2 * d * poisson θ d ≤ 1 := by
  have h := mul_le_mul_of_nonneg_left (poisson_bounds hθ d).2.2 (Nat.cast_nonneg (α := ℝ) d)
  rw [mul_div_cancel₀ _ (by positivity)] at h
  linarith only [h, hθ']

/-- The bare rate is a lower bound at every intensity. -/
theorem continuum_bare (hθ : 0 ≤ θ) : 2 * exp (-θ) - 1 ≤ continuumRate θ := by
  apply ge_of_tendsto (poisson_limit hθ)
  filter_upwards [eventually_gt_atTop 0] with d hd
  rw [← poisson_survival hd]
  exact bare_le_stabilizerRate hd (poisson_bounds hθ d).1 (poisson_bounds hθ d).2.1

theorem continuum_paired (hθ : 0 ≤ θ) (hθ' : θ ≤ 1 / 2) :
    continuumRate θ = 2 * exp (-θ) - 1 := by
  refine le_antisymm ?_ (continuum_bare hθ)
  apply le_of_tendsto (poisson_limit hθ)
  filter_upwards [eventually_gt_atTop 0] with d hd
  obtain ⟨hp, hp', _⟩ := poisson_bounds hθ d
  rw [← poisson_survival hd]
  exact (capacity hd hp (poisson_paired hd hθ hθ')).2
    (stabilizer_limit hd hp hp').2.1.achievable

/-- Pair the lower Poisson intensity and charge for the two ends. The
actual process can have arbitrarily many extra triggers. -/
theorem commonBound_poisson (n : ℕ) (hd : 0 < d) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1 / 2)
    (hu : θ ≤ d * u) (hu' : u ≤ 1) :
    CommonBound (lost (window n d)) (faultWeight (fun _ => u))
      ((2 * exp (-θ) - 1) * n + d) := by
  let p := poisson θ d
  obtain ⟨hp, hp', hcost⟩ := poisson_bounds hθ d
  have hpu : p ≤ u := hcost.trans ((div_le_iff₀ (by positivity)).mpr (by rwa [mul_comm]))
  have ho (f : Finset (Fin n) → ℝ) (hf : Monotone f) :=
    sum_faultWeight_mono (hf.comp (lost_mono (window n d)))
      (fun _ => hp) (fun _ => hpu) (fun _ => hu')
  have hpair := poisson_paired hd hθ hθ'
  obtain ⟨Q, _⟩ := paired n hd hp hpair
  refine (CommonBound.of_lower ho
    (faultWeight_nonneg (fun _ => hp.trans hpu) (fun _ => hu'))
    (Q.commonBound (sum_faultWeight _))).mono ?_
  rw [Fintype.card_fin, expected_card]
  have hb := (boundary n d hp hp').1
  rw [poisson_survival hd] at hb
  have h₀ := Nat.cast_nonneg (α := ℝ) d
  linarith only [hb, mul_le_mul_of_nonneg_left hpair h₀, mul_nonneg h₀ hp]

variable {w : ℕ → ℕ} {p : ℕ → ℝ} {R : ℝ}

theorem upperDensity_nonneg (w : ℕ → ℕ) (hp : ∀ n, 0 ≤ p n) : 0 ≤ upperDensity w p := by
  have hu : IsBoundedUnder (· ≤ ·) atTop (fun n => min 1 (w n * p n)) :=
    isBoundedUnder_of_eventually_le (Eventually.of_forall fun _ => min_le_left _ _)
  refine le_limsup_of_le hu fun b h => ?_
  obtain ⟨n, hn⟩ := h.exists
  exact (le_min zero_le_one (mul_nonneg (Nat.cast_nonneg _) (hp n))).trans hn

/-- A quantum converse at any intensity up to half a trigger per width
that is approached or exceeded at arbitrarily late array sizes. -/
theorem le_of_upperDensity (hw : ∀ᶠ n in atTop, 0 < w n)
    (hp : ∀ n, 0 ≤ p n) (hp' : ∀ n, p n ≤ 1)
    (hsize : Tendsto (fun n : ℕ => (w n : ℝ) / n) atTop (𝓝 0))
    (hθ : θ ≤ upperDensity w p) (hθ' : θ ≤ 1 / 2)
    (ha : Achievable (fun n => lost (window n (w n))) (fun n => faultWeight fun _ => p n) R) :
    R ≤ 2 * exp (-θ) - 1 := by
  have h : Tendsto (fun x : ℝ => 2 * exp (-x) - 1) (𝓝[<] θ) (𝓝 (2 * exp (-θ) - 1)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    exact (show Continuous (fun x : ℝ => 2 * exp (-x) - 1) by fun_prop).continuousAt
  refine ge_of_tendsto h ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : x < θ := hx
  let y := max 0 x
  have hy : 0 ≤ y := le_max_left _ _
  have hy' : y ≤ 1 / 2 := max_le (by norm_num) (hx'.le.trans hθ')
  have hb : 0 ≤ 2 * exp (-y) - 1 := by linarith only [hy', add_one_le_exp (-y)]
  refine le_trans (b := 2 * exp (-y) - 1) ?_ (by
    gcongr
    exact le_max_right _ _)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  refine ha.le_of_frequent_commonBound
    (fun n => faultWeight_nonneg (fun _ => hp n) (fun _ => hp' n))
    (fun _ => sum_faultWeight _) (add_nonneg hb hε.le) ?_
  have hl : IsCoboundedUnder (· ≤ ·) atTop (fun n => min 1 (w n * p n)) :=
    isCoboundedUnder_le_of_le atTop (fun n => le_min zero_le_one
      (mul_nonneg (Nat.cast_nonneg _) (hp n)))
  have hf := frequently_lt_of_lt_limsup hl (hx'.trans_le hθ)
  refine (hf.and_eventually (hw.and ((hsize.eventually_lt_const hε).and
    (eventually_gt_atTop 0)))).mono ?_
  rintro n ⟨hn, hw', hs, hn'⟩
  have hfit : y ≤ w n * p n := max_le (mul_nonneg (Nat.cast_nonneg _) (hp n))
    (hn.le.trans (min_le_right _ _))
  rw [div_lt_iff₀ (by positivity)] at hs
  exact (commonBound_poisson n hw' hy hy' hfit (hp' n)).mono (by
    rw [add_mul]
    exact add_le_add_right hs.le _)

/-- **Exact unrestricted quantum capacity** for growing sublinear widths
of clipped upper density at most 1/2. In particular this includes sequences
that cross the pairing threshold infinitely often. -/
theorem quantum_capacity_density (hw : Tendsto w atTop atTop)
    (hp : ∀ n, 0 ≤ p n) (hp' : ∀ n, p n ≤ 1)
    (hsize : Tendsto (fun n : ℕ => (w n : ℝ) / n) atTop (𝓝 0))
    (h : upperDensity w p ≤ 1 / 2) :
    IsGreatest {R : ℝ | Achievable (fun n => lost (window n (w n)))
      (fun n => faultWeight fun _ => p n) R} (2 * exp (-upperDensity w p) - 1) := by
  constructor
  · rw [← continuum_paired (upperDensity_nonneg w hp) h]
    exact (capacity_density hw hp hp' hsize).1.1.achievable
  exact fun _ ha => le_of_upperDensity (hw.eventually (eventually_gt_atTop 0))
    hp hp' hsize le_rfl h ha

end HazardLoss.Line
