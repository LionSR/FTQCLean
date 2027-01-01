/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Cubic.CenterCode
import FTQCLean.Machine.Transport.Spatial.SpatialMoment

/-!
# Paying for output placement with sparse descriptions

Only the visits that launch nontrivial links can affect the exponential
moment. Reproduce a covering profile on those positions, without
predicting where the data carriers end up. This avoids counting either
the output layouts or the unused atoms.
-/

open Finset Real

namespace AtomArray.Transport.PhaseNoise.Feedback

variable {A ι : Type} [Fintype A] [DecidableEq A] [Fintype ι] [DecidableEq ι]
  {params : Params} {c : Conf A} {σ : List (Op A)} {tr : Trace (Machine params A)}
  {D : ℝ} {t M L s d k : ℕ} {a b : Point → ℝ} {pos : ι → Point}

private theorem launches_congr (he : ∀ p ∈ launchLog params c σ, a p = b p) :
    launches params a c σ = launches params b c σ := by
  induction σ generalizing c with
  | nil => rfl
  | cons o σ ih =>
    rw [launchLog] at he
    rw [launches, launches]
    exact congrArg₂ (· + ·)
      (sum_congr rfl fun i hi => he _ (List.mem_append_left _ (mem_launchSites hi)))
      (ih fun p hp => he p (List.mem_append_right _ hp))

/-- Two profiles that agree at all the visited points give the same
surplus, including when a mask destroys an outgoing wire. -/
theorem surplus_congr (hr : Schedule.run (Machine params A) c σ = some tr)
    (he : ∀ p ∈ launchLog params c σ, a p = b p) (D : ℝ) (R : List (MaskedLayer A)) :
    surplus params D a c σ R = surplus params D b c σ R := by
  have hm : (wireNetwork params c σ R).map (clipped a) =
      (wireNetwork params c σ R).map (clipped b) := by
    refine List.map_congr_left fun e he' => ?_
    by_cases h : e.1 = e.2
    · simp [clipped, length, h]
    rw [clipped, clipped, he _ (source_mem_launchLog hr he' h)]
  rw [surplus, surplus, hm, launches_congr he]

/-- `M` counts paired endpoints, `L` counts matching pulses, and `s`
is the maximum number of disjoint dense squares. -/
noncomputable def centerWork (t M L s : ℕ) : ℝ :=
  M / (2 : ℝ) ^ t + L * (32 * s * (2 : ℝ) ^ t)

theorem launches_sparse (hr : Schedule.run (Machine params A) c σ = some tr)
    (hp : Function.Injective c.pos) (hsep : 0 < params.minSep)
    (hM : 2 * (σ.map czCount).sum ≤ M) (hL : (σ.map pulsing).sum ≤ L)
    {W : Finset Point} (hw : W.card ≤ s) (t : ℕ) :
    launches params (centerDensity t W) c σ ≤ centerWork t M L s := by
  have hx := launches_local hr hp hsep (by positivity : 0 ≤ 32 * W.card * (2 : ℝ) ^ t)
    (sum_centerDensity t W)
  unfold centerDensity centerWork
  rw [launches_add, launches_const hr, div_eq_mul_inv]
  refine add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hM) (by positivity))
    (hx.trans ?_)
  exact mul_le_mul (Nat.cast_le.mpr hL) (by gcongr) (by positivity) (by positivity)

/-- **One predictable description per successful history.** Its
length is bounded in terms of the data only. The number of available
letters depends on the launch budget and grid scale only. -/
theorem sparse_surplus {p : ℕ} (hr : Schedule.run (Machine params A) c σ = some tr)
    (hp : Function.Injective c.pos) (hsep : 0 < params.minSep)
    (hM : 2 * (σ.map czCount).sum ≤ M) (hL : (σ.map pulsing).sum ≤ L)
    (hpkt : 2 * (σ.map czCount).sum ≤ p) (hd : 2 ≤ d)
    (hj : Function.Injective pos) (hD : 0 ≤ D)
    {R : List (MaskedLayer A)} (hc : CutDemand pos (wireNetwork params c σ R) d k) (t : ℕ) :
    let n := Fintype.card ι
    ∃ V ∈ CenterLetter.catalog t p (n / d),
      (k : ℝ) - 4 * transportRange params D * centerWork t M L (n / d) ≤
        4 * surplus params D
          (centerDensity t (CenterLetter.decode V (launchLog params c σ))) c σ R := by
  intro n
  obtain ⟨W, _, hw, hs⟩ := sparse_scales pos (show 0 < d by omega)
  obtain ⟨V, hv, he⟩ := CenterLetter.encode t ((length_launchLog hr).trans_le hpkt) W
  refine ⟨V, CenterLetter.mem_catalog.mpr (hv.trans hw), ?_⟩
  rw [surplus_congr hr he, surplus]
  have hl := mul_le_mul_of_nonneg_left (launches_sparse hr hp hsep hM hL hw t)
    (range_nonneg params hD)
  unfold n
  linarith only [hc.local_scale hj hd (hs t), hl]

end AtomArray.Transport.PhaseNoise.Feedback
