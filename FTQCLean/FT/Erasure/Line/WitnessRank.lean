/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.Line.SingleCheck
import FTQCLean.FT.Erasure.Line.Five

/-!
# Minimum number of independent checks to beat the bare rate

A witness can use any finite section at any Poisson resolution. The
admissible ranks increase by inclusion with the density. Across an
interval with positive bare rate the minimum is exactly two. The
claim concerns the finite witness, before the outer code is applied.
-/

open Finset PatternLoss Real

namespace HazardLoss.Line

variable {θ φ : ℝ}

/-- Ranks of stabilizers strictly improving on the bare strategy on
some finite stationary section, over all positive resolutions. -/
def witnessRanks (θ : ℝ) : Set ℕ :=
  {r | ∃ d m : ℕ, 0 < d ∧ 0 < m ∧ ∃ S : StabCode (Fin m), S.rank = r ∧
    0 < ∑ A, faultWeight (fun _ => poisson θ d) A *
      ((S.stabilizerCount (lost (clipped m d) A) : ℝ) - S.stabilizerCount (lost (clipped m d) A)ᶜ)}

/-- A finite witness continues to work at every higher intensity. -/
theorem witnessRanks_mono (hθ : 0 ≤ θ) (h : θ ≤ φ) : witnessRanks θ ⊆ witnessRanks φ := by
  rintro _ ⟨d, m, hd, hm, S, rfl, hg⟩
  refine ⟨d, m, hd, hm, S, rfl, hg.trans_le ?_⟩
  have hm' : Monotone fun E => (S.stabilizerCount E : ℝ) - S.stabilizerCount Eᶜ := by
    intro A B hab
    exact sub_le_sub (Nat.cast_le.mpr (S.stabilizerCount_mono hab))
      (Nat.cast_le.mpr (S.stabilizerCount_mono (compl_le_compl hab)))
  have hu : poisson θ d ≤ poisson φ d := by unfold poisson; gcongr
  exact sum_faultWeight_mono (hm'.comp (lost_mono _))
    (fun _ => (poisson_bounds hθ d).1) (fun _ => hu) (fun _ => (poisson_bounds (hθ.trans h) d).2.1)

/-- The ranks describe all strict continuum improvements. -/
theorem witnessRanks_nonempty (hθ : 0 ≤ θ) :
    (witnessRanks θ).Nonempty ↔ 2 * exp (-θ) - 1 < continuumRate θ := by
  constructor
  · rintro ⟨_, d, m, hd, hm, S, rfl, hg⟩
    obtain ⟨hp, hp', _⟩ := poisson_bounds hθ d
    have h := stationary_gain_le hm hd hp hp' S
    rw [poisson_survival hd] at h
    exact ((lt_add_of_pos_right _ (div_pos hg (by positivity : (0 : ℝ) < m))).trans_le h).trans_le
      (poisson_le_continuum hθ hd)
  intro h
  by_contra hn
  apply h.not_ge
  apply (stationary_variational hθ).2
  rintro _ ⟨d, m, hd, hm, rfl⟩
  let X := lost (clipped m d)
  let u := faultWeight (fun _ : Fin (m + (d - 1)) => poisson θ d)
  obtain ⟨S, hs⟩ := exists_optimum X u
  have he : (∑ A, u A * ((S.stabilizerCount (X A) : ℝ) - S.stabilizerCount (X A)ᶜ)) ≤ 0 :=
    le_of_not_gt fun hg => hn ⟨_, d, m, hd, hm, S, rfl, hg⟩
  simp only [mul_sub, sum_sub_distrib, X, u] at he
  have hmean := meanLogical_eq X S (sum_faultWeight (fun _ => poisson θ d))
  rw [Fintype.card_fin] at hmean
  unfold X meanSurviving at hmean
  rw [expected_clipped, poisson_survival hd] at hmean
  unfold stationaryScore
  rw [← hs, div_le_iff₀ (by positivity)]
  unfold netLogical X u
  linarith only [he, hmean]

/-- One check never suffices while the bare rate is nonnegative. -/
theorem witnessRanks_lower (hθ : 0 ≤ θ) (hq : 1 / 2 ≤ exp (-θ))
    {r : ℕ} (hr : r ∈ witnessRanks θ) : 2 ≤ r := by
  obtain ⟨d, m, hd, _, S, rfl, hg⟩ := hr
  obtain ⟨hp, hp', _⟩ := poisson_bounds hθ d
  have hq' : 1 / 2 ≤ (1 - poisson θ d) ^ d := (poisson_survival hd θ).symm ▸ hq
  apply (clipped_odds m hp hp' hq').rank_of_gain hq'
    (faultWeight_nonneg (fun _ => hp) (fun _ => hp'))
  simpa only [mul_sub, sum_sub_distrib, sub_pos, meanSurviving] using hg

/-- The overlapping two-check witness succeeds strictly before half loss. -/
theorem two_mem_witnessRanks : 2 ∈ witnessRanks (2 * log (109 / 78)) := by
  refine ⟨2, 5, by decide, by decide, FiveSite.code, ?_, ?_⟩
  · have h : FiveSite.code.stabilizerCount univ = FiveSite.code.rank := by
      rw [StabCode.stabilizerCount, coe_univ, Symp.supported_univ, inf_top_eq]; rfl
    rw [← h, FiveSite.code, CSSCode.stabilizerCount_zType, LinearCode.dual_dual,
      LinearCode.supported_univ, inf_top_eq,
      LinearMap.finrank_range_of_inj FiveSite.checks_injective]
    simp [Module.finrank_prod]
  rw [FiveSite.rank_gain, poisson, Nat.cast_ofNat, sub_sub_cancel,
    mul_div_cancel_left₀ _ (by norm_num), exp_neg, exp_log (by norm_num)]
  norm_num

/-- Across this density interval, exactly two independent stabilizers
are necessary and sufficient for a strict finite-section gain. -/
theorem two_checks_minimal (hθ : 2 * log (109 / 78) ≤ θ) (hq : 1 / 2 ≤ exp (-θ)) :
    IsLeast (witnessRanks θ) 2 := by
  have h : 0 ≤ 2 * log (109 / 78) := mul_nonneg zero_le_two (log_nonneg (by norm_num))
  exact ⟨witnessRanks_mono h hθ two_mem_witnessRanks,
    fun _ hr => witnessRanks_lower (h.trans hθ) hq hr⟩

end HazardLoss.Line
