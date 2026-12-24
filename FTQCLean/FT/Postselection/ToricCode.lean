/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.ToricDecoding
import FTQCLean.FT.Counting.ToricSpacetimePeierls
import FTQCLean.FT.Postselection.GapLDPC
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Postselection by the gap for the toric code

Minimum-weight matching on the `L × L` toric code, where a run is rejected if the gap is at most
`γ`. The gap is the difference of the weights of the best corrections in the best and the second
best of the four logical classes. The noise is local stochastic with rate `p`.

* Perfect syndromes, `p < 1/1065` (`Toric.acceptedFail_le`, `Toric.rejected_le`), with
  `ρ = √(1065 p)`: a run is accepted and fails with probability at most
  `√p ^ γ · (L² / 8) ρ ^ L / (1 - ρ)`, and it is rejected with probability at most
  `√p ^ (-γ) · (L² / 8) ρ ^ L / (1 - ρ)`.
* `T` rounds of noisy syndromes, `p < 1/2957` (`Toric.Spacetime.acceptedFail_le`,
  `Toric.Spacetime.rejected_le`), with `ρ = √(2957 p)`: the same with `T L² / 9` in place of
  `L² / 8`.

For `γ = g L` the powers of `p` are `(1 + g) L / 2` and `(1 - g) L / 2`. The probability of
rejection is exponentially small in `L` if `1065 p ^ (1 - g) < 1`, or `2957 p ^ (1 - g) < 1`. The
constants come from the count of connected sets of Gottesman, `1310.2984v3`, and are not the best
ones.
-/

open Finset Matrix

namespace Toric

variable {L : ℕ}

/-- The decoding problem for the `Z` errors of the toric code with perfect syndromes: the checks are
the vertex checks, and a residual error is logical if it is not a `Z` stabilizer. -/
noncomputable abbrev zProblem (hL : 2 ≤ L) :=
  (toricCode L hL).zDistProblem (hgpHX (ringRepCheck L hL) (ringRepCheck L hL))

theorem zProblem_distGE (hL : 2 ≤ L) : (zProblem hL).DistGE L :=
  ((toricCode L hL).distGE_zDistProblem_iff rfl L).2
    (CSSCode.le_zDistance_iff.mp (by rw [zDistance_toricCode]))

theorem zProblem_degree_le (hL : 2 ≤ L) (v : Edge L) :
    #((zProblem hL).adjGraph.neighborFinset v) ≤ 6 :=
  (zProblem hL).degree_adjGraph_le (r := 4) (c := 2) (rowWeightLe_hgpHX_ringRepCheck L hL)
    (colWeightLe_hgpHX_ringRepCheck L hL) v

/-- The numerical constants for perfect syndromes. -/
theorem bound_le (hL : 2 ≤ L) {p : ℝ} (hp : 0 ≤ p) (hp1 : p < 1 / 1065) :
    2 * Real.exp 1 * (6 : ℕ) * √p < 1 ∧
      Fintype.card (Edge L) / (Real.exp 1 * (6 : ℕ)) * (2 * Real.exp 1 * (6 : ℕ) * √p) ^ L /
        (1 - 2 * Real.exp 1 * (6 : ℕ) * √p) ≤
      (L : ℝ) ^ 2 / 8 * √(p * 1065) ^ L / (1 - √(p * 1065)) := by
  have _ := hL
  have h1 := Real.exp_one_lt_d9
  have h2 := Real.exp_one_gt_d9
  refine DistProblem.peierls_bound_le (Nat.cast_nonneg _) (by norm_num) hp ?_ (by linarith) ?_
  · push_cast
    nlinarith
  · have hc : Fintype.card (Edge L) = 2 * L ^ 2 := by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      ring
    rw [hc, div_le_iff₀ (by positivity)]
    push_cast
    nlinarith [sq_nonneg (L : ℝ)]

/-- **Postselected matching on the toric code: accepted failures.** For local stochastic `Z` errors
of rate `p < 1/1065` and perfect syndromes, the gap is more than `γ` and a minimum-weight decoder
fails with probability at most `√p ^ γ (L² / 8) ρ ^ L / (1 - ρ)`, `ρ = √(1065 p)`. -/
theorem acceptedFail_le (hL : 2 ≤ L) {p : ℝ} (γ : ℝ) (hp : 0 < p) (hp1 : p < 1 / 1065)
    {dec : Decoder (zProblem hL)} (hdec : dec.IsMinCost fun _ => 1) {w : Finset (Edge L) → ℝ}
    (hw : IsLocalStochastic w fun _ => p) :
    eventProb w (fun Φ => ¬ (zProblem hL).SmallGap (fun _ => 1) γ
          ((zProblem hL).H *ᵥ F2.indicator Φ) ∧
        F2.indicator Φ + dec.decode ((zProblem hL).H *ᵥ F2.indicator Φ) ∉
          (toricCode L hL).C_Z) ≤
      √p ^ γ * ((L : ℝ) ^ 2 / 8 * √(p * 1065) ^ L / (1 - √(p * 1065))) := by
  obtain ⟨hr, hb⟩ := bound_le hL hp.le hp1
  refine (eventProb_mono hw.nonneg fun Φ hΦ => ⟨hΦ.1, fun h => hΦ.2 ?_⟩).trans
    ((DistProblem.prob_accepted_fail_le hdec (zProblem_degree_le hL) (by norm_num)
      (zProblem_distGE hL) (by omega) hw hp hr).trans
      (mul_le_mul_of_nonneg_left hb (by positivity)))
  exact ((toricCode L hL).zDistProblem_L_mulVec_eq_zero_iff _ _).1 h

/-- **Postselected matching on the toric code: rejected runs.** For local stochastic `Z` errors of
rate `p < 1/1065` and perfect syndromes, the gap is at most `γ` with probability at most
`√p ^ (-γ) (L² / 8) ρ ^ L / (1 - ρ)`, `ρ = √(1065 p)`. -/
theorem rejected_le (hL : 2 ≤ L) {p γ : ℝ} (hγ : 0 ≤ γ) (hp : 0 < p) (hp1 : p < 1 / 1065)
    {w : Finset (Edge L) → ℝ} (hw : IsLocalStochastic w fun _ => p) :
    eventProb w (fun Φ => (zProblem hL).SmallGap (fun _ => 1) γ
          ((zProblem hL).H *ᵥ F2.indicator Φ)) ≤
      √p ^ (-γ) * ((L : ℝ) ^ 2 / 8 * √(p * 1065) ^ L / (1 - √(p * 1065))) := by
  obtain ⟨hr, hb⟩ := bound_le hL hp.le hp1
  exact (DistProblem.prob_rejected_le hγ (zProblem_degree_le hL) (by norm_num)
    (zProblem_distGE hL) (by omega) hw hp hr).trans (mul_le_mul_of_nonneg_left hb (by positivity))

namespace Spacetime

variable {T : ℕ}

/-- A closed set of faults with a winding has at least `L` elements. -/
theorem windingProblem_distGE (hL : 2 ≤ L) (cut : Site L) :
    (windingProblem (T := T) hL cut).DistGE L := by
  classical
  intro x hx
  obtain ⟨S, rfl⟩ : ∃ S, F2.indicator S = x := ⟨F2.support x, F2.indicator_support x⟩
  obtain ⟨h1, h2⟩ := (windingProblem_logical_iff hL cut S).1 hx
  refine (spatial_length_of_winding hL cut h1 h2).trans ?_
  rw [DistProblem.hammingNorm_indicator_eq, card_eq_sum_ones]
  exact sum_le_sum fun i _ => by cases i <;> simp [edgeCost]

theorem windingProblem_degree_le (hL : 2 ≤ L) (cut : Site L)
    [DecidableRel (windingProblem (T := T) hL cut).adjGraph.Adj] (v : Location L T) :
    #((windingProblem hL cut).adjGraph.neighborFinset v) ≤ 10 :=
  (windingProblem hL cut).degree_adjGraph_le (r := 6) (c := 2) (checkMatrix_rowWeight hL)
    (checkMatrix_colWeight hL) v

/-- The numerical constants for noisy syndromes. -/
theorem bound_le {p : ℝ} (hp : 0 ≤ p) (hp1 : p < 1 / 2957) :
    2 * Real.exp 1 * (10 : ℕ) * √p < 1 ∧
      Fintype.card (Location L T) / (Real.exp 1 * (10 : ℕ)) *
        (2 * Real.exp 1 * (10 : ℕ) * √p) ^ L / (1 - 2 * Real.exp 1 * (10 : ℕ) * √p) ≤
      T * (L : ℝ) ^ 2 / 9 * √(p * 2957) ^ L / (1 - √(p * 2957)) := by
  have h1 := Real.exp_one_lt_d9
  have h2 := Real.exp_one_gt_d9
  refine DistProblem.peierls_bound_le (Nat.cast_nonneg _) (by norm_num) hp ?_ (by linarith) ?_
  · push_cast
    nlinarith
  · have hc : Fintype.card (Location L T) = 3 * T * L ^ 2 := by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      ring
    have h3 : (0 : ℝ) ≤ T * (L : ℝ) ^ 2 := by positivity
    rw [hc, div_le_iff₀ (by positivity)]
    push_cast
    nlinarith

/-- **Postselected matching with noisy syndromes: accepted failures.** For `T` rounds of the toric
code with local stochastic data and readout errors of rate `p < 1/2957`, the gap is more than `γ`
and a minimum-weight decoder leaves an error with a winding with probability at most
`√p ^ γ (T L² / 9) ρ ^ L / (1 - ρ)`, `ρ = √(2957 p)`. -/
theorem acceptedFail_le (hL : 2 ≤ L) (cut : Site L) {p : ℝ} (γ : ℝ) (hp : 0 < p)
    (hp1 : p < 1 / 2957) {dec : Decoder (windingProblem (T := T) hL cut)}
    (hdec : dec.IsMinCost fun _ => 1) {w : Finset (Location L T) → ℝ}
    (hw : IsLocalStochastic w fun _ => p) :
    eventProb w (fun Φ => ¬ (windingProblem hL cut).SmallGap (fun _ => 1) γ
          ((windingProblem hL cut).H *ᵥ F2.indicator Φ) ∧
        (windingProblem hL cut).L *ᵥ (F2.indicator Φ +
          dec.decode ((windingProblem hL cut).H *ᵥ F2.indicator Φ)) ≠ 0) ≤
      √p ^ γ * (T * (L : ℝ) ^ 2 / 9 * √(p * 2957) ^ L / (1 - √(p * 2957))) := by
  obtain ⟨hr, hb⟩ := bound_le (L := L) (T := T) hp.le hp1
  exact (DistProblem.prob_accepted_fail_le hdec (@windingProblem_degree_le _ _ hL cut
    (DistProblem.instDecidableRelAdjGraph _)) (by norm_num)
    (windingProblem_distGE hL cut) (by omega) hw hp hr).trans
    (mul_le_mul_of_nonneg_left hb (by positivity))

/-- **Postselected matching with noisy syndromes: rejected runs.** For `T` rounds of the toric code
with local stochastic data and readout errors of rate `p < 1/2957`, the gap is at most `γ` with
probability at most `√p ^ (-γ) (T L² / 9) ρ ^ L / (1 - ρ)`, `ρ = √(2957 p)`. -/
theorem rejected_le (hL : 2 ≤ L) (cut : Site L) {p γ : ℝ} (hγ : 0 ≤ γ) (hp : 0 < p)
    (hp1 : p < 1 / 2957) {w : Finset (Location L T) → ℝ}
    (hw : IsLocalStochastic w fun _ => p) :
    eventProb w (fun Φ => (windingProblem hL cut).SmallGap (fun _ => 1) γ
          ((windingProblem hL cut).H *ᵥ F2.indicator Φ)) ≤
      √p ^ (-γ) * (T * (L : ℝ) ^ 2 / 9 * √(p * 2957) ^ L / (1 - √(p * 2957))) := by
  obtain ⟨hr, hb⟩ := bound_le (L := L) (T := T) hp.le hp1
  exact (DistProblem.prob_rejected_le hγ (@windingProblem_degree_le _ _ hL cut
    (DistProblem.instDecidableRelAdjGraph _)) (by norm_num)
    (windingProblem_distGE hL cut) (by omega) hw hp hr).trans
    (mul_le_mul_of_nonneg_left hb (by positivity))

end Spacetime

end Toric
