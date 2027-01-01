/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.ExtractionLimits.SyndromeLaw
import FTQCLean.Stabilizer.Hilbert.ProtectedDimension.ErrorDimension

/-!
# Coherent acceptance of errors on a channel output

This tests the whole span of Pauli translates of the code of weight at
most `r`. It neither measures the syndrome nor specifies a decoder.
A measurement on just a subset of the checks upper bounds acceptance.
-/

open Matrix Finset Pauli

namespace KrausFamily

variable {ι κ I : Type} [Fintype ι] [DecidableEq ι]
  {G : κ → Pauli ι} {C : StabCode ι} (K : KrausFamily I (ι → F2))

/-- Probability of passing Gottesman's `r`-filter on basis input `x`. -/
noncomputable def errorProbability (C : StabCode ι) (r : ℕ) (x : I) : ℝ :=
  (K.adjoint.map (C.errorSpace r).projMatrix x x).re

theorem errorProbability_eq [Fintype κ] (hG : C.IsGeneratedBy G) (r : ℕ) (x : I) :
    K.errorProbability C r x = ∑ s ∈ errorSyndromes G r, K.syndromeLaw G x s := by
  rw [errorProbability, hG.errorSpace_eq_band, projMatrix_syndromeBand hG.isHermitian,
    map_sum, Matrix.sum_apply, Complex.re_sum]
  exact sum_congr rfl fun s _ => (K.syndromeLaw_eq G x s).symm

theorem errorProbability_le [Finite κ] (hG : C.IsGeneratedBy G) (r : ℕ) (x : I) (J : Finset κ) :
    K.errorProbability C r x ≤
      ∑ t ∈ errorSyndromes (fun j : J => G j) r, K.syndromeLaw (fun j : J => G j) x t := by
  classical
  let := Fintype.ofFinite κ
  let π (s : κ → F2) (j : J) := s j
  have hm : ∀ s ∈ errorSyndromes G r, π s ∈ errorSyndromes (fun j : J => G j) r := by
    intro s hs
    obtain ⟨P, hp, rfl⟩ := mem_errorSyndromes.mp hs
    exact mem_errorSyndromes.mpr ⟨P, hp, rfl⟩
  rw [K.errorProbability_eq hG, ← sum_fiberwise_of_maps_to hm]
  refine sum_le_sum fun t _ => ?_
  rw [← K.syndromeLaw_marginal hG x J]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (subset_univ _))
    fun _ _ _ => K.syndromeLaw_nonneg ..

end KrausFamily
