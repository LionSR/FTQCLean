/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.Percolation.CutPacking
import FTQCLean.Quantum.Code.Locality.LogicalRegions
import FTQCLean.Quantum.Channel.Recovery.DecoderAverage
import FTQCLean.Quantum.Channel.Recovery.CodeRecovery

/-!
# One recovery from a fractional cover of logical cuts

Regions priced strictly below one half are simultaneously correctable.
Every local stochastic law therefore pays at most twice the cover cost,
even with completely arbitrary quantum faults on each realized mask.
This direction applies to all subspace codes and all site dimensions.
-/

open Finset Matrix KrausFamily IndependentNoise FinitePacking

namespace QCode

variable {ι B : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {Q : QCode (∀ i, X i)} {z : Finset ι → ℝ}

theorem corrects_price (hz : Covers Q.logicalRegions.cutLoad z) :
    Q.Corrects (regionErrors X {T | price z T < 1 / 2}) := by
  apply (corrects_regions_iff _).mpr
  intro S hs T ht
  by_contra h
  have hb := BadFamily.price_add_of_union hz h
  change price z S < 1 / 2 at hs
  change price z T < 1 / 2 at ht
  linarith

theorem recover_price [Fintype B] [DecidableEq B] [Nonempty B] (V : Encoder Q B)
    (hz : Covers Q.logicalRegions.cutLoad z) :
    ∃ D : KrausFamily (∀ i, X i) B,
      IsQECCWith V.toMatrix D (regionErrors X {T | price z T < 1 / 2}) ∧
      ∀ {Ω : Type} [Fintype Ω] (T : Ω → Finset ι) (v : Ω → ℝ) (b : Finset ι → ℝ),
        (∀ a, 0 ≤ v a) → ∑ a, v a = 1 → (∀ A, ∑ a with A ⊆ T a, v a ≤ b A) →
        ∀ K : Ω → KrausFamily (∀ i, X i) (∀ i, X i), (∀ a, (K a).IsTP) →
          (∀ a k, ((K a).op k).IsSupportedOn (T a)) →
          diamondNorm (LinearMap.id -
            (D.comp (weightedSum v fun a =>
              (K a).comp (KrausFamily.single V.toMatrix))).map) / 2 ≤
            2 * ∑ A, z A * b A := by
  obtain ⟨D, hd⟩ := V.isQECC_iff.mpr (corrects_price hz)
  refine ⟨D, hd, fun {Ω} _ T v b hv ht hm K hk hs => ?_⟩
  refine (hd.half_diamondNorm_le V.isometry (fun a => price z (T a) < 1 / 2) hv ht hk
    fun a ha k => Submodule.subset_span ⟨T a, ha, hs a k⟩).trans ?_
  have h := sum_expensive_le (C := T) (packs_maskCharge_iff.mpr ⟨hv, hm⟩) hz.1 (1 / 2)
  simp only [not_lt]
  linarith

end QCode
