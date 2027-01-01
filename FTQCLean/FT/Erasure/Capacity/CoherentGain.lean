/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.Pattern.LocalOptimality
import FTQCLean.FT.Erasure.Capacity.RestrictionFidelity
import FTQCLean.Quantum.Channel.Erasure.Coupled
import FTQCLean.Quantum.Channel.Capacity.PureCoherentInfo
import FTQCLean.Stabilizer.ErrorStructure.Erasure.MixedState

/-!
# Flagged erasure gains are channel coherent information

For any pure reference extension, orthogonal flags split the output
conditional entropy into a mean of differences of marginal entropies.
For a maximally mixed stabilizer input this identifies the operational
finite code objective with coherent information in bits.
-/

open Finset Matrix Capacity
open ConditionalMovement.QuantumSSA (ptrR traceEntropy)
open IndependentNoise (blockExt)
open scoped ComplexOrder

namespace Capacity

variable {ι R : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [Fintype R] [DecidableEq R]

theorem outCohInfo_traceOut (E : Finset ι) (ψ : (∀ i, X i) × R → ℂ) :
    let τ := vecMulVec ψ (star ψ)
    outCohInfo (KrausFamily.traceOut (X := X) E) τ =
      traceEntropy (reducedOn (X := X) Eᶜ (ptrR τ)) -
        traceEntropy (reducedOn (X := X) E (ptrR τ)) := by
  classical
  obtain ⟨e, he⟩ := KrausFamily.traceOut_reducedOn_compl (X := X) E
  have h (ρ : Matrix (∀ i, X i) (∀ i, X i) ℂ) :
      (KrausFamily.traceOut (X := X) E).map ρ =
        reindex e.symm e.symm (reducedOn (X := X) Eᶜ ρ) := by
    ext x y
    exact he ρ x y
  have hp := ConditionalMovement.QuantumSSA.ptrR_posSemidef
    (posSemidef_vecMulVec_self_star ψ)
  dsimp only
  rw [outCohInfo_pure, KrausFamily.complementary_traceOut, h,
    traceEntropy_reindex _ (hp.reducedOn (X := X) Eᶜ).isHermitian]
  congr 2

end Capacity

namespace PatternLoss

variable {ι Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω]
  (X : Ω → Finset ι) (u : Ω → ℝ)

/-- Coherent information in nats for a given input density matrix. -/
noncomputable def inputInfo (ρ : Matrix (ι → F2) (ι → F2) ℂ) : ℝ :=
  ∑ t, u t * (traceEntropy (reducedOn (X := fun _ => F2) (X t)ᶜ ρ) -
    traceEntropy (reducedOn (X := fun _ => F2) (X t) ρ))

theorem coherentGain_uniform :
    coherentGain X u (((2 : ℂ) ^ Fintype.card ι)⁻¹ • 1) = 0 := by
  have h (E : Finset ι) :
      entropyDeficit (reducedOn (X := fun _ => F2) E
        (((2 : ℂ) ^ Fintype.card ι)⁻¹ • 1)) = 0 := by
    have he := reducedOn_scaled_identity (X := fun _ : ι => F2) E 1
    simp only [one_div] at he
    rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Nat.cast_ofNat, ← Complex.coe_smul,
      Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_ofNat] at he
    rw [entropyDeficit, he, traceEntropy_maxMixed, sub_self]
  simp only [coherentGain, h, sub_self, mul_zero, sum_const_zero]

theorem coherentGain_mixedState (S : StabCode ι) :
    coherentGain X u S.mixedState =
      (∑ t, u t * ((S.stabilizerCount (X t) : ℝ) - S.stabilizerCount (X t)ᶜ)) * Real.log 2 := by
  simp only [coherentGain, S.entropyDeficit_reducedOn, sum_mul, sub_mul, mul_assoc]

variable {u}

theorem inputInfo_eq (hu : ∑ t, u t = 1) (ρ : Matrix (ι → F2) (ι → F2) ℂ) :
    inputInfo X u ρ = coherentGain X u ρ +
      (Fintype.card ι - 2 * ∑ t, u t * ((X t).card : ℝ)) * Real.log 2 := by
  have hd : (Fintype.card ι : ℝ) = ∑ t, u t * Fintype.card ι := by rw [← sum_mul, hu, one_mul]
  unfold inputInfo coherentGain
  rw [hd, mul_sum, ← sum_sub_distrib, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  simp only [entropyDeficit, Fintype.card_fun, ZMod.card, Fintype.card_coe,
    Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, card_compl, Nat.cast_sub (card_le_univ _)]
  ring

/-- Difference from maximal mixing, in the same units as the channel entropy. -/
theorem inputInfo_sub_uniform (hu : ∑ t, u t = 1) (ρ : Matrix (ι → F2) (ι → F2) ℂ) :
    inputInfo X u ρ - inputInfo X u (((2 : ℂ) ^ Fintype.card ι)⁻¹ • 1) =
      coherentGain X u ρ := by
  rw [inputInfo_eq X hu, inputInfo_eq X hu, coherentGain_uniform, zero_add, add_sub_cancel_right]

/-- Strict maximum over density matrices in a relative spectral band of radius δ. -/
def StrictLocal (X : Ω → Finset ι) (u : Ω → ℝ) (δ : ℝ) : Prop :=
  ∀ ρ : Matrix (ι → F2) (ι → F2) ℂ, ρ.PosSemidef → ρ.trace = 1 →
    ρ ≠ ((2 : ℂ) ^ Fintype.card ι)⁻¹ • 1 → ρ.RelativeBounds (1 - δ) (1 + δ) →
      inputInfo X u ρ < inputInfo X u (((2 : ℂ) ^ Fintype.card ι)⁻¹ • 1)

theorem SupportOdds.strictLocal {X : Ω → Finset ι} {q δ : ℝ} (h : SupportOdds X u q)
    (hp : ∀ t, 0 ≤ u t) (hu : ∑ t, u t = 1) (h₀ : ∃ t, 0 < u t ∧ X t = ∅)
    (hq : q ≤ 1) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hgap : δ < 4 * q - 2) :
    StrictLocal X u δ := by
  intro ρ hρ ht hne hs
  rw [← sub_neg, inputInfo_sub_uniform X hu]
  exact h.local_maximum hp h₀ hq hρ ht hne hδ hδ' hgap hs

theorem inputInfo_mixedState (hu : ∑ t, u t = 1) (S : StabCode ι) :
    inputInfo X u S.mixedState = netLogical X S u * Real.log 2 := by
  rw [inputInfo_eq X hu, coherentGain_mixedState, netLogical, meanLogical_eq X S hu]
  simp only [mul_sub, sum_sub_distrib, meanSurviving]
  ring

section Channel

variable (Y : Ω → Finset ι) (hp : ∀ t, 0 ≤ u t)
  {R : Type} [Fintype R] [DecidableEq R]

include hp in
/-- This identity holds for *every* purification, regardless of reference dimension. -/
theorem outCohInfo_eq (ψ : (ι → F2) × R → ℂ)
    (ht : (vecMulVec ψ (star ψ)).trace = 1) :
    outCohInfo (channel Y u) (vecMulVec ψ (star ψ)) =
      inputInfo Y u (ptrR (vecMulVec ψ (star ψ))) := by
  have hpos (E) : 0 ≤ fiberWeight Y u E := sum_nonneg fun t _ => hp t
  rw [outCohInfo, refCondEntropy_blockExt_flagged hpos (channel_map_weight Y hp)
    (posSemidef_vecMulVec_self_star ψ) ht, sum_fiberWeight_mul, inputInfo, ← sum_neg_distrib]
  refine sum_congr rfl fun t _ => ?_
  rw [← mul_neg]
  exact congrArg (u t * ·) (outCohInfo_traceOut (X := fun _ => F2) (Y t) ψ)

include hp in
theorem inputInfo_mem {ρ : Matrix (ι → F2) (ι → F2) ℂ}
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) :
    inputInfo Y u ρ ∈ cohInfoValues (channel (α := F2) Y u) := by
  obtain ⟨M, ψ, he⟩ := exists_pure_ptrR hρ
  have ht' : (vecMulVec ψ (star ψ)).trace = 1 := by rw [← trace_ptrR, he, ht]
  exact ⟨M, _, posSemidef_vecMulVec_self_star ψ, ht', by rw [outCohInfo_eq Y hp ψ ht', he]⟩

include hp in
/-- The finite stabilizer optimization gives a lower bound for a channel
with arbitrary correlations among erasure flags. -/
theorem stabilizerOptimum_le_chanCohInfo (hu : ∑ t, u t = 1) :
    stabilizerOptimum Y u * Real.log 2 ≤ chanCohInfo (channel (α := F2) Y u) := by
  obtain ⟨S, hs⟩ := exists_optimum Y u
  rw [← hs, ← inputInfo_mixedState Y hu]
  exact le_csSup (bddAbove_cohInfoValues (channel_isTP Y hp hu))
    (inputInfo_mem Y hp S.mixedState_posSemidef S.trace_mixedState)

end Channel

end PatternLoss
