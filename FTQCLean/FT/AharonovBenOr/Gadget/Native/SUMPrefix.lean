/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Native.LiveDecodedWitness

/-!
# A native SUM prefix for live-cut hybrid comparisons

The second physical SUM pattern may depend on the first physical outcome.
Both sets of marked locations are matched to one external draw. The logical
comparison applies SUM twice without inserting a correction in between.
-/

open Matrix Finset
open scoped BigOperators Matrix

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary

open RepeatedExtraction AddressedFaultSupport RecoveryFaultSets

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]
variable {R : Type}
variable {A : Type} [DecidableEq A]
variable {s₀ s₁ : Bool → OwnedRecovery.NativeSchedule I p}
variable {order₀ order₁ : List I}

local notation "U" => RepeatedExtraction.Word I p
local notation "W" => WordPair I p
local notation "Q" => (ZMod p × ZMod p)

variable {K₀ : SUMClock I p order₀ → Type} [∀ i, Fintype (K₀ i)]
variable {K₁ : SUMClock I p order₁ → Type} [∀ i, Fintype (K₁ i)]

/-- Pull back the input coefficients by one intended logical SUM. -/
def sumLabels (ψ : R × Q → ℂ) : R × Q → ℂ :=
  fun y => ψ (y.1, (y.2.1, y.2.2 - y.2.1))

theorem sumLabels_twice (ψ : R × Q → ℂ) :
    sumLabels (sumLabels ψ) = fun y => ψ (y.1, (y.2.1, y.2.2 - (y.2.1 + y.2.1))) := by
  funext y
  simp only [sumLabels, sub_sub]

section FiniteReference

variable [Finite R]

theorem nativeSUM_encoded_mem (P : NativeKrausPattern (addressedSUM (p := p) order₀) K₀)
    (hn : order₀.Nodup) (ha : ∀ i, i ∈ order₀)
    (α : U) (hα : ∀ i, α i ≠ 0) (d : ℕ) (D : Finset I)
    (ψ : R × Q → ℂ) {v : R × W → ℂ}
    (hv : v ∈ pairSpan D (encodedPair α hα d ψ)) (u : P.Outcome) :
    onPair (P.operator u) v ∈
      pairSpan (D ∪ nativeSUMColumns P) (encodedPair α hα d (sumLabels ψ)) := by
  let input : (R × Unit) × W → ℂ := fun x => v (x.1.1, x.2)
  have hinput : RecordedPairSpan D (encodedPair α hα d ψ) input := fun _ => hv
  have ho := nativeSUM_recordedSpan P D (encodedPair α hα d ψ) hinput u ()
  rw [onPair_recordSlice, sum_encodedPair order₀ hn ha α hα d ψ] at ho
  exact ho

/-- The first outcome is kept, and the second pattern is evaluated on
that outcome, not on an independent draw or a reinitialized state. -/
def sequentialSUMOperator
    (P : NativeKrausPattern (addressedSUM (p := p) order₀) K₀)
    (B : P.Outcome → NativeKrausPattern (addressedSUM (p := p) order₁) K₁)
    (e : Σ a, (B a).Outcome) : Matrix W W ℂ :=
  (B e.1).operator e.2 * P.operator e.1

theorem sequentialSUMOperator_complete
    (P : NativeKrausPattern (addressedSUM (p := p) order₀) K₀)
    (B : P.Outcome → NativeKrausPattern (addressedSUM (p := p) order₁) K₁) :
    (∑ e, (sequentialSUMOperator P B e)ᴴ * sequentialSUMOperator P B e) = 1 :=
  recordedOperator_complete P.operator (fun a => (B a).operator)
    P.operator_complete (fun a => (B a).operator_complete)

theorem sequentialSUMOperator_encoded_mem
    (P : NativeKrausPattern (addressedSUM (p := p) order₀) K₀)
    (B : P.Outcome → NativeKrausPattern (addressedSUM (p := p) order₁) K₁)
    (hn₀ : order₀.Nodup) (ha₀ : ∀ i, i ∈ order₀)
    (hn₁ : order₁.Nodup) (ha₁ : ∀ i, i ∈ order₁)
    (α : U) (hα : ∀ i, α i ≠ 0) (d : ℕ) (D : Finset I)
    (ψ : R × Q → ℂ) {v : R × W → ℂ}
    (hv : v ∈ pairSpan D (encodedPair α hα d ψ))
    (e : Σ a, (B a).Outcome) :
    onPair (sequentialSUMOperator P B e) v ∈
      pairSpan ((D ∪ nativeSUMColumns P) ∪ nativeSUMColumns (B e.1))
        (encodedPair α hα d (sumLabels (sumLabels ψ))) := by
  rw [sequentialSUMOperator, onPair_mul]
  exact nativeSUM_encoded_mem (B e.1) hn₁ ha₁ α hα d _ _
    (nativeSUM_encoded_mem P hn₀ ha₀ α hα d D ψ hv e.1) e.2

/-- The native prefix supplies its own common residual from the ledger.
A shared physical mark is charged by union rather than by multiplicity. -/
theorem sequentialSUMOperator_of_draw
    (P : NativeKrausPattern (addressedSUM (p := p) order₀) K₀)
    (B : P.Outcome → NativeKrausPattern (addressedSUM (p := p) order₁) K₁)
    (c₀ : PairedClock s₀ order₀ ↪ A) (c₁ : PairedClock s₁ order₁ ↪ A)
    (f : Finset A)
    (hP : ∀ i, P.marked i = true ↔ sumEmbedding c₀ i ∈ f)
    (hB : ∀ a i, (B a).marked i = true ↔ sumEmbedding c₁ i ∈ f)
    (hn₀ : order₀.Nodup) (ha₀ : ∀ i, i ∈ order₀)
    (hn₁ : order₁.Nodup) (ha₁ : ∀ i, i ∈ order₁)
    (α : U) (hα : ∀ i, α i ≠ 0) (d : ℕ)
    (D : Finset I) (ψ : R × Q → ℂ) {v : R × W → ℂ}
    (hv : v ∈ pairSpan D (encodedPair α hα d ψ))
    (e : Σ a, (B a).Outcome) :
    onPair (sequentialSUMOperator P B e) v ∈
      pairSpan ((D ∪ sumDrawColumns c₀ f) ∪ sumDrawColumns c₁ f)
        (encodedPair α hα d (sumLabels (sumLabels ψ))) := by
  rw [← native_columns_from_pairedClock c₀ f P hP,
    ← native_columns_from_pairedClock c₁ f (B e.1) (hB e.1)]
  exact sequentialSUMOperator_encoded_mem P B hn₀ ha₀ hn₁ ha₁ α hα d D ψ hv e

/-- For a clean encoded input this is an actual incoming-span
certificate for the following live cut. It uses the native prefix
operators, not a separate probe hypothesis. -/
theorem sequentialSUMOperator_clean
    (P : NativeKrausPattern (addressedSUM (p := p) order₀) K₀)
    (B : P.Outcome → NativeKrausPattern (addressedSUM (p := p) order₁) K₁)
    (c₀ : PairedClock s₀ order₀ ↪ A) (c₁ : PairedClock s₁ order₁ ↪ A)
    (f : Finset A)
    (hP : ∀ i, P.marked i = true ↔ sumEmbedding c₀ i ∈ f)
    (hB : ∀ a i, (B a).marked i = true ↔ sumEmbedding c₁ i ∈ f)
    (hn₀ : order₀.Nodup) (ha₀ : ∀ i, i ∈ order₀)
    (hn₁ : order₁.Nodup) (ha₁ : ∀ i, i ∈ order₁)
    (α : U) (hα : ∀ i, α i ≠ 0) (d : ℕ) (ψ : R × Q → ℂ)
    (e : Σ a, (B a).Outcome) :
    onPair (sequentialSUMOperator P B e) (encodedPair α hα d ψ) ∈
      pairSpan (sumDrawColumns c₀ f ∪ sumDrawColumns c₁ f)
        (encodedPair α hα d (sumLabels (sumLabels ψ))) := by
  simpa only [empty_union] using sequentialSUMOperator_of_draw P B c₀ c₁ f hP hB
    hn₀ ha₀ hn₁ ha₁ α hα d ∅ ψ (ideal_mem ∅ (encodedPair α hα d ψ)) e

omit [Finite R] in
theorem pairSpan_mono_columns (ψ : R × W → ℂ) {D E : Finset I} (h : D ⊆ E) :
    pairSpan D ψ ≤ pairSpan E ψ := by
  apply Submodule.span_le.mpr
  rintro _ ⟨P, hP, rfl⟩
  exact generator_mem ψ P (hP.trans (region_mono h))

theorem sequentialSUMOperator_of_subdraw
    (P : NativeKrausPattern (addressedSUM (p := p) order₀) K₀)
    (B : P.Outcome → NativeKrausPattern (addressedSUM (p := p) order₁) K₁)
    (c₀ : PairedClock s₀ order₀ ↪ A) (c₁ : PairedClock s₁ order₁ ↪ A)
    {f F : Finset A} (hsub : f ⊆ F)
    (hP : ∀ i, P.marked i = true ↔ sumEmbedding c₀ i ∈ f)
    (hB : ∀ a i, (B a).marked i = true ↔ sumEmbedding c₁ i ∈ f)
    (hn₀ : order₀.Nodup) (ha₀ : ∀ i, i ∈ order₀)
    (hn₁ : order₁.Nodup) (ha₁ : ∀ i, i ∈ order₁)
    (α : U) (hα : ∀ i, α i ≠ 0) (d : ℕ) (D : Finset I) (ψ : R × Q → ℂ)
    {v : R × W → ℂ} (hv : v ∈ pairSpan D (encodedPair α hα d ψ))
    (e : Σ a, (B a).Outcome) :
    onPair (sequentialSUMOperator P B e) v ∈
      pairSpan ((D ∪ sumDrawColumns c₀ F) ∪ sumDrawColumns c₁ F)
        (encodedPair α hα d (sumLabels (sumLabels ψ))) := by
  apply pairSpan_mono_columns _ (union_subset_union
    (union_subset_union (fun _ h => h) (sumDrawColumns_mono c₀ hsub))
    (sumDrawColumns_mono c₁ hsub))
  exact sequentialSUMOperator_of_draw P B c₀ c₁ f hP hB hn₀ ha₀ hn₁ ha₁ α hα d D ψ hv e

end FiniteReference

variable [Fintype R]

open NativeCleanStack FTQCLean.Location.DecodedCutSpan

/-- Complete physical families can have unrelated history alphabets. The
trace comparison is derived from the physical instruments, not from
matching histories or from separately normalizing retained branches. -/
theorem same_decoded_of_common_span {X E H J : Type}
    [Fintype X] [Fintype E] [Fintype H] [Fintype J]
    (M : (R × W → ℂ) →ₗ[ℂ] (X × E → ℂ))
    (hM : ∀ u v, (crossGram (M u) (M v)).trace = (dyad u v).trace)
    (out : X → ℂ) (hout : (dyad out out).trace = 1)
    (D : Finset I) (ψ : R × W → ℂ)
    (hRay : ∀ v ∈ pairSpan D ψ, M v ∈ ray out)
    (L : H → Matrix W W ℂ) (N : J → Matrix W W ℂ)
    (hL : ∑ h, (L h)ᴴ * L h = 1) (hN : ∑ j, (N j)ᴴ * N j = 1)
    (u v : R × W → ℂ)
    (huL : ∀ h, onPair (L h) u ∈ pairSpan D ψ)
    (hvL : ∀ h, onPair (L h) v ∈ pairSpan D ψ)
    (huN : ∀ j, onPair (N j) u ∈ pairSpan D ψ)
    (hvN : ∀ j, onPair (N j) v ∈ pairSpan D ψ) :
    (∑ h, crossGram (M (onPair (L h) u)) (M (onPair (L h) v))) =
      ∑ j, crossGram (M (onPair (N j) u)) (M (onPair (N j) v)) := by
  apply sum_observed_eq_of_same_weight M hM out hout Finset.univ Finset.univ
  · exact fun h _ => hRay _ (huL h)
  · exact fun h _ => hRay _ (hvL h)
  · exact fun j _ => hRay _ (huN j)
  · exact fun j _ => hRay _ (hvN j)
  · rw [sum_onPair_trace_dyad L hL, sum_onPair_trace_dyad N hN]

/-- Two actual two-SUM realizations on subdraws of one outer set agree
after a fixed decoder certified on the outer span. The two instruments
may retain disjoint history types, and neither needs to dephase its
logical or external-reference outputs. -/
theorem sequentialSUM_same_decoded {X E : Type} [Fintype X] [Fintype E]
    (M : (R × W → ℂ) →ₗ[ℂ] (X × E → ℂ))
    (hM : ∀ u v, (crossGram (M u) (M v)).trace = (dyad u v).trace)
    (out : X → ℂ) (hout : (dyad out out).trace = 1)
    (P P' : NativeKrausPattern (addressedSUM (p := p) order₀) K₀)
    (B : P.Outcome → NativeKrausPattern (addressedSUM (p := p) order₁) K₁)
    (B' : P'.Outcome → NativeKrausPattern (addressedSUM (p := p) order₁) K₁)
    (c₀ : PairedClock s₀ order₀ ↪ A) (c₁ : PairedClock s₁ order₁ ↪ A)
    {f f' F : Finset A} (hf : f ⊆ F) (hf' : f' ⊆ F)
    (hP : ∀ i, P.marked i = true ↔ sumEmbedding c₀ i ∈ f)
    (hB : ∀ a i, (B a).marked i = true ↔ sumEmbedding c₁ i ∈ f)
    (hP' : ∀ i, P'.marked i = true ↔ sumEmbedding c₀ i ∈ f')
    (hB' : ∀ a i, (B' a).marked i = true ↔ sumEmbedding c₁ i ∈ f')
    (hn₀ : order₀.Nodup) (ha₀ : ∀ i, i ∈ order₀)
    (hn₁ : order₁.Nodup) (ha₁ : ∀ i, i ∈ order₁)
    (α : U) (hα : ∀ i, α i ≠ 0) (d : ℕ) (D : Finset I) (ψ : R × Q → ℂ)
    (hRay : ∀ w ∈ pairSpan ((D ∪ sumDrawColumns c₀ F) ∪ sumDrawColumns c₁ F)
      (encodedPair α hα d (sumLabels (sumLabels ψ))), M w ∈ ray out)
    (u v : R × W → ℂ) (hu : u ∈ pairSpan D (encodedPair α hα d ψ))
    (hv : v ∈ pairSpan D (encodedPair α hα d ψ)) :
    (∑ e, crossGram (M (onPair (sequentialSUMOperator P B e) u))
      (M (onPair (sequentialSUMOperator P B e) v))) =
      ∑ e, crossGram (M (onPair (sequentialSUMOperator P' B' e) u))
        (M (onPair (sequentialSUMOperator P' B' e) v)) := by
  apply same_decoded_of_common_span M hM out hout _ _ hRay
    (sequentialSUMOperator P B) (sequentialSUMOperator P' B')
    (sequentialSUMOperator_complete P B) (sequentialSUMOperator_complete P' B') u v
  · exact sequentialSUMOperator_of_subdraw P B c₀ c₁ hf hP hB hn₀ ha₀ hn₁ ha₁ α hα d D ψ hu
  · exact sequentialSUMOperator_of_subdraw P B c₀ c₁ hf hP hB hn₀ ha₀ hn₁ ha₁ α hα d D ψ hv
  · exact sequentialSUMOperator_of_subdraw P' B' c₀ c₁ hf' hP' hB' hn₀ ha₀ hn₁ ha₁ α hα d D ψ hu
  · exact sequentialSUMOperator_of_subdraw P' B' c₀ c₁ hf' hP' hB' hn₀ ha₀ hn₁ ha₁ α hα d D ψ hv

open NativeEncodedCut CleanPhaseRange CleanRawSyndromeInstrument

local instance prefixWordHist : Fintype (WordHist I p) :=
  instFintypeProd (α := ((HalfHist I p × Unit) × HalfHist I p)) (β := Unit)

set_option maxHeartbeats 550000 in
-- The native stack and both coherent trace legs elaborate together.

/-- Discharge the fixed-decoder hypotheses with the native two-word
stack. The witness or other support proof is still responsible for the
four radius inequalities on the common outer span. -/
theorem nativePairStack_on_common_span {S T : Type} [AddCommGroup S] [AddCommGroup T]
    (α : U) (hα : Function.Injective α) (hα₀ : ∀ i, α i ≠ 0)
    (d : ℕ) (hm : Fintype.card I = 3 * d + 1)
    (checkDit : U →+ S) (checkPhase : U →+ T)
    (hd : ∀ w, checkDit w = 0 ↔ w ∈ reedSolomon α (d + 1))
    (hz : ∀ w, checkPhase w = 0 ↔ w ∈ reedSolomon α (2 * d + 1))
    (qx qz : ℕ) (order : List I) (hn : order.Nodup) (hall : ∀ k, k ∈ order)
    (cx cz : ℂ) (j : I) (reserveDit reservePhase : U → ℂ)
    (hvD : ∑ w : U, reserveDit w * star (reserveDit w) = 1)
    (hvZ : ∑ w : U, reservePhase w * star (reservePhase w) = 1)
    (hcD : ∑ w : U, target checkDit cx w * star (target checkDit cx w) = 1)
    (hcZ : ∑ w : U, target checkPhase cz w * star (target checkPhase cz w) = 1)
    {DX DZ : ℕ}
    (hDX : (DX : ℕ∞) ≤ ClassicalCode.minDist (reedSolomon α (d + 1) : Set U))
    (hDZ : (DZ : ℕ∞) ≤ ClassicalCode.minDist (reedSolomon α (2 * d + 1) : Set U))
    (D : Finset I) (hbudget : CutHeadroom D.card qx qz DX DZ)
    (ψ : R × Q → ℂ)
    (hψ : (dyad (encodedPair α hα₀ d ψ) (encodedPair α hα₀ d ψ)).trace = 1) :
    let out := pairCutKet true α hα₀ d ψ
    let M := (pairStack (R := R) α hα hα₀ d checkDit checkPhase qx qz
      cx cz j reserveDit reservePhase).comp firstCut
    (dyad out out).trace = 1 ∧
      (∀ u v, (crossGram (M u) (M v)).trace = (dyad u v).trace) ∧
      ∀ u ∈ pairSpan D (encodedPair α hα₀ d ψ), M u ∈ ray out := by
  intro out M
  have hout : (dyad out out).trace = 1 := (pairCutKet_true_trace α hα₀ d ψ).trans hψ
  obtain ⟨k, hk⟩ := exists_nonzero_of_trace_dyad out hout
  refine ⟨hout, ?_, ?_⟩
  · intro u v
    dsimp only [M, LinearMap.comp_apply]
    rw [pairStack_trace α hα hα₀ d checkDit checkPhase hd hz qx qz order hn hall
      cx cz j reserveDit reservePhase hvD hvZ hcD hcZ, firstCut_trace]
  · intro u hu
    dsimp only [M, out, LinearMap.comp_apply]
    exact pairStack_coherent_ray α hα hα₀ hm checkDit checkPhase hd hz qx qz order hn hall
      cx cz j reserveDit reservePhase hvD hvZ hcD hcZ hDX hDZ D
      hbudget.dit hbudget.phase hbudget.ditStrict hbudget.phaseStrict ψ k hk u hu

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary
