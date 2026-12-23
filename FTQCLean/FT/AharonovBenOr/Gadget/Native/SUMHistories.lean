/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Native.LiveWitness
import FTQCLean.FT.Location.PhysicalRecordWitness

/-!
# Raw histories of a marked SUM

A common alphabet of raw records for marked native SUM patterns, and signed blocks of these records.
-/

open Matrix Finset

section

open scoped BigOperators Matrix

/-!
## A native SUM prefix for live-cut hybrid comparisons

The second physical SUM pattern may depend on the first physical outcome.
Both sets of marked locations are matched to one external draw. The logical
comparison applies SUM twice without inserting a correction in between.
-/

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

/-!
## From retained native amplitudes to signed record blocks

The decoder is a fixed linear map on Hermitian matrices. Its environment
is summed, as are the prefixes' classical histories. The contractivity
proof applies to arbitrary signed input blocks, not just clean kets.
-/

namespace FTQCLean.AharonovBenOr.NativeSUMSignedCut

open NativeCleanStack HermitianRecordChronology RecordChronology

noncomputable section

variable {m n : ℕ} {E H : Type}

/-- Extract the physical Kraus matrix for one environment label from
the retained-amplitude decoder. -/
def decoderColumn (M : (Fin m → ℂ) →ₗ[ℂ] (Fin n × E → ℂ)) (e : E) :
    Matrix (Fin n) (Fin m) ℂ :=
  fun i j => M (Pi.single j 1) (i, e)

theorem decoderColumn_action (M : (Fin m → ℂ) →ₗ[ℂ] (Fin n × E → ℂ))
    (e : E) (u : Fin m → ℂ) (i : Fin n) :
    (decoderColumn M e *ᵥ u) i = M u (i, e) := by
  have hu : (∑ j : Fin m, u j • Pi.single j (1 : ℂ)) = u := by
    ext j
    simp [Pi.single_apply, mul_ite]
  conv_rhs => rw [← hu]
  simp [Matrix.mulVec, dotProduct, decoderColumn, map_sum, map_smul, mul_comm]

variable [Fintype E]

/-- Trace preservation of cross dyads implies completeness on the whole
physical register. The two basis vectors test each entry of the Gram. -/
theorem decoderColumn_complete (M : (Fin m → ℂ) →ₗ[ℂ] (Fin n × E → ℂ))
    (hM : ∀ u v, (crossGram (M u) (M v)).trace = (dyad u v).trace) :
    ∑ e, (decoderColumn M e)ᴴ * decoderColumn M e = 1 := by
  ext i j
  have h := hM (Pi.single j 1) (Pi.single i 1)
  simp only [Matrix.trace, Matrix.diag, crossGram, dyad] at h
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, decoderColumn]
  rw [Finset.sum_comm]
  simp_rw [mul_comm (star _)]
  rw [h]
  by_cases hij : i = j
  · subst j
    simp [Pi.single_apply]
  · simp [Pi.single_apply, hij, mul_ite]

theorem sandwich_dyad (K : Matrix (Fin n) (Fin m) ℂ) (u v : Fin m → ℂ) :
    K * dyad u v * Kᴴ = dyad (K *ᵥ u) (K *ᵥ v) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dyad, Matrix.mulVec, dotProduct,
    star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- A physical pure input block is Hermitian without normalizing its ket. -/
def pureBlock (u : Fin m → ℂ) : Hermitian m :=
  ⟨dyad u u, by ext i j; simp [dyad, star_mul]⟩

/-- The chronological matrix operation and retained-amplitude transition
agree on a pure history block, even when that block has zero weight. -/
theorem sandwich_pureBlock (K : Matrix (Fin n) (Fin m) ℂ) (u : Fin m → ℂ) :
    sandwich K (pureBlock u) = pureBlock (K *ᵥ u) :=
  Subtype.ext (sandwich_dyad K u u)

section Routing

variable {J O : Type} [Fintype H] [Fintype O] [DecidableEq H] [DecidableEq O]

/-- With an injective routing of history/outcome pairs, there is no
mixture within a record. In particular this applies to the full raw
history of a feed-forward step before any later label coarsening. -/
theorem routedStep_full_history
    (K : H → O → Matrix (Fin n) (Fin m) ℂ) (u : H → Fin m → ℂ)
    (h : H) (o : O) :
    routedStep K Prod.mk (fun i => pureBlock (u i)) (h, o) =
      pureBlock (K h o *ᵥ u h) := by
  classical
  rw [routedStep, stream_apply]
  simp only [routedColumn_apply, Prod.mk.injEq, Finset.sum_filter]
  simp [ite_and, sandwich_pureBlock, eq_comm]

/-- Choose the second operation on the actual first record. Keeping both
outcomes gives the pure history leaf of the composed instrument. -/
theorem routedStep_two_full_histories [Fintype J] [DecidableEq J]
    {q : ℕ} (K : H → O → Matrix (Fin n) (Fin m) ℂ)
    (L : H × O → J → Matrix (Fin q) (Fin n) ℂ) (u : H → Fin m → ℂ)
    (h : H) (o : O) (j : J) :
    routedStep L Prod.mk (routedStep K Prod.mk (fun i => pureBlock (u i))) ((h, o), j) =
      pureBlock ((L (h, o) j * K h o) *ᵥ u h) := by
  rw [show routedStep K Prod.mk (fun i => pureBlock (u i)) =
      fun v => pureBlock (K v.1 v.2 *ᵥ u v.1) from
    funext fun ⟨a, b⟩ => routedStep_full_history K u a b]
  rw [routedStep_full_history, Matrix.mulVec_mulVec]

end Routing

/-- One fixed observation discards both the physical history and the
decoder environment, keeping the full requested output matrix. -/
def decodeRecord [Fintype H] (M : (Fin m → ℂ) →ₗ[ℂ] (Fin n × E → ℂ)) :
    (H → Hermitian m) →ₗ[ℝ] Hermitian n :=
  ∑ h : H, (∑ e, sandwich (decoderColumn M e)).comp (LinearMap.proj h)

theorem decodeRecord_apply [Fintype H] (M : (Fin m → ℂ) →ₗ[ℂ] (Fin n × E → ℂ))
    (y : H → Hermitian m) :
    decodeRecord M y = ∑ h, ∑ e, sandwich (decoderColumn M e) (y h) := by
  simp [decodeRecord, LinearMap.sum_apply]

theorem decodeRecord_contracts [Fintype H] (M : (Fin m → ℂ) →ₗ[ℂ] (Fin n × E → ℂ))
    (hM : ∀ u v, (crossGram (M u) (M v)).trace = (dyad u v).trace)
    (y : H → Hermitian m) :
    (traceGauge n).size (decodeRecord M y) ≤
      (Gauge.record fun _ : H => traceGauge m).size y := by
  rw [decodeRecord_apply]
  exact ((traceGauge n).sum_le _ _).trans (Finset.sum_le_sum fun h _ =>
    ((traceGauge n).sum_le _ _).trans
      (complete_column_le _ (decoderColumn_complete M hM) (y h)))

theorem decodeRecord_pure [Fintype H] (M : (Fin m → ℂ) →ₗ[ℂ] (Fin n × E → ℂ))
    (u : H → Fin m → ℂ) :
    (decodeRecord M (fun h => pureBlock (u h))).val =
      ∑ h, crossGram (M (u h)) (M (u h)) := by
  rw [decodeRecord_apply]
  change (selfAdjoint (Matrix (Fin n) (Fin n) ℂ)).subtype (∑ h, ∑ e,
    sandwich (decoderColumn M e) (pureBlock (u h))) = _
  simp only [map_sum]
  ext i j
  simp only [AddSubgroup.subtype_apply, Matrix.sum_apply, sandwich_val, pureBlock,
    sandwich_dyad, dyad, crossGram, decoderColumn_action]

section Reindex

variable {A B : Type}

/-- Use arbitrary native coordinate types without changing the physical
cut, nor introducing a permutation of the environment labels. -/
def reindexDecoder (a : Fin m ≃ A) (b : Fin n ≃ B)
    (M : (A → ℂ) →ₗ[ℂ] (B × E → ℂ)) :
    (Fin m → ℂ) →ₗ[ℂ] (Fin n × E → ℂ) where
  toFun u x := M (u ∘ a.symm) (b x.1, x.2)
  map_add' u v := by
    ext x
    change M ((u ∘ a.symm) + (v ∘ a.symm)) (b x.1, x.2) = _
    rw [map_add]
    rfl
  map_smul' c u := by
    ext x
    change M (c • (u ∘ a.symm)) (b x.1, x.2) = _
    rw [map_smul]
    rfl

theorem reindexDecoder_trace [Fintype A] [Fintype B] (a : Fin m ≃ A) (b : Fin n ≃ B)
    (M : (A → ℂ) →ₗ[ℂ] (B × E → ℂ))
    (hM : ∀ u v, (crossGram (M u) (M v)).trace = (dyad u v).trace)
    (u v : Fin m → ℂ) :
    (crossGram (reindexDecoder a b M u) (reindexDecoder a b M v)).trace =
      (dyad u v).trace := by
  change (∑ i, crossGram (M (u ∘ a.symm)) (M (v ∘ a.symm)) (b i) (b i)) = _
  rw [b.sum_comp (fun i => crossGram (M (u ∘ a.symm)) (M (v ∘ a.symm)) i i)]
  change (crossGram (M (u ∘ a.symm)) (M (v ∘ a.symm))).trace = _
  rw [hM]
  exact a.symm.sum_comp (fun i => dyad u v i i)

theorem reindexDecoder_crossGram (a : Fin m ≃ A) (b : Fin n ≃ B)
    (M : (A → ℂ) →ₗ[ℂ] (B × E → ℂ)) (u v : A → ℂ) :
    crossGram (reindexDecoder a b M (u ∘ a)) (reindexDecoder a b M (v ∘ a)) =
      (crossGram (M u) (M v)).submatrix b b := by
  have hu : (u ∘ a) ∘ a.symm = u := by ext i; simp
  have hv : (v ∘ a) ∘ a.symm = v := by ext i; simp
  ext i j
  simp only [crossGram, Matrix.submatrix_apply,
    reindexDecoder, LinearMap.coe_mk, AddHom.coe_mk, hu, hv]

/-- Native pure-history equalities have exactly the observable type
needed for signed hybrid cancellation. No history bijection is required. -/
theorem decodeRecord_eq_of_native {J : Type} [Fintype H] [Fintype J]
    (a : Fin m ≃ A) (b : Fin n ≃ B)
    (M : (A → ℂ) →ₗ[ℂ] (B × E → ℂ))
    (u : H → A → ℂ) (v : J → A → ℂ)
    (h : (∑ i, crossGram (M (u i)) (M (u i))) =
      ∑ j, crossGram (M (v j)) (M (v j))) :
    decodeRecord (reindexDecoder a b M) (fun i => pureBlock (u i ∘ a)) =
      decodeRecord (reindexDecoder a b M) (fun j => pureBlock (v j ∘ a)) := by
  apply Subtype.ext
  rw [decodeRecord_pure, decodeRecord_pure]
  ext i j
  simpa only [reindexDecoder_crossGram, Matrix.sum_apply, Matrix.submatrix_apply]
    using congrArg (fun K : Matrix B B ℂ => K (b i) (b j)) h

end Reindex

section NativeReference

open TwoBlockSumBoundary KrausRecordTraceNorm

variable {I R : Type} {p : ℕ}
  [Fintype I] [DecidableEq I] [Fact p.Prime] [Finite R] [DecidableEq R]

local notation "W" => WordPair I p

/-- Coordinate choice is not a physical permutation: the chronological
matrix acts exactly on the native pair slice with the reference fixed. -/
theorem referenced_pair_action (a : Fin m ≃ R × W) (b : Fin n ≃ R × W)
    (K : Matrix W W ℂ) (u : R × W → ℂ) :
    referenced a b K *ᵥ (u ∘ a) = onPair K u ∘ b := by
  let _ := Fintype.ofFinite R
  funext i
  change (∑ j, referenced a b K i j * u (a j)) =
    (∑ w : W, K (b i).2 w * u ((b i).1, w))
  simp only [referenced_apply]
  rw [a.sum_comp (fun x => (if (b i).1 = x.1 then K (b i).2 x.2 else 0) * u x),
    Fintype.sum_prod_type]
  simp [ite_mul]

/-- Two physically referenced native operations keep exactly the two
history labels. The amplitude of their chronological leaf is the
slicewise action of the second matrix times the first, without acting
on the shared reference. -/
theorem routedStep_native_pair_prefix {O J : Type}
    [Fintype H] [Fintype O] [Fintype J] [DecidableEq H] [DecidableEq O] [DecidableEq J]
    {q : ℕ} (a : Fin m ≃ R × W) (b : Fin n ≃ R × W) (c : Fin q ≃ R × W)
    (K : H → O → Matrix W W ℂ) (L : H × O → J → Matrix W W ℂ)
    (u : H → R × W → ℂ) (h : H) (o : O) (j : J) :
    routedStep (fun v f => referenced b c (L v f)) Prod.mk
      (routedStep (fun v f => referenced a b (K v f)) Prod.mk
        (fun i => pureBlock (u i ∘ a))) ((h, o), j) =
      pureBlock (onPair (L (h, o) j * K h o) (u h) ∘ c) := by
  rw [routedStep_two_full_histories, ← Matrix.mulVec_mulVec, referenced_pair_action,
    referenced_pair_action, onPair_mul]

end NativeReference

section Schedule

open SignedExpansion

variable {k : ℕ} {Record : ℕ → Type} {d : ℕ → ℕ}
  [∀ i, Fintype (Record i)] [∀ i, DecidableEq (Record i)]
  {Raw : Fin k → Type} [∀ i, Fintype (Raw i)]

variable (route : ∀ i : Fin k, Record i.val → Raw i → Record (i.val + 1))

/-- A complete amplitude decoder supplies the contractivity leg of the
signed bound without requiring contractivity to be separately assumed
for each native cut. Native evaluation still supplies the good identities
and one whole-column deviation estimate per physical occurrence. -/
theorem signed_decoded_le
    (x : RecordedState Record d 0)
    (M : (Fin (d k) → ℂ) →ₗ[ℂ] (Fin n × E → ℂ))
    (hM : ∀ u v, (crossGram (M u) (M v)).trace = (dyad u v).trace)
    (actual ideal : PhysicalSchedule Raw Record d) (ε : Fin k → ℝ)
    (hε : ∀ i, 0 ≤ ε i)
    (hA : ∀ i h, ∑ o, (actual i h o)ᴴ * actual i h o = 1)
    (hDev : RawBudget actual ideal ε)
    (ws : List (Finset (Fin k))) (h0 : ∅ ∉ ws)
    (hgood : ∀ F ∈ witnessFree ws, decodeRecord M (eval (RecordedState Record d) k x
        (F.piecewise (scheduledStep route actual) (scheduledStep route ideal))) =
      decodeRecord M (eval (RecordedState Record d) k x (scheduledStep route ideal))) :
    (traceGauge n).size
        (decodeRecord M (eval (RecordedState Record d) k x (scheduledStep route actual)) -
          decodeRecord M (eval (RecordedState Record d) k x (scheduledStep route ideal))) ≤
      (∑ S : Finset (Fin k), (witnessCoefficients ws S).natAbs * ∏ i ∈ S, ε i) *
        (cutGauge Record d 0).size x := by
  exact signed_routed_decoded_le route (traceGauge n) x (decodeRecord M)
    actual ideal ε hε hA hDev ws h0 hgood (decodeRecord_contracts M hM)

/-- End-to-end use of native history identities. The schedule proof
identifies its actual pure blocks (including zero-weight padding), and
the native calculation compares the resulting sums of Grams. This
adapter keeps the observable and its trace-norm contraction identical
across the whole signed expansion. -/
theorem signed_decoded_le_of_native_histories
    {A B : Type} [Fintype A] [Fintype B]
    (a : Fin (d k) ≃ A) (b : Fin n ≃ B)
    (M : (A → ℂ) →ₗ[ℂ] (B × E → ℂ))
    (hM : ∀ u v, (crossGram (M u) (M v)).trace = (dyad u v).trace)
    (x : RecordedState Record d 0)
    (actual ideal : PhysicalSchedule Raw Record d) (ε : Fin k → ℝ)
    (hε : ∀ i, 0 ≤ ε i)
    (hA : ∀ i h, ∑ o, (actual i h o)ᴴ * actual i h o = 1)
    (hDev : RawBudget actual ideal ε)
    (ws : List (Finset (Fin k))) (h0 : ∅ ∉ ws)
    (v : Record k → A → ℂ)
    (hv : eval (RecordedState Record d) k x (scheduledStep route ideal) =
      fun j => pureBlock (v j ∘ a))
    (hNative : ∀ F ∈ witnessFree ws, ∃ u : Record k → A → ℂ,
      eval (RecordedState Record d) k x
        (F.piecewise (scheduledStep route actual) (scheduledStep route ideal)) =
          (fun j => pureBlock (u j ∘ a)) ∧
      (∑ j, crossGram (M (u j)) (M (u j))) = ∑ j, crossGram (M (v j)) (M (v j))) :
    let D := decodeRecord (H := Record k) (reindexDecoder a b M)
    (traceGauge n).size
        (D (eval (RecordedState Record d) k x (scheduledStep route actual)) -
          D (eval (RecordedState Record d) k x (scheduledStep route ideal))) ≤
      (∑ S : Finset (Fin k), (witnessCoefficients ws S).natAbs * ∏ i ∈ S, ε i) *
        (cutGauge Record d 0).size x := by
  dsimp only
  apply signed_decoded_le route x (reindexDecoder a b M) (reindexDecoder_trace a b M hM)
    actual ideal ε hε hA hDev ws h0
  intro F hF
  obtain ⟨u, hu, h⟩ := hNative F hF
  rw [hu, hv]
  exact decodeRecord_eq_of_native a b M u v h

end Schedule

end

end FTQCLean.AharonovBenOr.NativeSUMSignedCut

end

/-!
## Common raw histories for marked native SUM patterns

A pattern changes the type of native outcome at each physical location.
Inject its actual history into a fixed raw alphabet and fill absent
outcomes with zero. This is a routing identity, not a noise estimate.
-/

section

open scoped Matrix BigOperators

namespace FTQCLean.AharonovBenOr.NativeSUMRawAlphabet

noncomputable section

section Padding

variable {H U V : Type}

/-- Extend a physical outcome family by zero on labels that never occur. -/
def pad [Zero V] (e : H ↪ U) (f : H → V) (u : U) : V := by
  classical
  exact if h : ∃ i, e i = u then f h.choose else 0

@[simp] theorem pad_hit [Zero V] (e : H ↪ U) (f : H → V) (h : H) :
    pad e f (e h) = f h := by
  classical
  unfold pad
  rw [dite_eq_left (show ∃ i, e i = e h from ⟨h, rfl⟩)]
  congr 1
  exact e.injective (Exists.choose_spec (show ∃ i, e i = e h from ⟨h, rfl⟩))

theorem pad_miss [Zero V] (e : H ↪ U) (f : H → V) {u : U}
    (hu : ¬ ∃ h, e h = u) : pad e f u = 0 := by
  classical
  exact dite_eq_right hu

/-- An observation vanishing on a zero column is unchanged after padding.
It need not be linear, so this also applies to Gram and Kraus squares. -/
theorem sum_pad [Fintype H] [Fintype U] [Zero V] {Z : Type} [AddCommMonoid Z]
    (e : H ↪ U) (f : H → V) (g : V → Z) (hg : g 0 = 0) :
    (∑ u, g (pad e f u)) = ∑ h, g (f h) := by
  classical
  rw [← Finset.sum_subset (show Finset.univ.map e ⊆ Finset.univ from subset_univ _)]
  · rw [Finset.sum_map]
    simp
  · intro u _ hu
    rw [pad_miss e f (fun ⟨h, hh⟩ => hu (mem_map.mpr ⟨h, mem_univ _, hh⟩)), hg]

theorem pad_complete [Fintype H] [Fintype U] {A B : Type}
    [Fintype B] [DecidableEq A] (e : H ↪ U) (K : H → Matrix B A ℂ)
    (hc : ∑ h, (K h)ᴴ * K h = 1) :
    ∑ u, (pad e K u)ᴴ * pad e K u = 1 := by
  rw [sum_pad e K (fun A => Aᴴ * A) (by simp), hc]

section Adaptive

variable {C : H → Type} {T : Type}

/-- The global embedding retains both labels and can select the second
embedding from the first physical outcome. -/
def bindEmbedding (e : H ↪ U) (d : ∀ h, C h ↪ T) : (Σ h, C h) ↪ U × T where
  toFun x := (e x.1, d x.1 x.2)
  inj' := by
    rintro ⟨u, v⟩ ⟨u', v'⟩ h
    have hu : u = u' := e.injective (congrArg Prod.fst h)
    subst u'
    have hv : v = v' := (d u).injective (congrArg Prod.snd h)
    subst v'
    rfl

/-- An admitted first record dispatches only to its native continuation.
The supplied fallback makes the slot physical on unreachable histories. -/
def paddedTail [Zero V] (e : H ↪ U) (d : ∀ h, C h ↪ T)
    (L : ∀ h, C h → V) (fallback : T → V) (u : U) (t : T) : V := by
  classical
  exact if hu : ∃ h, e h = u then pad (d hu.choose) (L hu.choose) t else fallback t

theorem paddedTail_hit [Zero V] (e : H ↪ U) (d : ∀ h, C h ↪ T)
    (L : ∀ h, C h → V) (fallback : T → V) (h : H) (t : T) :
    paddedTail e d L fallback (e h) t = pad (d h) (L h) t := by
  classical
  unfold paddedTail
  have he : ∃ i, e i = e h := ⟨h, rfl⟩
  rw [dite_eq_left he]
  have hh := e.injective he.choose_spec
  rw [hh]

/-- Padding the completed adaptive instrument and padding the two
chronological slots independently produce identical raw columns. This
uses only the absorbing-zero laws, not probability or trace preservation. -/
theorem pad_bind [MulZeroClass V] (e : H ↪ U) (d : ∀ h, C h ↪ T)
    (K : H → V) (L : ∀ h, C h → V) (fallback : T → V) (u : U) (t : T) :
    pad (bindEmbedding e d) (fun x => L x.1 x.2 * K x.1) (u, t) =
      paddedTail e d L fallback u t * pad e K u := by
  classical
  by_cases hu : ∃ h, e h = u
  · obtain ⟨h, rfl⟩ := hu
    rw [paddedTail_hit, pad_hit]
    by_cases ht : ∃ j, d h j = t
    · obtain ⟨j, rfl⟩ := ht
      rw [show (e h, d h j) = bindEmbedding e d ⟨h,j⟩ from rfl, pad_hit]
      rw [pad_hit]
    · rw [pad_miss (d h) _ ht, zero_mul]
      apply pad_miss
      rintro ⟨⟨h', j⟩, he⟩
      have hh : h' = h := e.injective (congrArg Prod.fst he)
      subst h'
      exact ht ⟨j, congrArg Prod.snd he⟩
  · rw [pad_miss e K hu, mul_zero]
    apply pad_miss
    rintro ⟨⟨h, _⟩, he⟩
    exact hu ⟨h, congrArg Prod.fst he⟩

/-- Fallback choices are invisible for this particular first instrument.
The statement does not let a hybrid substitute a different prefix. -/
theorem paddedTail_mul_independent [MulZeroClass V] (e : H ↪ U)
    (d : ∀ h, C h ↪ T) (K : H → V) (L : ∀ h, C h → V)
    (F G : T → V) (u : U) (t : T) :
    paddedTail e d L F u t * pad e K u =
      paddedTail e d L G u t * pad e K u :=
  (pad_bind e d K L F u t).symm.trans (pad_bind e d K L G u t)

/-- The second slot is complete even on unreachable records, which
the arbitrary signed input norm bound must still be able to test. -/
theorem paddedTail_complete [Fintype T] [∀ h, Fintype (C h)]
    {A B : Type} [Fintype B] [DecidableEq A]
    (e : H ↪ U) (d : ∀ h, C h ↪ T) (L : ∀ h, C h → Matrix B A ℂ)
    (fallback : T → Matrix B A ℂ)
    (hL : ∀ h, ∑ v, (L h v)ᴴ * L h v = 1)
    (hf : ∑ t, (fallback t)ᴴ * fallback t = 1)
    (u : U) :
    ∑ t, (paddedTail e d L fallback u t)ᴴ * paddedTail e d L fallback u t = 1 := by
  classical
  by_cases hu : ∃ i, e i = u
  · obtain ⟨i, rfl⟩ := hu
    simp only [paddedTail_hit]
    exact pad_complete (d i) (L i) (hL i)
  · simpa only [paddedTail, dite_eq_right hu] using hf

/-- A single identity column is a complete fallback for an unreachable
history. It is not a postselection rule for reachable records. -/
def identityTail {A : Type} [DecidableEq A] (t₀ : T) (t : T) : Matrix A A ℂ := by
  classical
  exact if t = t₀ then 1 else 0

theorem identityTail_complete {A : Type} [Fintype A] [DecidableEq A] [Fintype T]
    (t₀ : T) : ∑ t, (identityTail (A := A) t₀ t)ᴴ * identityTail t₀ t = 1 := by
  classical
  have h (t : T) :
      (identityTail (A := A) t₀ t)ᴴ * identityTail t₀ t =
        if t = t₀ then 1 else 0 := by
    by_cases ht : t = t₀ <;> simp [identityTail, ht]
  simp only [h, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end Adaptive

end Padding

section Native

open AddressedFaultSupport

/-- The unmarked gate uses the distinguished ordinary label; a marked
replacement uses its own raw outcome. Neither is confused with a zero
padding column. -/
def labelEmbedding (b : Bool) (K : Type) : PatternLabel b K ↪ Option K := by
  cases b
  · refine ⟨fun _ => none, fun u v _ => ?_⟩
    exact @Subsingleton.elim Unit inferInstance u v
  · exact ⟨some, fun _ _ h => Option.some.inj h⟩

@[simp] theorem labelEmbedding_unmarked {K : Type} (u : PatternLabel false K) :
    labelEmbedding false K u = none := rfl

@[simp] theorem labelEmbedding_marked {K : Type} (u : PatternLabel true K) :
    labelEmbedding true K u = some u := rfl

/-- No marked history can be misread as an unmarked one at a location. -/
theorem labelEmbedding_disjoint {K : Type} (u : PatternLabel false K)
    (v : PatternLabel true K) : labelEmbedding false K u ≠ labelEmbedding true K v := by
  intro h
  change (none : Option K) = some v at h
  cases h

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

open TwoBlockSumBoundary

variable {order₀ order₁ : List I}

variable {K₀ : SUMClock I p order₀ → Type} [∀ i, Fintype (K₀ i)]

variable {K₁ : SUMClock I p order₁ → Type} [∀ i, Fintype (K₁ i)]

/-- The padded history type depends on the addressed list and raw
replacement types, but not on the chosen subdraw. -/
abbrev RawHistory {n : ℕ} (K : Fin n → Type) := ∀ i, Option (K i)

def historyEmbedding (P : NativeKrausPattern (addressedSUM (p := p) order₀) K₀) :
    P.Outcome ↪ RawHistory K₀ where
  toFun u i := labelEmbedding (P.marked i) (K₀ i) (u i)
  inj' _ _ h := funext fun i =>
    (labelEmbedding (P.marked i) (K₀ i)).injective (congrFun h i)

/-- The two chronological slots use a fixed product of raw histories.
The second embedding uses the pattern selected by the actual first
history, not a seed shared across distinct first outcomes. -/
def twoHistoryEmbedding (P : NativeKrausPattern (addressedSUM (p := p) order₀) K₀)
    (B : P.Outcome → NativeKrausPattern (addressedSUM (p := p) order₁) K₁) :
    (Σ u, (B u).Outcome) ↪ RawHistory K₀ × RawHistory K₁ :=
  bindEmbedding (historyEmbedding P) (fun u => historyEmbedding (B u))

/-- On every raw outcome, the operator is exactly the adaptive product
of the two padded physical slots. -/
theorem sequentialSUM_pad_eq (P : NativeKrausPattern (addressedSUM (p := p) order₀) K₀)
    (B : P.Outcome → NativeKrausPattern (addressedSUM (p := p) order₁) K₁)
    (fallback : RawHistory K₁ → Matrix (WordPair I p) (WordPair I p) ℂ)
    (u : RawHistory K₀) (v : RawHistory K₁) :
    pad (twoHistoryEmbedding P B) (sequentialSUMOperator P B) (u, v) =
      paddedTail (historyEmbedding P) (fun h => historyEmbedding (B h))
        (fun h => (B h).operator) fallback u v * pad (historyEmbedding P) P.operator u :=
  pad_bind (historyEmbedding P) (fun h => historyEmbedding (B h)) P.operator
    (fun h => (B h).operator) fallback u v

/-- The first padded slot remains complete. The second slot must use a
complete fallback, not the zero instrument, on absent first records. -/
theorem sequentialSUM_slot_complete
    (P : NativeKrausPattern (addressedSUM (p := p) order₀) K₀)
    (B : P.Outcome → NativeKrausPattern (addressedSUM (p := p) order₁) K₁)
    (fallback : RawHistory K₁ → Matrix (WordPair I p) (WordPair I p) ℂ)
    (hf : ∑ v, (fallback v)ᴴ * fallback v = 1) :
    (∑ u, (pad (historyEmbedding P) P.operator u)ᴴ * pad (historyEmbedding P) P.operator u) = 1 ∧
      ∀ u, let L := paddedTail (historyEmbedding P) (fun h => historyEmbedding (B h))
                    (fun h => (B h).operator) fallback u
           ∑ v, (L v)ᴴ * L v = 1 :=
  ⟨pad_complete _ _ P.operator_complete, fun u =>
    paddedTail_complete _ _ _ _ (fun h => (B h).operator_complete) hf u⟩

open NativeCleanStack NativeSUMSignedCut

variable {R L E : Type} [Fintype E]

/-- Inserting absent raw histories does not affect the decoded matrix,
even with an external reference and a retained decoder environment. -/
theorem padded_pair_gram {H U : Type} [Fintype H] [Fintype U]
    (e : H ↪ U) (K : H → Matrix (WordPair I p) (WordPair I p) ℂ)
    (M : (R × WordPair I p → ℂ) →ₗ[ℂ] (L × E → ℂ))
    (v w : R × WordPair I p → ℂ) :
    (∑ u, crossGram (M (onPair (pad e K u) v)) (M (onPair (pad e K u) w))) =
      ∑ h, crossGram (M (onPair (K h) v)) (M (onPair (K h) w)) := by
  apply sum_pad e K (fun A => crossGram (M (onPair A v)) (M (onPair A w)))
  have h (u : R × WordPair I p → ℂ) :
      onPair (0 : Matrix (WordPair I p) (WordPair I p) ℂ) u = 0 := by
    funext x
    change ((0 : Matrix (WordPair I p) (WordPair I p) ℂ) *ᵥ
      (fun y => u (x.1, y))) x.2 = 0
    simp
  simp only [h, map_zero]
  ext i j
  change (∑ e : E, (0 : ℂ) * star 0) = 0
  simp

/-- Compare two good native subdraws on the same padded public shape
even if their valid raw records do not coincide. This supplies the
native equality required by the signed Hermitian observation bridge. -/
theorem sequentialSUM_padded_gram_eq
    (P P' : NativeKrausPattern (addressedSUM (p := p) order₀) K₀)
    (B : P.Outcome → NativeKrausPattern (addressedSUM (p := p) order₁) K₁)
    (B' : P'.Outcome → NativeKrausPattern (addressedSUM (p := p) order₁) K₁)
    (M : (R × WordPair I p → ℂ) →ₗ[ℂ] (L × E → ℂ))
    (v w : R × WordPair I p → ℂ)
    (h : (∑ e, crossGram (M (onPair (sequentialSUMOperator P B e) v))
        (M (onPair (sequentialSUMOperator P B e) w))) =
      ∑ e, crossGram (M (onPair (sequentialSUMOperator P' B' e) v))
        (M (onPair (sequentialSUMOperator P' B' e) w))) :
    (∑ u, crossGram (M (onPair (pad (twoHistoryEmbedding P B)
          (sequentialSUMOperator P B) u) v))
        (M (onPair (pad (twoHistoryEmbedding P B) (sequentialSUMOperator P B) u) w))) =
      ∑ u, crossGram (M (onPair (pad (twoHistoryEmbedding P' B')
          (sequentialSUMOperator P' B') u) v))
        (M (onPair (pad (twoHistoryEmbedding P' B') (sequentialSUMOperator P' B') u) w)) := by
  rw [padded_pair_gram, padded_pair_gram, h]

section Routed

open HermitianRecordChronology KrausRecordTraceNorm

variable [Finite R] [DecidableEq R]
  [DecidableEq (RawHistory K₀)] [DecidableEq (RawHistory K₁)]

/-- The common-alphabet native prefix evaluates to exactly the padded
amplitude at each full recorded leaf. Coordinates are finitary only
for the trace-norm interface and leave the reference untouched. -/
theorem sequentialSUM_routed_full_record {m : ℕ} (a : Fin m ≃ R × WordPair I p)
    (P : NativeKrausPattern (addressedSUM (p := p) order₀) K₀)
    (B : P.Outcome → NativeKrausPattern (addressedSUM (p := p) order₁) K₁)
    (fallback : RawHistory K₁ → Matrix (WordPair I p) (WordPair I p) ℂ)
    (u : RawHistory K₀) (v : RawHistory K₁) (ψ : R × WordPair I p → ℂ) :
    let first := fun (_ : Unit) t => referenced a a (pad (historyEmbedding P) P.operator t)
    let second := fun (h : Unit × RawHistory K₀) t => referenced a a
      (paddedTail (historyEmbedding P) (fun j => historyEmbedding (B j))
        (fun j => (B j).operator) fallback h.2 t)
    routedStep second Prod.mk
      (routedStep first Prod.mk (fun _ => pureBlock (ψ ∘ a))) (((), u), v) =
      pureBlock (onPair
        (pad (twoHistoryEmbedding P B) (sequentialSUMOperator P B) (u, v)) ψ ∘ a) := by
  dsimp only
  rw [routedStep_native_pair_prefix, sequentialSUM_pad_eq]

end Routed

end Native

end

end FTQCLean.AharonovBenOr.NativeSUMRawAlphabet

end
