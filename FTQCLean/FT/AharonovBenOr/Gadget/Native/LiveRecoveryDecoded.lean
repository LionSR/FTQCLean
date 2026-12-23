/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Paired.LiveRecoveryContinuation
import FTQCLean.FT.AharonovBenOr.Gadget.Native.PairDecoder

/-!
# Observe the live recovery continuation through one fixed native decoder

Complete histories reproduce their input weight. A selected subset is
subnormalized; no outcome is resampled or individually normalized.
-/

open Matrix Finset
open scoped Matrix BigOperators
namespace FTQCLean.AharonovBenOr.NativeCleanStack

open TwoBlockSumBoundary NativeEncodedCut
open FTQCLean.Location.DecodedCutSpan
open CleanPhaseRange CleanRawSyndromeInstrument CleanReserveOutput
open RepeatedExtraction AddressedFaultSupport QuantumCircuit
open RecoveryLaneFault JointExtractionFault JointPhaseExtractionFault
open RecoveryFaultSets RecoveryFaultLocations

noncomputable section

section Observation

variable {X E H J : Type} [Fintype X] [Fintype E]

/-- Every retained branch on a common normalized ray contributes its
actual predecoder trace coefficient, even if some histories have zero weight. -/
theorem sum_observed_eq_trace_smul {Y : Type} [Fintype Y]
    (M : (Y → ℂ) →ₗ[ℂ] (X × E → ℂ))
    (hM : ∀ a b, (crossGram (M a) (M b)).trace = (dyad a b).trace)
    (ψ : X → ℂ) (hψ : (dyad ψ ψ).trace = 1)
    (s : Finset H) (u v : H → Y → ℂ)
    (hu : ∀ h ∈ s, M (u h) ∈ ray ψ) (hv : ∀ h ∈ s, M (v h) ∈ ray ψ) :
    (∑ h ∈ s, crossGram (M (u h)) (M (v h))) =
      (∑ h ∈ s, (dyad (u h) (v h)).trace) • dyad ψ ψ := by
  rw [Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro h hh
  rw [crossGram_of_common_ray ψ hψ _ _ (hu h hh) (hv h hh), hM]

/-- Two complete families can retain different records. They give the
same observed output when their amplitudes lie on the same ray and
their total weight agrees, without matching the individual histories. -/
theorem sum_observed_eq_of_same_weight {Y : Type} [Fintype Y]
    (M : (Y → ℂ) →ₗ[ℂ] (X × E → ℂ))
    (hM : ∀ a b, (crossGram (M a) (M b)).trace = (dyad a b).trace)
    (ψ : X → ℂ) (hψ : (dyad ψ ψ).trace = 1)
    (s : Finset H) (t : Finset J) (u v : H → Y → ℂ) (a b : J → Y → ℂ)
    (hu : ∀ h ∈ s, M (u h) ∈ ray ψ) (hv : ∀ h ∈ s, M (v h) ∈ ray ψ)
    (ha : ∀ j ∈ t, M (a j) ∈ ray ψ) (hb : ∀ j ∈ t, M (b j) ∈ ray ψ)
    (hw : (∑ h ∈ s, (dyad (u h) (v h)).trace) =
      ∑ j ∈ t, (dyad (a j) (b j)).trace) :
    (∑ h ∈ s, crossGram (M (u h)) (M (v h))) =
      ∑ j ∈ t, crossGram (M (a j)) (M (b j)) := by
  rw [sum_observed_eq_trace_smul M hM ψ hψ s u v hu hv,
    sum_observed_eq_trace_smul M hM ψ hψ t a b ha hb, hw]

end Observation

section Continued

variable {I R : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime] [Fintype R]
variable {S T : Type} [AddCommGroup S] [AddCommGroup T]

local notation "U" => RepeatedExtraction.Word I p
local notation "W" => WordPair I p
local notation "V" => U × (R × U)
local notation "Q" => ZMod p × ZMod p

/-- The order of the two arguments reverses because the matrix dyad is
conjugate-linear in its second argument. -/
theorem trace_dyad_jointPair {Y : Type} [Fintype Y] (u v : R × Y → ℂ) :
    (dyad u v).trace = jointPair v u := by
  simp only [Matrix.trace, Matrix.diag, dyad, Fintype.sum_prod_type, jointPair, slicePair,
    mul_comm]

/-- The physical Gram identity preserves all reference coherences. -/
theorem sum_onPair_trace_dyad {H : Type} [Fintype H]
    (K : H → Matrix W W ℂ) (hK : ∑ h, (K h)ᴴ * K h = 1) (u v : R × W → ℂ) :
    (∑ h, (dyad (onPair (K h) u) (onPair (K h) v)).trace) = (dyad u v).trace := by
  simp only [trace_dyad_jointPair]
  exact sum_onPair_jointPair K hK v u

/-- The native decoder uses the second active cut at output. This
permutation preserves the normalization of the addressed codeword. -/
theorem pairCutKet_true_trace (α : U) (hα₀ : ∀ i, α i ≠ 0) (d : ℕ) (ψ : R × Q → ℂ) :
    (dyad (pairCutKet true α hα₀ d ψ) (pairCutKet true α hα₀ d ψ)).trace =
      (dyad (encodedPair α hα₀ d ψ) (encodedPair α hα₀ d ψ)).trace := by
  let e : V ≃ R × W := (activeSwap (I := I) (R := R) (p := p)).trans firstCutEquiv
  have he : pairCutKet true α hα₀ d ψ = pullKet e (encodedPair α hα₀ d ψ) := by
    funext x
    exact pairCutKet_eq_addressed true α hα₀ d ψ x
  rw [he, ← pullOperator_dyad, pullOperator_trace]

/-- A unit-trace codeword has a pivot; there is no need to choose one
using a particular logical basis or a nonzero reference component. -/
theorem exists_nonzero_of_trace_dyad {X : Type} [Fintype X] (v : X → ℂ)
    (hv : (dyad v v).trace = 1) : ∃ k, v k ≠ 0 := by
  classical
  by_contra! h
  simp [dyad, Matrix.trace, Matrix.diag, h] at hv

variable {A Ω H T₀ J B F : Type} [DecidableEq A]
  [Fintype H] [Fintype T₀] [Fintype J] [Fintype B] [Fintype F]
  {b s : Bool → OwnedRecovery.NativeSchedule I p}
  {order post : List I} {K : SUMClock I p order → Type} [∀ j, Fintype (K j)]

local notation "Env" => OtherPorts I p
local notation "Label" => (H × T₀) × (J × B) × (Raw I p × Raw I p)

noncomputable local instance decodedEnv : Fintype Env := inferInstance
noncomputable local instance decodedEnvPair : Fintype (Env × Env) := inferInstance
noncomputable local instance decodedLabel : Fintype Label := inferInstance
local instance decodedWordHist : Fintype (WordHist I p) :=
  instFintypeProd (α := ((HalfHist I p × Unit) × HalfHist I p)) (β := Unit)

set_option maxHeartbeats 550000 in
-- The dependent native histories and two-block clean cut are elaborated together.
/-- Decode one actual continued SUM and its two owned noisy recoveries.
The marked physical columns and recovery histories come from the same
draw. The output is the ideal encoded SUM dyad with coefficient equal
to the incoming ket's squared mass, not to the mass of one branch. -/
theorem continuedLiveOperator_decoded
    (clock : (PairedClock b order ⊕ PairedClock s post) ↪ A)
    (M : ∀ j, OwnedRecoveryInstrument (s j) A Ω H T₀ J B)
    (hM : ∀ j, (M j).MatchesDraw s (incomingEmbedding (pipePost clock)) j)
    (weights : Bool → I → (ZMod p)ˣ) (bX bZ : Bool → U)
    (α : U) (hα : Function.Injective α) (hα₀ : ∀ i, α i ≠ 0)
    (d : ℕ) (hm : Fintype.card I = 3 * d + 1)
    (hdX : ∀ j, ((2 * (s j).ditRadius + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist ((s j).ditCode : Set U))
    (hdZ : ∀ j, ((2 * (s j).phaseRadius + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist ((s j).phaseCode : Set U))
    (hC : ∀ j (y : ZMod p × U), polynomialLabelKet α hα₀ d y.1 y.2 ≠ 0 →
      y.2 ∈ (s j).ditCode)
    (hFourier : ∀ j (y : ZMod p × U),
      wordAction (weightedFourierCircuit p (weights j)).op
        (fun a => polynomialLabelKet α hα₀ d a.1 a.2) y ≠ 0 → y.2 ∈ (s j).phaseCode)
    (hn : order.Nodup) (hall : ∀ i, i ∈ order)
    (C : F → Matrix W W ℂ) (P : F → NativeKrausPattern (addressedSUM (p := p) order) K)
    (hpre : ∑ a, (C a)ᴴ * C a = 1)
    (x : Finset A × Ω)
    (hP : ∀ a i, (P a).marked i = true ↔ sumEmbedding (pipePre clock) i ∈ x.1)
    {D : Finset I}
    (hx : ∀ j, (incomingMasks (pipePost clock) j x.1).InputFits
      (D ∪ sumDrawColumns (pipePre clock) x.1) (s j).ditRadius (s j).phaseRadius)
    (v : R × W → ℂ) (ψ : R × Q → ℂ)
    (hψ : (dyad (encodedPair α hα₀ d ψ) (encodedPair α hα₀ d ψ)).trace = 1)
    (hprior : ∀ a, onPair (C a) v ∈ pairSpan D (encodedPair α hα₀ d ψ))
    (checkDit : U →+ S) (checkPhase : U →+ T)
    (hd : ∀ w, checkDit w = 0 ↔ w ∈ reedSolomon α (d + 1))
    (hz : ∀ w, checkPhase w = 0 ↔ w ∈ reedSolomon α (2 * d + 1))
    (qx qz : ℕ) (cx cz : ℂ) (j : I) (reserveDit reservePhase : U → ℂ)
    (hvD : ∑ w : U, reserveDit w * star (reserveDit w) = 1)
    (hvZ : ∑ w : U, reservePhase w * star (reservePhase w) = 1)
    (hcD : ∑ w : U, target checkDit cx w * star (target checkDit cx w) = 1)
    (hcZ : ∑ w : U, target checkPhase cz w * star (target checkPhase cz w) = 1)
    {DX DZ : ℕ}
    (hDX : (DX : ℕ∞) ≤ ClassicalCode.minDist (reedSolomon α (d + 1) : Set U))
    (hDZ : (DZ : ℕ∞) ≤ ClassicalCode.minDist (reedSolomon α (2 * d + 1) : Set U))
    (hbudget : let E := successorColumns (pipePost clock) x.1
      E.card ≤ qx ∧ E.card ≤ qz ∧ E.card + qx < DX ∧ E.card + qz < DZ) :
    let N j := ownedSelectedFamily (M j) (weights j) 0 0 (bX j) (bZ j) x
    let ψ' := fun y : R × Q => ψ (y.1, (y.2.1, y.2.2 - y.2.1))
    let out := pairCutKet true α hα₀ d ψ'
    let decode := (pairStack (R := R) α hα hα₀ d checkDit checkPhase
      qx qz cx cz j reserveDit reservePhase).comp firstCut
    (∑ e : Σ a, (P a).Outcome × Label × Label × (Env × Env) × (Env × Env),
      crossGram (decode (onPair (continuedLiveOperator C P N e.1 e.2) v))
        (decode (onPair (continuedLiveOperator C P N e.1 e.2) v))) =
      (dyad v v).trace • dyad out out := by
  intro N ψ' out decode
  have hout : (dyad out out).trace = 1 := by
    change (dyad (pairCutKet true α hα₀ d ψ') (pairCutKet true α hα₀ d ψ')).trace = 1
    rw [pairCutKet_true_trace, trace_dyad_jointPair,
      ← sum_encodedPair order hn hall α hα₀ d ψ, idealSUM_jointPair,
      ← trace_dyad_jointPair, hψ]
  obtain ⟨k, hk⟩ := exists_nonzero_of_trace_dyad out hout
  let Hist := Σ a, (P a).Outcome × Label × Label × (Env × Env) × (Env × Env)
  let Aop (e : Hist) := continuedLiveOperator C P N e.1 e.2
  have hOp : ∑ e, (Aop e)ᴴ * Aop e = 1 :=
    continuedLiveOperator_complete C P N hpre
      (fun z => ownedSelectedFamily_complete (M z) (weights z) 0 0 (bX z) (bZ z) x)
  obtain ⟨bx, bz, bxx, bzz⟩ := hbudget
  have hRay (e : Hist) (_he : e ∈ (Finset.univ : Finset Hist)) :
      decode (onPair (Aop e) v) ∈ ray out := by
    have hspan : onPair (Aop e) v ∈
        pairSpan (successorColumns (pipePost clock) x.1) (encodedPair α hα₀ d ψ') :=
      continuedLiveOperator_span clock M hM weights bX bZ α hα₀ d hdX hdZ hC hFourier
        hn hall C P x hP hx v ψ hprior e.1 e.2
    dsimp only [decode, out, LinearMap.comp_apply]
    exact pairStack_coherent_ray α hα hα₀ hm checkDit checkPhase hd hz qx qz
      order hn hall cx cz j reserveDit reservePhase hvD hvZ hcD hcZ hDX hDZ
      (successorColumns (pipePost clock) x.1) bx bz bxx bzz ψ' k hk (onPair (Aop e) v) hspan
  have hTrace (u w : R × W → ℂ) :
      (crossGram (decode u) (decode w)).trace = (dyad u w).trace := by
    dsimp only [decode, LinearMap.comp_apply]
    rw [pairStack_trace α hα hα₀ d checkDit checkPhase hd hz qx qz order hn hall
      cx cz j reserveDit reservePhase hvD hvZ hcD hcZ, firstCut_trace]
  change (∑ e : Hist, crossGram (decode (onPair (Aop e) v))
    (decode (onPair (Aop e) v))) = _
  rw [sum_observed_eq_trace_smul decode hTrace out hout Finset.univ
    (fun e => onPair (Aop e) v) (fun e => onPair (Aop e) v) hRay hRay,
    sum_onPair_trace_dyad Aop hOp v v]

end Continued

end

end FTQCLean.AharonovBenOr.NativeCleanStack
