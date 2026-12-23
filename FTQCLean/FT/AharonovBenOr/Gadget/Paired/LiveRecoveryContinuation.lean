/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Paired.OwnedRecoveryChainReadout

/-!
# Next noisy SUM on a shared live recovery output

The new native SUM is selected by the actual retained prefix record.
The prefix operator is used once. Only fresh recovery histories enter the
suffix; its input support is the physical residual already present at the cut.
-/

open Matrix Finset
open scoped BigOperators Matrix

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary

open RepeatedExtraction AddressedFaultSupport RecoveryFaultSets RecoveryLaneFault
open JointExtractionFault JointPhaseExtractionFault RecoveryFaultLocations

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "U" => RepeatedExtraction.Word I p
local notation "W" => WordPair I p
local notation "Q" => (ZMod p × ZMod p)

variable {A Ω H T₀ J V R F : Type} [DecidableEq A]
  [Fintype H] [Fintype T₀] [Fintype J] [Fintype V]
  {b s : Bool → OwnedRecovery.NativeSchedule I p}
  {order : List I} {K : SUMClock I p order → Type} [∀ j, Fintype (K j)]

local notation "Env" => OtherPorts I p
local notation "Label" => (H × T₀) × (J × V) × (Raw I p × Raw I p)

noncomputable local instance nextEnv : Fintype Env := inferInstance
noncomputable local instance nextEnvPair : Fintype (Env × Env) := inferInstance
noncomputable local instance nextLabel : Fintype Label := inferInstance

/-- All earlier records stay in the index; their output is not redecoded,
resampled, or applied a second time. -/
def continuedLiveOperator
    (C : F → Matrix W W ℂ)
    (P : F → NativeKrausPattern (addressedSUM (p := p) order) K)
    (N : Bool → Label → Matrix ((Env × Env) × U) U ℂ)
    (a : F) (t : (P a).Outcome × Label × Label × (Env × Env) × (Env × Env)) :
    Matrix W W ℂ :=
  successorOperator (P a) (fun _ => N false) (fun _ => N true) t * C a

theorem continuedLiveOperator_complete [Fintype F]
    (C : F → Matrix W W ℂ)
    (P : F → NativeKrausPattern (addressedSUM (p := p) order) K)
    (N : Bool → Label → Matrix ((Env × Env) × U) U ℂ)
    (hC : ∑ a, (C a)ᴴ * C a = 1) (hN : ∀ j, ∑ l, (N j l)ᴴ * N j l = 1) :
    (∑ e : Σ a, (P a).Outcome × Label × Label × (Env × Env) × (Env × Env),
      (continuedLiveOperator C P N e.1 e.2)ᴴ * continuedLiveOperator C P N e.1 e.2) = 1 :=
  recordedOperator_complete C
    (fun a => successorOperator (P a) (fun _ => N false) (fun _ => N true)) hC
    (fun a => successorOperator_complete (P a) _ _ (fun _ => hN false) (fun _ => hN true))

set_option maxHeartbeats 2400000 in
-- Both recovery schedules and the dependent native outcome family are elaborated here.
/-- On one original draw, charge the preceding residual and the new SUM columns
by union, then use them as the input support of the next two physical recoveries.
The result is another live Pauli span, not a destructive readout. -/
theorem continuedLiveOperator_span [Finite R] {post : List I}
    (clock : (PairedClock b order ⊕ PairedClock s post) ↪ A)
    (M : ∀ j, OwnedRecoveryInstrument (s j) A Ω H T₀ J V)
    (hM : ∀ j, (M j).MatchesDraw s (incomingEmbedding (pipePost clock)) j)
    (weights : Bool → I → (ZMod p)ˣ) (bX bZ : Bool → U)
    (α : U) (hα : ∀ i, α i ≠ 0) (d : ℕ)
    (hdX : ∀ j, ((2 * (s j).ditRadius + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist ((s j).ditCode : Set U))
    (hdZ : ∀ j, ((2 * (s j).phaseRadius + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist ((s j).phaseCode : Set U))
    (hC : ∀ j (y : ZMod p × U), polynomialLabelKet α hα d y.1 y.2 ≠ 0 →
      y.2 ∈ (s j).ditCode)
    (hFourier : ∀ j (y : ZMod p × U),
      wordAction (weightedFourierCircuit p (weights j)).op
        (fun a => polynomialLabelKet α hα d a.1 a.2) y ≠ 0 → y.2 ∈ (s j).phaseCode)
    (hn : order.Nodup) (hall : ∀ i, i ∈ order)
    (C : F → Matrix W W ℂ) (P : F → NativeKrausPattern (addressedSUM (p := p) order) K)
    (x : Finset A × Ω)
    (hP : ∀ a i, (P a).marked i = true ↔ sumEmbedding (pipePre clock) i ∈ x.1)
    {D : Finset I}
    (hx : ∀ j, (incomingMasks (pipePost clock) j x.1).InputFits
      (D ∪ sumDrawColumns (pipePre clock) x.1) (s j).ditRadius (s j).phaseRadius)
    (v : R × W → ℂ) (ψ : R × Q → ℂ)
    (hprior : ∀ a, onPair (C a) v ∈
      pairSpan D (encodedPair α hα d ψ))
    (a : F) (t : (P a).Outcome × Label × Label × (Env × Env) × (Env × Env)) :
    let N j := ownedSelectedFamily (M j) (weights j) 0 0 (bX j) (bZ j) x
    onPair (continuedLiveOperator C P N a t) v ∈
      pairSpan (successorColumns (pipePost clock) x.1)
        (encodedPair α hα d (fun y => ψ (y.1, (y.2.1, y.2.2 - y.2.1)))) := by
  intro N
  let w : (R × F) × W → ℂ := fun y => onPair (C y.1.2) v (y.1.1, y.2)
  have hw : RecordedPairSpan D (encodedPair α hα d ψ) w := hprior
  have hs := nativeSUM_recordedSpan (P a) D (encodedPair α hα d ψ) hw t.1
  rw [native_columns_from_pairedClock (pipePre clock) x.1 (P a) (hP a),
    sum_encodedPair order hn hall α hα d ψ] at hs
  have hr := appendOwnedRecovery_recordedSpan_of_inputFits (pipePost clock) M hM weights bX bZ
    α hα d hdX hdZ hC hFourier _ hs x t.2.1 t.2.2.1 hx
  have he :
      (fun y : R × W => appendPairRecovery (N false t.2.1) (N true t.2.2.1)
        (onPair ((P a).operator t.1) w) ((y.1, (a, t.2.2.2.1, t.2.2.2.2)), y.2)) =
      onPair (continuedLiveOperator C P N a t) v := by
    funext y
    rw [appendPairRecovery_slice (N false t.2.1) (N true t.2.2.1) _
      a t.2.2.2.1 t.2.2.2.2 y, onPair_recordSlice, continuedLiveOperator, onPair_mul,
      successorOperator_apply]
  rw [← he]
  exact hr (a, t.2.2.2.1, t.2.2.2.2)

/-- Consume a prior full coefficient certificate without selecting or
destroying either its physical output or its external reference. -/
theorem priorLiveSpan_of_probe (α : U) (hα : ∀ i, α i ≠ 0) (d : ℕ)
    (C : F → Matrix W W ℂ) {D : Finset I}
    (h : ∀ a, (fun y : Q × W => (C a * preSUMCode α hα d) y.2 y.1) ∈
      pairSpan D (encodedPair α hα d (identityProbe p)))
    (ψ : R × Q → ℂ) (a : F) :
    onPair (C a) (encodedPair α hα d ψ) ∈
      pairSpan D (encodedPair α hα d
        (fun y => ψ (y.1, (y.2.1, y.2.2 - y.2.1)))) :=
  liveSpan_onPair_logicalSUM α hα d (C a) ψ (h a)

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary
