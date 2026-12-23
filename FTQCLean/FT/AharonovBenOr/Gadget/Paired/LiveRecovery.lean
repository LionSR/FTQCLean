/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Paired.TerminalReadout
import FTQCLean.FT.Location.KrausRecordDeviation
import FTQCLean.FT.Location.TerminalReportNorm

/-!
# Trace norm of a live recovery

The next noisy SUM on a shared recovery output, trace-norm deviations on reference states, and the
readout after two rounds.
-/

open Matrix Finset

/-!
## Two owned recovery rounds with native terminal readout

The first pair of recovery reports may control the scheduled native SUM
instrument. Every completion retains both rounds' work indices.
-/

section

open scoped Matrix BigOperators

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary

open RepeatedExtraction AddressedFaultSupport RecoveryFaultSets RecoveryLaneFault
open JointExtractionFault JointPhaseExtractionFault RecoveryFaultLocations

noncomputable section

/-- Composition of complete instruments with record-dependent later
outcome alphabets. The initial operation is not normalized by its
selected record weight. -/
theorem recordedOperator_complete {X Y Z S : Type} [Fintype Y] [DecidableEq Y]
    [Fintype Z] [Fintype S] [DecidableEq X]
    {T : S → Type} [∀ s, Fintype (T s)]
    (A : S → Matrix Y X ℂ) (B : ∀ s, T s → Matrix Z Y ℂ)
    (hA : ∑ s, (A s)ᴴ * A s = 1) (hB : ∀ s, ∑ t, (B s t)ᴴ * B s t = 1) :
    (∑ e : Sigma T, (B e.1 e.2 * A e.1)ᴴ * (B e.1 e.2 * A e.1)) = 1 := by
  rw [Fintype.sum_sigma, ← hA]
  apply sum_congr rfl
  intro s _
  calc
    _ = (A s)ᴴ * (∑ t, (B s t)ᴴ * B s t) * A s := by
      rw [Matrix.mul_sum, Matrix.sum_mul]
      apply sum_congr rfl
      intro t _
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by rw [hB, Matrix.mul_one]

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "U" => RepeatedExtraction.Word I p
local notation "W" => WordPair I p
local notation "Q" => (ZMod p × ZMod p)
local notation "X" => (fun _ : Wire I => ZMod p)

variable {A Ω H T₀ J V R : Type} [DecidableEq A]
  [Fintype H] [Fintype T₀] [Fintype J] [Fintype V]
  {b s : Bool → OwnedRecovery.NativeSchedule I p}
  {pre post : List I} {K : SUMClock I p pre → Type} [∀ j, Fintype (K j)]

local notation "Env" => OtherPorts I p
local notation "Label" => (H × T₀) × (J × V) × (Raw I p × Raw I p)
local notation "Rec" => (Label × Label × (Env × Env) × (Env × Env))
local notation "Clock" => (PairedClock b pre ⊕ PairedClock s post)

noncomputable local instance chainEnv : Fintype Env := inferInstance

noncomputable local instance chainEnvPair : Fintype (Env × Env) := inferInstance

noncomputable local instance chainLabel : Fintype Label := inferInstance

noncomputable local instance chainWork : Fintype ((Env × Env) × (Env × Env)) := inferInstance

noncomputable local instance chainRight : Fintype (Label × (Env × Env) × (Env × Env)) :=
  inferInstance

noncomputable local instance chainRec : Fintype Rec := inferInstance

/-- The second round carries the actual outcome alphabet of the SUM
selected by the two incoming labels. -/
abbrev chainLaterRecords
    (P : Label → Label → NativeKrausPattern (addressedSUM (p := p) pre) K)
    (a : Rec) : Type :=
  (P a.1 a.2.1).Outcome × Rec

noncomputable local instance chainLaterFintype
    (P : Label → Label → NativeKrausPattern (addressedSUM (p := p) pre) K)
    (a : Rec) : Fintype (chainLaterRecords P a) := by
  unfold chainLaterRecords
  infer_instance

/-- The initial pair acts before the marked SUM. The full Kraus record
keeps both pairs of raw reports and both pairs of work indices. -/
def recordedRecoveryChain
    (P : Label → Label → NativeKrausPattern (addressedSUM (p := p) pre) K)
    (m n : Bool → Label → Matrix ((Env × Env) × U) U ℂ)
    (e : Sigma (chainLaterRecords P)) : Matrix W W ℂ :=
  successorOperator (P e.1.1 e.1.2.1) (fun _ => n false) (fun _ => n true) e.2 *
    pairRecoveryOperator (m false e.1.1) (m true e.1.2.1) e.1.2.2.1 e.1.2.2.2

theorem recordedRecoveryChain_complete
    (P : Label → Label → NativeKrausPattern (addressedSUM (p := p) pre) K)
    (m n : Bool → Label → Matrix ((Env × Env) × U) U ℂ)
    (hm : ∀ j, ∑ l, (m j l)ᴴ * m j l = 1)
    (hn : ∀ j, ∑ l, (n j l)ᴴ * n j l = 1) :
    (∑ e : Sigma (chainLaterRecords P),
      (recordedRecoveryChain P m n e)ᴴ * recordedRecoveryChain P m n e) = 1 :=
  recordedOperator_complete
    (fun a : Rec => pairRecoveryOperator (m false a.1) (m true a.2.1) a.2.2.1 a.2.2.2)
    (fun a u => successorOperator (P a.1 a.2.1) (fun _ => n false) (fun _ => n true) u)
    (pairRecoveryOperator_complete _ _ (hm false) (hm true))
    (fun a => successorOperator_complete (P a.1 a.2.1) _ _ (fun _ => hn false) (fun _ => hn true))

omit [Fintype H] [Fintype T₀] [Fintype J] [Fintype V] in
/-- The first recovery's work slice remains in the retained reference
through the SUM and the outgoing physical recoveries. -/
theorem recordedRecoveryChain_apply
    (P : Label → Label → NativeKrausPattern (addressedSUM (p := p) pre) K)
    (m n : Bool → Label → Matrix ((Env × Env) × U) U ℂ)
    (a : Rec) (e : chainLaterRecords P a) (v : R × W → ℂ) (r : R) (y : W) :
    onPair (recordedRecoveryChain P m n ⟨a, e⟩) v (r, y) =
      appendPairRecovery (n false e.2.1) (n true e.2.2.1)
        (onPair ((P a.1 a.2.1).operator e.1) (applyLocalPair (m false a.1) (m true a.2.1) v))
        ((r, ((a.2.2.1, a.2.2.2), e.2.2.2.1, e.2.2.2.2)), y) := by
  rw [recordedRecoveryChain, onPair_mul, successorOperator_apply]
  rw [appendPairRecovery_slice (n false e.2.1) (n true e.2.2.1) _
    (a.2.2.1, a.2.2.2) e.2.2.2.1 e.2.2.2.2 (r, y), onPair_recordSlice]
  have h : onPair (pairRecoveryOperator
      (m false a.1) (m true a.2.1) a.2.2.1 a.2.2.2) v =
      (fun z : R × W => applyLocalPair (m false a.1) (m true a.2.1) v
        ((z.1, (a.2.2.1, a.2.2.2)), z.2)) := by
    funext ⟨u, w⟩
    exact pairRecoveryOperator_onPair _ _ _ _ _ u w
  rw [h]

omit [DecidableEq I] [Fintype I] in
/-- Contract the logical reference of a coefficient probe against an
arbitrary referenced input, without conjugating or measuring any data. -/
def contractLiveProbe (ψ : R × Q → ℂ) : (Q × W → ℂ) →ₗ[ℂ] (R × W → ℂ) where
  toFun f y := ∑ q : Q, ψ (y.1, q) * f (q, y.2)
  map_add' f g := by
    funext y
    simp only [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' c f := by
    funext y
    change (∑ q : Q, ψ (y.1, q) * (c * f (q, y.2))) =
      c * ∑ q : Q, ψ (y.1, q) * f (q, y.2)
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem contractLiveProbe_onPair (ψ : R × Q → ℂ) (M : Matrix W W ℂ)
    (f : Q × W → ℂ) :
    contractLiveProbe ψ (onPair M f) = onPair M (contractLiveProbe ψ f) := by
  funext y
  change (∑ q : Q, ψ (y.1, q) * ∑ z : W, M y.2 z * f (q, z)) =
    ∑ z : W, M y.2 z * ∑ q : Q, ψ (y.1, q) * f (q, z)
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

omit [DecidableEq I] [Fintype I] in
theorem contractLiveProbe_encoded (α : U) (hα : ∀ i, α i ≠ 0) (d : ℕ)
    (ψ : R × Q → ℂ) :
    contractLiveProbe ψ (encodedPair α hα d (identityProbe p)) = encodedPair α hα d ψ := by
  funext ⟨r, w⟩
  simp only [contractLiveProbe, encodedPair, polynomialPairKet, identityProbe, LinearMap.coe_mk,
    AddHom.coe_mk, mul_sum, ite_mul, one_mul, zero_mul]
  rw [sum_comm]
  simp only [mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]

/-- Every input, including a coherent external reference, inherits the
same coherent support certificate from the full coefficient probe. -/
theorem contractLiveProbe_mem {D : Finset I} {f : Q × W → ℂ}
    (α : U) (hα : ∀ i, α i ≠ 0) (d : ℕ) (ψ : R × Q → ℂ)
    (h : f ∈ pairSpan D (encodedPair α hα d (identityProbe p))) :
    contractLiveProbe ψ f ∈ pairSpan D (encodedPair α hα d ψ) := by
  change f ∈ (pairSpan D (encodedPair α hα d ψ)).comap (contractLiveProbe ψ)
  refine (Submodule.span_le.mpr ?_) h
  rintro _ ⟨P, hP, rfl⟩
  change contractLiveProbe ψ (onPair (QuditPauli.toMatrix P)
    (encodedPair α hα d (identityProbe p))) ∈ pairSpan D (encodedPair α hα d ψ)
  rw [contractLiveProbe_onPair, contractLiveProbe_encoded]
  exact generator_mem _ P hP

omit [DecidableEq I] [Fintype I] in
/-- Restores the actual incoming code amplitudes from the output-labelled
columns of `preSUMCode`; the inverse permutation belongs on the input. -/
theorem contractLiveProbe_preSUM (α : U) (hα : ∀ i, α i ≠ 0) (d : ℕ)
    (ψ : R × Q → ℂ) :
    contractLiveProbe ψ (fun y : Q × W => preSUMCode α hα d y.2 y.1) =
      encodedPair α hα d (fun y => ψ (y.1, (y.2.1, y.2.2 + y.2.1))) := by
  rw [preSUMCode_probe]
  funext ⟨r, w⟩
  simp only [contractLiveProbe, encodedPair, polynomialPairKet, identityProbe, LinearMap.coe_mk,
    AddHom.coe_mk, mul_sum, ite_mul, one_mul, zero_mul]
  rw [sum_comm]
  simp only [mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]

/-- A single rectangular response at the live cut acts correctly modulo
the certified support on arbitrary coherent inputs. There is no terminal
measurement, averaging, or normalization by a chosen record. -/
theorem liveSpan_onPair_preSUM {D : Finset I} (α : U) (hα : ∀ i, α i ≠ 0) (d : ℕ)
    (C : Matrix W W ℂ) (ψ : R × Q → ℂ)
    (h : (fun y : Q × W => (C * preSUMCode α hα d) y.2 y.1) ∈
      pairSpan D (encodedPair α hα d (identityProbe p))) :
    onPair C (encodedPair α hα d (fun y => ψ (y.1, (y.2.1, y.2.2 + y.2.1)))) ∈
      pairSpan D (encodedPair α hα d ψ) := by
  have he : (fun y : Q × W => (C * preSUMCode α hα d) y.2 y.1) =
      onPair C (fun y : Q × W => preSUMCode α hα d y.2 y.1) := rfl
  have hc := contractLiveProbe_mem α hα d ψ h
  rw [he, contractLiveProbe_onPair, contractLiveProbe_preSUM] at hc
  exact hc

/-- Use ordinary input labels at the interface seen by the next rectangle.
The ideal output ket carries the inverse SUM on its coefficient labels. -/
theorem liveSpan_onPair_logicalSUM {D : Finset I} (α : U) (hα : ∀ i, α i ≠ 0) (d : ℕ)
    (C : Matrix W W ℂ) (ψ : R × Q → ℂ)
    (h : (fun y : Q × W => (C * preSUMCode α hα d) y.2 y.1) ∈
      pairSpan D (encodedPair α hα d (identityProbe p))) :
    onPair C (encodedPair α hα d ψ) ∈ pairSpan D
      (encodedPair α hα d (fun y => ψ (y.1, (y.2.1, y.2.2 - y.2.1)))) := by
  simpa only [add_sub_cancel_right] using
    liveSpan_onPair_preSUM α hα d C (fun y => ψ (y.1, (y.2.1, y.2.2 - y.2.1))) h

set_option maxHeartbeats 2600000 in
-- Elaborates both physical recovery schedules and the conditional outcome family.
/-- Before measuring the output, each actual record of the two owned recovery
rounds and the conditional native SUM differs from the intended encoded
logical output by a coherent span of Paulis on the charged successor columns.
The probe shares a logical reference and retains all branch work indices. -/
theorem ownedRecoveryChain_liveSpan
    (clock : Clock ↪ A)
    (M : ∀ j, OwnedRecoveryInstrument (b j) A Ω H T₀ J V)
    (N : ∀ j, OwnedRecoveryInstrument (s j) A Ω H T₀ J V)
    (hM : ∀ j, (M j).MatchesDraw b (incomingEmbedding (pipePre clock)) j)
    (hN : ∀ j, (N j).MatchesDraw s (incomingEmbedding (pipePost clock)) j)
    (w₀ w₁ : Bool → I → (ZMod p)ˣ) (e z bX bZ uX uZ : Bool → U)
    (he : ∀ j, wordSupport (e j) ⊆ (b j).ditInput)
    (hz : ∀ j, wordSupport (z j) ⊆ (b j).phaseInput)
    (α : U) (hα : ∀ i, α i ≠ 0) {d : ℕ}
    (h₀X : ∀ j, ((2 * (b j).ditRadius + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist ((b j).ditCode : Set U))
    (h₀Z : ∀ j, ((2 * (b j).phaseRadius + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist ((b j).phaseCode : Set U))
    (h₁X : ∀ j, ((2 * (s j).ditRadius + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist ((s j).ditCode : Set U))
    (h₁Z : ∀ j, ((2 * (s j).phaseRadius + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist ((s j).phaseCode : Set U))
    (h₀C : ∀ j (y : ZMod p × U), polynomialLabelKet α hα d y.1 y.2 ≠ 0 →
      y.2 ∈ (b j).ditCode)
    (h₀F : ∀ j (y : ZMod p × U),
      wordAction (weightedFourierCircuit p (w₀ j)).op
        (fun a => polynomialLabelKet α hα d a.1 a.2) y ≠ 0 → y.2 ∈ (b j).phaseCode)
    (h₁C : ∀ j (y : ZMod p × U), polynomialLabelKet α hα d y.1 y.2 ≠ 0 →
      y.2 ∈ (s j).ditCode)
    (h₁F : ∀ j (y : ZMod p × U),
      wordAction (weightedFourierCircuit p (w₁ j)).op
        (fun a => polynomialLabelKet α hα d a.1 a.2) y ≠ 0 → y.2 ∈ (s j).phaseCode)
    (hn : pre.Nodup) (hall : ∀ i, i ∈ pre)
    (x : Finset A × Ω) (hx : ¬ PipeBad clock x.1)
    (P : Label → Label → NativeKrausPattern (addressedSUM (p := p) pre) K)
    (hP : ∀ j l k, (P j l).marked k = true ↔ sumEmbedding (pipePre clock) k ∈ x.1)
    (branch : Sigma (chainLaterRecords P)) :
    let m j := ownedSelectedFamily (M j) (w₀ j) (e j) (z j) (bX j) (bZ j) x
    let n j := ownedSelectedFamily (N j) (w₁ j) 0 0 (uX j) (uZ j) x
    (fun y : Q × W =>
      (recordedRecoveryChain P m n branch * preSUMCode α hα d) y.2 y.1) ∈
        pairSpan (successorColumns (pipePost clock) x.1)
          (encodedPair α hα d (identityProbe p)) := by
  intro m n
  let φ : Q × Q → ℂ := fun y => identityProbe p (y.1, (y.2.1, y.2.2 + y.2.1))
  let v : Q × W → ℂ := encodedPair α hα d φ
  have hφ : (fun y : Q × Q => φ (y.1, (y.2.1, y.2.2 - y.2.1))) = identityProbe p := by
    funext y
    simp [φ]
  have hpre : ¬ PairedBad (pipePre clock) (Fintype.card I) x.1 :=
    fun h => hx (Or.inl h)
  have hc₀ (j : Bool) (l : Label) :=
    ownedSelectedFamily_response (pipePre clock) j (M j) (hM j) (w₀ j) (e j) (z j)
      (bX j) (bZ j) (he j) (hz j) (h₀X j) (h₀Z j) (polynomialLabelKet α hα d)
      (h₀C j) (h₀F j) hpre l
  rcases branch with ⟨a, t⟩
  let w := applyLocalPair (m false a.1) (m true a.2.1) v
  have hw : RecordedPairSpan (successorColumns (pipePre clock) x.1) v w :=
    pairedSpan_of_ownedResponses α hα d (hc₀ false a.1) (hc₀ true a.2.1) φ
  have hs := pipeGood_encodedHandoff clock N hN w₁ uX uZ α hα d
    h₁X h₁Z h₁C h₁F hn hall φ hx hw (P a.1 a.2.1) (hP a.1 a.2.1)
    t.1 t.2.1 t.2.2.1
  rw [hφ] at hs
  have heq :
      (fun y : Q × W =>
        (recordedRecoveryChain P m n ⟨a, t⟩ * preSUMCode α hα d) y.2 y.1) =
      (fun y : Q × W => appendPairRecovery (n false t.2.1) (n true t.2.2.1)
        (onPair ((P a.1 a.2.1).operator t.1) w)
        ((y.1, ((a.2.2.1, a.2.2.2), t.2.2.2.1, t.2.2.2.2)), y.2)) := by
    funext ⟨r, raw⟩
    change onPair (recordedRecoveryChain P m n ⟨a, t⟩)
      (fun y : Q × W => preSUMCode α hα d y.2 y.1) (r, raw) = _
    rw [preSUMCode_probe α hα d, recordedRecoveryChain_apply]
  rw [heq]
  exact hs ((a.2.2.1, a.2.2.2), t.2.2.2.1, t.2.2.2.2)

set_option maxHeartbeats 2600000 in
-- Elaborates both physical recovery schedules and the conditional outcome family.
/-- One located draw runs both noisy recovery rounds, the conditional
native SUM and the actual terminal circuit. On passing the joint
support test the full report/reference instrument is exact. -/
theorem ownedRecoveryChainReadout_eq
    (clock : Clock ↪ A)
    (M : ∀ j, OwnedRecoveryInstrument (b j) A Ω H T₀ J V)
    (N : ∀ j, OwnedRecoveryInstrument (s j) A Ω H T₀ J V)
    (hM : ∀ j, (M j).MatchesDraw b (incomingEmbedding (pipePre clock)) j)
    (hN : ∀ j, (N j).MatchesDraw s (incomingEmbedding (pipePost clock)) j)
    (w₀ w₁ : Bool → I → (ZMod p)ˣ) (e z bX bZ uX uZ : Bool → U)
    (he : ∀ j, wordSupport (e j) ⊆ (b j).ditInput)
    (hz : ∀ j, wordSupport (z j) ⊆ (b j).phaseInput)
    (α : U) (hi : Function.Injective α) (hα : ∀ i, α i ≠ 0)
    {d : ℕ} (hd : d < Fintype.card I)
    (h₀X : ∀ j, ((2 * (b j).ditRadius + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist ((b j).ditCode : Set U))
    (h₀Z : ∀ j, ((2 * (b j).phaseRadius + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist ((b j).phaseCode : Set U))
    (h₁X : ∀ j, ((2 * (s j).ditRadius + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist ((s j).ditCode : Set U))
    (h₁Z : ∀ j, ((2 * (s j).phaseRadius + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist ((s j).phaseCode : Set U))
    (h₀C : ∀ j (y : ZMod p × U), polynomialLabelKet α hα d y.1 y.2 ≠ 0 →
      y.2 ∈ (b j).ditCode)
    (h₀F : ∀ j (y : ZMod p × U),
      wordAction (weightedFourierCircuit p (w₀ j)).op
        (fun a => polynomialLabelKet α hα d a.1 a.2) y ≠ 0 → y.2 ∈ (b j).phaseCode)
    (h₁C : ∀ j (y : ZMod p × U), polynomialLabelKet α hα d y.1 y.2 ≠ 0 →
      y.2 ∈ (s j).ditCode)
    (h₁F : ∀ j (y : ZMod p × U),
      wordAction (weightedFourierCircuit p (w₁ j)).op
        (fun a => polynomialLabelKet α hα d a.1 a.2) y ≠ 0 → y.2 ∈ (s j).phaseCode)
    (hn : pre.Nodup) (hall : ∀ i, i ∈ pre)
    (x : Finset A × Ω) (hx : ¬ PipeBad clock x.1)
    (P : Label → Label → NativeKrausPattern (addressedSUM (p := p) pre) K)
    (hP : ∀ j l k, (P j l).marked k = true ↔ sumEmbedding (pipePre clock) k ∈ x.1)
    {gs : List (Gate X)} {K' : Fin gs.length → Type} [∀ i, Fintype (K' i)]
    (B : NativeKrausPattern gs K') {D E : Finset I}
    (k : PairReportKernel (p := p) E)
    (hg : ∀ g ∈ gs, ReadoutCopyOutside (∅ : Finset I) g.op)
    (hf : ∀ u, faultPorts (B.steps u) ⊆ region D)
    (hcard : 2 * ((D ∪ successorColumns (pipePost clock) x.1) ∪ E).card ≤
      Fintype.card I - (d + 1))
    (ψ : R × Q → ℂ) (q : Q) :
    let m j := ownedSelectedFamily (M j) (w₀ j) (e j) (z j) (bX j) (bZ j) x
    let n j := ownedSelectedFamily (N j) (w₁ j) 0 0 (uX j) (uZ j) x
    let C a := recordedRecoveryChain P m n a
    decodedReferenceBlock α d k
      (applyReadoutResponse
        (fun (t : Sigma (chainLaterRecords P) × B.Outcome)
          raw v => (B.operator t.2 * (C t.1 * preSUMCode α hα d)) raw v)
        (fun y => ψ (y.1, (y.2.1, y.2.2 - y.2.1)))) q =
      idealOutput (fun r => ψ (r, (q.1, q.2 - q.1))) := by
  intro m n C
  have hc : ∑ a, (C a)ᴴ * C a = 1 :=
    recordedRecoveryChain_complete P m n
      (fun j => ownedSelectedFamily_complete (M j) (w₀ j) (e j) (z j) (bX j) (bZ j) x)
      (fun j => ownedSelectedFamily_complete (N j) (w₁ j) 0 0 (uX j) (uZ j) x)
  let F := preSUMCode α hα d
  have hCF : ∑ a, (C a * F)ᴴ * (C a * F) = 1 := by
    calc
      _ = Fᴴ * (∑ a, (C a)ᴴ * C a) * F := by
        rw [Matrix.mul_sum, Matrix.sum_mul]
        apply sum_congr rfl
        intro a _
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hc, Matrix.mul_one, preSUMCode_isometry α hi hα hd]
  apply nativeSuffix_of_recordedResponse B α hi hα hd k hg hf hcard _ hCF
  intro branch
  have heq :
      (fun y : Q × W => applyReadoutResponse (fun j => C j * F) (identityProbe p)
        ((y.1, branch), y.2)) =
      (fun y : Q × W => (C branch * F) y.2 y.1) := by
    funext ⟨r, raw⟩
    exact applyReadoutResponse_probe (fun j raw q => (C j * F) raw q) r branch raw
  rw [heq]
  exact ownedRecoveryChain_liveSpan clock M N hM hN w₀ w₁ e z bX bZ uX uZ he hz α hα
    h₀X h₀Z h₁X h₁Z h₀C h₀F h₁C h₁F hn hall x hx P hP branch

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary

end

/-!
## Next noisy SUM on a shared live recovery output

The new native SUM is selected by the actual retained prefix record.
The prefix operator is used once. Only fresh recovery histories enter the
suffix; its input support is the physical residual already present at the cut.
-/

section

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

end

/-!
## Native live recovery on signed reference states

At each retained prefix history the actual outcome-dependent physical SUM
and both noisy recoveries are one complete recorded instrument. Its new
records are kept when computing the reference-extended trace norm, and its
input is the already available live block, not a second run of the prefix.
-/

section

open scoped BigOperators Matrix Kronecker

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary

open RepeatedExtraction AddressedFaultSupport RecoveryFaultSets RecoveryLaneFault
open JointExtractionFault JointPhaseExtractionFault KrausRecordTraceNorm

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "U" => RepeatedExtraction.Word I p
local notation "W" => WordPair I p

variable {H T₀ J V R F : Type} [Fintype H] [Fintype T₀] [Fintype J] [Fintype V]
  [Finite R] [DecidableEq R]
  {order : List I} {K : SUMClock I p order → Type} [∀ j, Fintype (K j)]

local notation "Env" => OtherPorts I p
local notation "Label" => (H × T₀) × (J × V) × (Raw I p × Raw I p)

noncomputable local instance liveTraceEnv : Fintype Env := inferInstance

noncomputable local instance liveTraceEnvPair : Fintype (Env × Env) := inferInstance

noncomputable local instance liveTraceLabel : Fintype Label := inferInstance

/-- The matrix used in the trace-norm estimate is the same operation as
the native reference-sliced ket evolution, merely reindexed. -/
theorem referenced_mulVec_eq_onPair {n : ℕ} (e : Fin n ≃ R × W) (M : Matrix W W ℂ)
    (ψ : R × W → ℂ) :
    (referenced e e M) *ᵥ (ψ ∘ e) = (onPair M ψ) ∘ e := by
  let _ : Fintype R := Fintype.ofFinite R
  have hc : (ψ ∘ e) ∘ e.symm = ψ := by
    funext x
    simp
  rw [referenced, Matrix.submatrix_mulVec_equiv, hc, onPair_eq_tensor]

/-- A fixed prefix history selects an actual native SUM. Its fresh
outcome selects the two live recovery instruments. -/
theorem nativeSuccessor_outcomeTraceNorm_le {n : ℕ} (e : Fin n ≃ R × W)
    (P : NativeKrausPattern (addressedSUM (p := p) order) K)
    (M N : P.Outcome → Label → Matrix ((Env × Env) × U) U ℂ)
    (hM : ∀ a, ∑ j, (M a j)ᴴ * M a j = 1) (hN : ∀ a, ∑ j, (N a j)ᴴ * N a j = 1)
    (X : Matrix (Fin n) (Fin n) ℂ) (hX : X.IsHermitian) :
    ∑ t : P.Outcome × Label × Label × (Env × Env) × (Env × Env),
      traceNorm (referenced e e (successorOperator P M N t) * X *
        (referenced e e (successorOperator P M N t))ᴴ) ≤ traceNorm X :=
  referenced_sum_outcome_traceNorm_le
    (successorOperator P M N) (successorOperator_complete P M N hM hN) e e X hX

variable [Fintype F]

/-- At the input of the suffix, there is a separate Hermitian
quantum-reference block for each actual prefix history. Each block
undergoes one native continuation, with no reset of that history. -/
theorem nativeSuccessor_allPrefixTraceNorm_le {n : ℕ} (e : Fin n ≃ R × W)
    (P : F → NativeKrausPattern (addressedSUM (p := p) order) K)
    (N : Bool → Label → Matrix ((Env × Env) × U) U ℂ)
    (hN : ∀ j, ∑ l, (N j l)ᴴ * N j l = 1)
    (X : F → Matrix (Fin n) (Fin n) ℂ) (hX : ∀ a, (X a).IsHermitian) :
    (∑ a, ∑ t : (P a).Outcome × Label × Label × (Env × Env) × (Env × Env),
      let L := referenced e e (successorOperator (P a) (fun _ => N false) (fun _ => N true) t)
      traceNorm (L * X a * Lᴴ)) ≤ ∑ a, traceNorm (X a) :=
  sum_le_sum fun a _ => nativeSuccessor_outcomeTraceNorm_le e (P a) _ _
    (fun _ => hN false) (fun _ => hN true) (X a) (hX a)

/-- The same actual continuation is nonexpanding on differences
of reference states at every prefix, not just on a density input.
The two inputs must use the same prefix labels and physical families. -/
theorem nativeSuccessor_allPrefixTraceDistance_le {n : ℕ} (e : Fin n ≃ R × W)
    (P : F → NativeKrausPattern (addressedSUM (p := p) order) K)
    (N : Bool → Label → Matrix ((Env × Env) × U) U ℂ)
    (hN : ∀ j, ∑ l, (N j l)ᴴ * N j l = 1)
    (X Y : F → Matrix (Fin n) (Fin n) ℂ)
    (hX : ∀ a, (X a).IsHermitian) (hY : ∀ a, (Y a).IsHermitian) :
    (∑ a, ∑ t : (P a).Outcome × Label × Label × (Env × Env) × (Env × Env),
      let L := referenced e e (successorOperator (P a) (fun _ => N false) (fun _ => N true) t)
      traceNorm (L * X a * Lᴴ - L * Y a * Lᴴ)) ≤ ∑ a, traceNorm (X a - Y a) := by
  simpa only [Matrix.mul_sub, Matrix.sub_mul] using
    nativeSuccessor_allPrefixTraceNorm_le e P N hN (fun a => X a - Y a)
      (fun a => (hX a).sub (hY a))

/-- Viewed from before the prefix, multiply its actual Kraus factor
once and retain the whole dependent record. -/
theorem continuedLiveOperator_outcomeTraceNorm_le {n : ℕ} (e : Fin n ≃ R × W)
    (C : F → Matrix W W ℂ)
    (P : F → NativeKrausPattern (addressedSUM (p := p) order) K)
    (N : Bool → Label → Matrix ((Env × Env) × U) U ℂ)
    (hC : ∑ a, (C a)ᴴ * C a = 1) (hN : ∀ j, ∑ l, (N j l)ᴴ * N j l = 1)
    (X : Matrix (Fin n) (Fin n) ℂ) (hX : X.IsHermitian) :
    (∑ t : Σ a, (P a).Outcome × Label × Label × (Env × Env) × (Env × Env),
      let L := referenced e e (continuedLiveOperator C P N t.1 t.2)
      traceNorm (L * X * Lᴴ)) ≤ traceNorm X :=
  referenced_sum_outcome_traceNorm_le _
    (continuedLiveOperator_complete C P N hC hN) e e X hX

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary

end

/-!
## Comparing native recovery continuations on a retained record

Actual and comparison recoveries share a physical SUM and aligned raw
outcome labels. The amplitude Gram estimate has to be proved from the
chosen noise model; this module exposes it as a condition, not a conclusion.
-/

section

open scoped BigOperators Matrix ComplexOrder MatrixOrder

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary

open RepeatedExtraction AddressedFaultSupport RecoveryFaultSets RecoveryLaneFault
open JointExtractionFault JointPhaseExtractionFault KrausRecordTraceNorm

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "U" => RepeatedExtraction.Word I p
local notation "W" => WordPair I p

variable {H T₀ J V R F : Type} [Fintype H] [Fintype T₀] [Fintype J] [Fintype V]
  [Finite R] [DecidableEq R]
  {order : List I} {K : SUMClock I p order → Type} [∀ j, Fintype (K j)]

local notation "Env" => OtherPorts I p
local notation "Label" => (H × T₀) × (J × V) × (Raw I p × Raw I p)

noncomputable local instance liveDeviationEnv : Fintype Env := inferInstance

noncomputable local instance liveDeviationEnvPair : Fintype (Env × Env) := inferInstance

noncomputable local instance liveDeviationLabel : Fintype Label := inferInstance

/-- Compare the two native recovery pairs at one existing live prefix.
No classical outcome is erased or independently redrawn. -/
theorem nativeSuccessor_outcomeTraceNorm_deviation_le {n : ℕ} (e : Fin n ≃ R × W)
    (P : NativeKrausPattern (addressedSUM (p := p) order) K)
    (M N M₀ N₀ : P.Outcome → Label → Matrix ((Env × Env) × U) U ℂ)
    (hM : ∀ a, ∑ j, (M a j)ᴴ * M a j = 1) (hN : ∀ a, ∑ j, (N a j)ᴴ * N a j = 1)
    (hM₀ : ∀ a, ∑ j, (M₀ a j)ᴴ * M₀ a j = 1)
    (hN₀ : ∀ a, ∑ j, (N₀ a j)ᴴ * N₀ a j = 1)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hGram : (∑ t : P.Outcome × Label × Label × (Env × Env) × (Env × Env),
      (successorOperator P M N t - successorOperator P M₀ N₀ t)ᴴ *
        (successorOperator P M N t - successorOperator P M₀ N₀ t)) ≤
      ((δ ^ 2 : ℝ) : ℂ) • 1)
    (X : Matrix (Fin n) (Fin n) ℂ) (hX : X.IsHermitian) :
    (∑ t : P.Outcome × Label × Label × (Env × Env) × (Env × Env),
      let A := referenced e e (successorOperator P M N t)
      let B := referenced e e (successorOperator P M₀ N₀ t)
      traceNorm (A * X * Aᴴ - B * X * Bᴴ)) ≤ 2 * δ * traceNorm X :=
  referenced_sum_outcome_traceNorm_deviation_le _ _
    (successorOperator_complete P M N hM hN) (successorOperator_complete P M₀ N₀ hM₀ hN₀)
    hδ hGram e e X hX

variable [Fintype F]

/-- Retain the joint prefix history, allowing different amplitude budgets
on different histories. A rare prefix carries its own actual input weight. -/
theorem nativeSuccessor_allPrefixTraceNorm_deviation_le {n : ℕ} (e : Fin n ≃ R × W)
    (P : F → NativeKrausPattern (addressedSUM (p := p) order) K)
    (N N₀ : Bool → Label → Matrix ((Env × Env) × U) U ℂ)
    (hN : ∀ j, ∑ l, (N j l)ᴴ * N j l = 1) (hN₀ : ∀ j, ∑ l, (N₀ j l)ᴴ * N₀ j l = 1)
    (δ : F → ℝ) (hδ : ∀ a, 0 ≤ δ a)
    (hGram : ∀ a, (∑ t : (P a).Outcome × Label × Label × (Env × Env) × (Env × Env),
      let D := successorOperator (P a) (fun _ => N false) (fun _ => N true) t -
        successorOperator (P a) (fun _ => N₀ false) (fun _ => N₀ true) t
      Dᴴ * D) ≤ ((δ a ^ 2 : ℝ) : ℂ) • 1)
    (X : F → Matrix (Fin n) (Fin n) ℂ) (hX : ∀ a, (X a).IsHermitian) :
    (∑ a, ∑ t : (P a).Outcome × Label × Label × (Env × Env) × (Env × Env),
      let A := referenced e e (successorOperator (P a) (fun _ => N false) (fun _ => N true) t)
      let B := referenced e e (successorOperator (P a) (fun _ => N₀ false) (fun _ => N₀ true) t)
      traceNorm (A * X a * Aᴴ - B * X a * Bᴴ)) ≤ ∑ a, 2 * δ a * traceNorm (X a) :=
  sum_le_sum fun a _ => nativeSuccessor_outcomeTraceNorm_deviation_le e (P a) _ _ _ _
    (fun _ => hN false) (fun _ => hN true) (fun _ => hN₀ false) (fun _ => hN₀ true)
    (hδ a) (hGram a) (X a) (hX a)

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary

end

/-!
## Signed trace-norm error of the native classical reader

This compares two readers on the same true word and reference input.
Changing the quantum state *before* destructive measurement is a separate
physical deviation. The ideal reader decodes the observed true word with no
classical corruption, even when that word is outside the correction radius.
-/

section

open scoped BigOperators ComplexOrder MatrixOrder

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary

open TerminalReportNorm

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "U" => RepeatedExtraction.Word I p
local notation "W" => WordPair I p
local notation "Q" => (ZMod p × ZMod p)

noncomputable section

/-- The measured-word reference block before any classical corruptions,
including the trace over the retained recovery register. -/
def rawWordReference {R S D : Type} [Fintype S] (w : (R × S) × D → ℂ) (raw : D) :
    Matrix R R ℂ :=
  recoveryReduced (fun i s => w ((i, s), raw))

/-- The noiseless classical report kernel at the same native reader. -/
def cleanPairReport : PairReportKernel (p := p) (∅ : Finset I) where
  weight raw report := if raw = report then 1 else 0
  nonneg raw report := by split <;> norm_num
  complete raw := by
    classical
    rw [sum_eq_single raw]
    · simp
    · intro report _ h
      simp [Ne.symm h]
    · simp
  support raw report h j := by
    classical
    have he : raw = report := by
      by_contra hn
      simp [hn] at h
    subst report
    intro i hi
    simp [RecoveryFaultSets.wordSupport] at hi

/-- Rewrite the physical reader in terms of actual decoded bucket
probabilities and reference blocks, preserving absolute weights. -/
theorem decodedReferenceBlock_eq_bucket {R S : Type} [Fintype S]
    (α : U) (d : ℕ) {E : Finset I} (k : PairReportKernel (p := p) E)
    (w : (R × S) × W → ℂ) (q : Q) :
    decodedReferenceBlock α d k w q =
      ∑ raw, (bucket (reportedPairLabel α d) k.weight raw q : ℂ) • rawWordReference w raw := by
  classical
  ext i j
  simp only [decodedReferenceBlock, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    rawWordReference, recoveryReduced_apply, bucket, Complex.ofReal_sum, sum_mul, sum_filter]
  apply sum_congr rfl
  intro raw _
  apply sum_congr rfl
  intro report _
  split <;> simp_all

private theorem bucket_clean (label : W → Q) (w : W) (q : Q) :
    bucket label (cleanPairReport (I := I) (p := p)).weight w q =
      if label w = q then 1 else 0 := by
  classical
  unfold bucket
  rw [sum_eq_single w]
  · simp [cleanPairReport]
  · intro r _ h
    simp [cleanPairReport, Ne.symm h]
  · simp

private theorem word_delta_traceNorm {n : ℕ} (a : Matrix (Fin n) (Fin n) ℂ)
    (α : U) (d : ℕ) {E : Finset I} (k : PairReportKernel (p := p) E) (raw : W) :
    ∑ q, traceNorm
      (((bucket (reportedPairLabel α d) k.weight raw q -
        bucket (reportedPairLabel α d) (cleanPairReport (I := I) (p := p)).weight raw q : ℝ) : ℂ) •
        a) =
      (2 * wrongMass (reportedPairLabel α d) (reportedPairLabel α d) k.weight raw) *
        traceNorm a := by
  simp_rw [bucket_clean, traceNorm_smul, Complex.norm_real, Real.norm_eq_abs]
  rw [← sum_mul, sum_abs_signed _ _ k.nonneg k.complete]

/-- End-to-end variation in the *actual* native reader from changing
only its classical report kernel. The coefficient is charged to
the unnormalized reference mass for that same true word. -/
theorem decodedReferenceBlock_reader_traceNorm {n : ℕ} {S : Type} [Fintype S]
    (α : U) (d : ℕ) {E : Finset I} (k : PairReportKernel (p := p) E)
    (w : (Fin n × S) × W → ℂ) :
    ∑ q, traceNorm (decodedReferenceBlock α d k w q -
        decodedReferenceBlock α d (cleanPairReport (I := I) (p := p)) w q) ≤
      ∑ raw, (2 * wrongMass (reportedPairLabel α d) (reportedPairLabel α d) k.weight raw) *
        traceNorm (rawWordReference w raw) := by
  classical
  simp_rw [decodedReferenceBlock_eq_bucket, ← sum_sub_distrib, ← sub_smul, ← Complex.ofReal_sub]
  exact (sum_le_sum fun _ _ => traceNorm_sum_le _).trans_eq
    (sum_comm.trans (sum_congr rfl fun raw _ => word_delta_traceNorm _ α d k raw))

theorem rawWordReference_posSemidef {n : ℕ} {S D : Type} [Fintype S]
    (w : (Fin n × S) × D → ℂ) (raw : D) : (rawWordReference w raw).PosSemidef :=
  recoveryReduced_posSemidef _

/-- The trace-norm mass of every true word is its positive Born mass.
The reference block is not renormalized after measurement. -/
theorem rawWordReference_traceNorm {n : ℕ} {S D : Type} [Fintype S]
    (w : (Fin n × S) × D → ℂ) (raw : D) :
    traceNorm (rawWordReference w raw) =
      (∑ i, ∑ s, w ((i, s), raw) * star (w ((i, s), raw))).re := by
  rw [recoveryTraceNorm_of_posSemidef _ (rawWordReference_posSemidef w raw)]
  simp only [rawWordReference, recoveryReduced_trace, mul_comm]

/-- Uniform probability cap for a classical terminal slot. In particular,
on a unit-mass native input the unhalved bound is twice the cap. -/
theorem decodedReferenceBlock_reader_traceNorm_le {n : ℕ} {S : Type} [Fintype S]
    (α : U) (d : ℕ) {E : Finset I} (k : PairReportKernel (p := p) E)
    (w : (Fin n × S) × W → ℂ) {ε : ℝ}
    (hε : ∀ raw, wrongMass (reportedPairLabel α d) (reportedPairLabel α d) k.weight raw ≤ ε)
    (hw : (∑ raw, (∑ i, ∑ s, w ((i, s), raw) * star (w ((i, s), raw))).re) = 1) :
    ∑ q, traceNorm (decodedReferenceBlock α d k w q -
        decodedReferenceBlock α d (cleanPairReport (I := I) (p := p)) w q) ≤ 2 * ε := by
  refine (decodedReferenceBlock_reader_traceNorm α d k w).trans ?_
  calc
    _ ≤ ∑ raw, (2 * ε) * traceNorm (rawWordReference w raw) :=
      sum_le_sum fun raw _ => mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hε raw) (by norm_num)) (traceNorm_nonneg _)
    _ = _ := by
      rw [← mul_sum]
      simp_rw [rawWordReference_traceNorm]
      rw [hw, mul_one]

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary

end
