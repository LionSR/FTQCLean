/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Paired.NativePipelineReadout

/-!
# Two owned recovery rounds with native terminal readout

The first pair of recovery reports may control the scheduled native SUM
instrument. Every completion retains both rounds' work indices.
-/

open Matrix Finset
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
