/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Paired.NoisyHandoff

/-!
# Draw-dependent budgets for an outgoing noisy recovery

The X correction sees the incoming support and the first extraction.
The Z correction sees the phase input and the first three sets of fault
locations. Neither test needs to pad the incoming support to every
location it could have had on other draws.
-/

open Matrix Finset
open scoped Matrix BigOperators
namespace FTQCLean.AharonovBenOr

open RepeatedExtraction AddressedFaultSupport QuantumCircuit RecoveryFaultSets
open RecoveryLaneFault JointExtractionFault JointPhaseExtractionFault

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "U" => RepeatedExtraction.Word I p

namespace RecoveryFaultSets.RecoveryMasks

/-- Sufficient budgets before the two native selectors. These tests use
unions, so hitting the same physical coordinate twice is not charged twice. -/
structure InputFits (m : RecoveryMasks I) (D : Finset I) (qX qZ : ℕ) : Prop where
  dit : (D ∪ m.ditExtract).card ≤ qX
  phase : (D ∪ m.beforePhaseTail).card ≤ qZ

theorem InputFits.ditBudget {m : RecoveryMasks I} {D : Finset I} {qX qZ : ℕ}
    (h : m.InputFits D qX qZ) {e : U} (he : wordSupport e ⊆ D) :
    phaseBudget m.ditExtract e ≤ qX := by
  rw [phaseBudget_eq_card_union]
  exact (card_le_card (union_subset_union he Subset.rfl)).trans h.dit

theorem InputFits.phaseBudget_le {m : RecoveryMasks I} {D : Finset I} {qX qZ : ℕ}
    (h : m.InputFits D qX qZ) {z : U} (hz : wordSupport z ⊆ D) :
    phaseBudget m.beforePhaseTail z ≤ qZ := by
  rw [phaseBudget_eq_card_union]
  exact (card_le_card (union_subset_union hz Subset.rfl)).trans h.phase

omit [Fintype I] in
theorem InputFits.of_subset {m n : RecoveryMasks I} {D E : Finset I} {qX qZ : ℕ}
    (h : n.InputFits E qX qZ) (hD : D ⊆ E)
    (hX : m.ditExtract ⊆ n.ditExtract) (hZ : m.beforePhaseTail ⊆ n.beforePhaseTail) :
    m.InputFits D qX qZ :=
  ⟨(card_le_card (union_subset_union hD hX)).trans h.dit,
    (card_le_card (union_subset_union hD hZ)).trans h.phase⟩

end RecoveryFaultSets.RecoveryMasks

namespace TwoBlockSumBoundary

noncomputable section

local notation "W" => WordPair I p
local notation "Env" => OtherPorts I p

noncomputable local instance fittedPairEnvFintype : Fintype Env := inferInstance
noncomputable local instance fittedPairDoubleEnvFintype : Fintype (Env × Env) := inferInstance

variable {A Ω H T J V R F : Type}
  [Fintype H] [Fintype T] [Fintype J] [Fintype V]
  {s : Bool → OwnedRecovery.NativeSchedule I p}

local notation "Label" => (H × T) × (J × V) × (Raw I p × Raw I p)

section NativeBudget

variable [DecidableEq A]

/-- The four chosen histories agree with the draw independently of the
classical Kraus labels. -/
theorem fitted_historyMasks_eq {post : List I} (clock : PairedClock s post ↪ A) (j : Bool)
    (M : OwnedRecoveryInstrument (s j) A Ω H T J V)
    (hM : M.MatchesDraw s (incomingEmbedding clock) j) (x : Finset A × Ω) (k : Label) :
    historyMasks (M.ditExtract x k.1.1) (M.ditTail x k.1.2)
      (M.phaseExtract x k.1 k.2.1.1) (M.phaseTail x k.1 k.2.1.2) =
      incomingMasks clock j x.1 :=
  hM x k.1 k.2.1

/-- Certify the same rectangular physical operator for an incoming support
which is selected by this draw, without using the static input masks. -/
theorem ownedSelectedFamily_response_of_inputFits {Q : Type} {post : List I}
    (clock : PairedClock s post ↪ A) (j : Bool)
    (M : OwnedRecoveryInstrument (s j) A Ω H T J V)
    (hM : M.MatchesDraw s (incomingEmbedding clock) j)
    (weights : I → (ZMod p)ˣ) (e z bX bZ : U) {D : Finset I}
    (he : wordSupport e ⊆ D) (hz : wordSupport z ⊆ D)
    (hdX : ((2 * (s j).ditRadius + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist ((s j).ditCode : Set U))
    (hdZ : ((2 * (s j).phaseRadius + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist ((s j).phaseCode : Set U))
    (C : Q → U → ℂ) (hC : ∀ y : Q × U, C y.1 y.2 ≠ 0 → y.2 ∈ (s j).ditCode)
    (hFourier : ∀ y : Q × U,
      wordAction (weightedFourierCircuit p weights).op (fun x => C x.1 x.2) y ≠ 0 →
        y.2 ∈ (s j).phaseCode)
    (x : Finset A × Ω) (k : Label)
    (hx : (incomingMasks clock j x.1).InputFits D (s j).ditRadius (s j).phaseRadius) :
    let E := (incomingMasks clock j x.1).terminal
    Nonempty (LocalResponse Q (Env × Env) (SupportedLabels (p := p) E) E C
      (ownedSelectedFamily M weights e z bX bZ x k)) := by
  intro E
  let HX := M.ditExtract x k.1.1
  let TX := M.ditTail x k.1.2
  let HZ := M.phaseExtract x k.1 k.2.1.1
  let TZ := M.phaseTail x k.1 k.2.1.2
  have hh : historyMasks HX TX HZ TZ = incomingMasks clock j x.1 :=
    fitted_historyMasks_eq clock j M hM x k
  have hx' : (historyMasks HX TX HZ TZ).InputFits D (s j).ditRadius (s j).phaseRadius := by
    rwa [hh]
  have hE : (historyMasks HX TX HZ TZ).terminal = E := congrArg RecoveryMasks.terminal hh
  rw [← hE]
  exact selectedRecovery_localResponse HX TX HZ TZ weights e z bX bZ k.2.2.1 k.2.2.2
    (hx'.ditBudget he) hdX (hx'.phaseBudget_le hz) hdZ C hC hFourier

set_option maxHeartbeats 800000 in
-- Instantiate both code frames and their selected physical histories.
/-- Propagate the native recovery through all prior coherent fault
paths. Only the draw-dependent early support unions are premises. -/
theorem appendOwnedRecovery_recordedSpan_of_inputFits
    {post : List I} (clock : PairedClock s post ↪ A)
    (M : ∀ j, OwnedRecoveryInstrument (s j) A Ω H T J V)
    (hM : ∀ j, (M j).MatchesDraw s (incomingEmbedding clock) j)
    (weights : Bool → I → (ZMod p)ˣ) (bX bZ : Bool → U)
    (α : U) (hα₀ : ∀ i, α i ≠ 0) (degree : ℕ)
    (hdX : ∀ j, ((2 * (s j).ditRadius + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist ((s j).ditCode : Set U))
    (hdZ : ∀ j, ((2 * (s j).phaseRadius + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist ((s j).phaseCode : Set U))
    (hC : ∀ j (y : ZMod p × U), polynomialLabelKet α hα₀ degree y.1 y.2 ≠ 0 →
      y.2 ∈ (s j).ditCode)
    (hFourier : ∀ j (y : ZMod p × U),
      wordAction (weightedFourierCircuit p (weights j)).op
        (fun a => polynomialLabelKet α hα₀ degree a.1 a.2) y ≠ 0 →
      y.2 ∈ (s j).phaseCode)
    (ψ : R × (ZMod p × ZMod p) → ℂ) {u : (R × F) × W → ℂ}
    {D : Finset I} (hu : RecordedPairSpan D (encodedPair α hα₀ degree ψ) u)
    (x : Finset A × Ω) (k l : Label)
    (hx : ∀ j, (incomingMasks clock j x.1).InputFits D (s j).ditRadius (s j).phaseRadius) :
    RecordedPairSpan ((incomingMasks clock false x.1).terminal ∪
        (incomingMasks clock true x.1).terminal) (encodedPair α hα₀ degree ψ)
      (appendPairRecovery
        (ownedSelectedFamily (M false) (weights false) 0 0 (bX false) (bZ false) x k)
        (ownedSelectedFamily (M true) (weights true) 0 0 (bX true) (bZ true) x l) u) := by
  apply appendPairRecovery_recordedSpan _ _ hu
  apply applyLocalPair_spanGenerator
  intro a z b t ha hz hb ht
  rw [ownedSelectedFamily_mul_weyl, ownedSelectedFamily_mul_weyl]
  have hleft := ownedSelectedFamily_response_of_inputFits clock false (M false) (hM false)
    (weights false) a z (bX false) (bZ false) ha hz (hdX false) (hdZ false)
    (polynomialLabelKet α hα₀ degree) (hC false) (hFourier false) x k (hx false)
  have hright := ownedSelectedFamily_response_of_inputFits clock true (M true) (hM true)
    (weights true) b t (bX true) (bZ true) hb ht (hdX true) (hdZ true)
    (polynomialLabelKet α hα₀ degree) (hC true) (hFourier true) x l (hx true)
  exact pairedSpan_of_ownedResponses α hα₀ degree hleft hright ψ

end NativeBudget

section Pipeline

variable {b : Bool → OwnedRecovery.NativeSchedule I p}
  {pre post : List I}

local notation "Clock" => (PairedClock b pre ⊕ PairedClock s post)

def pipePre (clock : Clock ↪ A) : PairedClock b pre ↪ A :=
  ⟨fun l => clock (Sum.inl l), fun _ _ h => Sum.inl.inj (clock.injective h)⟩

def pipePost (clock : Clock ↪ A) : PairedClock s post ↪ A :=
  ⟨fun l => clock (Sum.inr l), fun _ _ h => Sum.inr.inj (clock.injective h)⟩

/-- Distinct times are not identified even if the corresponding fault
footprints strike the same data column. -/
theorem pipePre_ne_pipePost (clock : Clock ↪ A)
    (u : PairedClock b pre) (v : PairedClock s post) :
    pipePre clock u ≠ pipePost clock v := by
  intro h
  have hh : Sum.inl u = Sum.inr v := clock.injective h
  cases hh

variable [DecidableEq A]

/-- Failure belongs to one draw on the combined clock. At the second
round one charges the earlier residual together with each relevant
early mask, not a product of two marginal failure events. -/
def PipeBad (clock : Clock ↪ A) (f : Finset A) : Prop :=
  PairedBad (pipePre clock) (Fintype.card I) f ∨
    ¬ ∀ j, (incomingMasks (pipePost clock) j f).InputFits
      (pairedResidual (pipePre clock) f) (s j).ditRadius (s j).phaseRadius

theorem pipeBad_mono (clock : Clock ↪ A) {f g : Finset A} (h : f ⊆ g) :
    PipeBad clock f → PipeBad clock g := by
  rintro (hf | hf)
  · exact Or.inl (pairedBad_mono _ _ h hf)
  · apply Or.inr
    intro hg
    apply hf
    intro j
    let after := pipePost clock
    obtain ⟨hX, hT, hZ, _⟩ :=
      RecoveryMasks.ofOccurrences_mono ((pairedIncoming after).footprint j)
        ((pairedIncoming after).draw_mono j h)
    exact (hg j).of_subset (pairedResidual_mono _ h) hX
      (union_subset_union (union_subset_union hX hT) hZ)

theorem pipeGood_inputFits (clock : Clock ↪ A) {f : Finset A} (h : ¬ PipeBad clock f) :
    ∀ j, (incomingMasks (pipePost clock) j f).InputFits
      (pairedResidual (pipePre clock) f) (s j).ditRadius (s j).phaseRadius := by
  classical
  exact not_not.mp fun hn => h (Or.inr hn)

set_option maxHeartbeats 800000 in
-- Simultaneous elaboration of the two owned schedule embeddings.
/-- A single passing original draw certifies the native SUM and
its next noisy correction. The incoming pair may already be coherent
over arbitrarily many retained records. -/
theorem pipeGood_encodedHandoff [Finite R] (clock : Clock ↪ A)
    (M : ∀ j, OwnedRecoveryInstrument (s j) A Ω H T J V)
    (hM : ∀ j, (M j).MatchesDraw s (incomingEmbedding (pipePost clock)) j)
    (weights : Bool → I → (ZMod p)ˣ) (bX bZ : Bool → U)
    (α : U) (hα₀ : ∀ i, α i ≠ 0) (degree : ℕ)
    (hdX : ∀ j, ((2 * (s j).ditRadius + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist ((s j).ditCode : Set U))
    (hdZ : ∀ j, ((2 * (s j).phaseRadius + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist ((s j).phaseCode : Set U))
    (hC : ∀ j (y : ZMod p × U), polynomialLabelKet α hα₀ degree y.1 y.2 ≠ 0 →
      y.2 ∈ (s j).ditCode)
    (hFourier : ∀ j (y : ZMod p × U),
      wordAction (weightedFourierCircuit p (weights j)).op
        (fun a => polynomialLabelKet α hα₀ degree a.1 a.2) y ≠ 0 →
      y.2 ∈ (s j).phaseCode)
    (hn : pre.Nodup) (hall : ∀ i, i ∈ pre)
    (ψ : R × (ZMod p × ZMod p) → ℂ) {u : (R × F) × W → ℂ}
    {x : Finset A × Ω} (hx : ¬ PipeBad clock x.1)
    (hu : RecordedPairSpan ((incomingMasks (pipePre clock) false x.1).terminal ∪
        (incomingMasks (pipePre clock) true x.1).terminal) (encodedPair α hα₀ degree ψ) u)
    {K : SUMClock I p pre → Type} [∀ i, Fintype (K i)]
    (P : FTQCLean.AharonovBenOr.NativeKrausPattern (addressedSUM (p := p) pre) K)
    (hP : ∀ i, P.marked i = true ↔ sumEmbedding (pipePre clock) i ∈ x.1)
    (a : P.Outcome) (k l : Label) :
    RecordedPairSpan ((incomingMasks (pipePost clock) false x.1).terminal ∪
        (incomingMasks (pipePost clock) true x.1).terminal)
      (encodedPair α hα₀ degree (fun y => ψ (y.1, (y.2.1, y.2.2 - y.2.1))))
      (appendPairRecovery
        (ownedSelectedFamily (M false) (weights false) 0 0 (bX false) (bZ false) x k)
        (ownedSelectedFamily (M true) (weights true) 0 0 (bX true) (bZ true) x l)
        (onPair (P.operator a) u)) := by
  have h := nativeSUM_recordedSpan P _ (encodedPair α hα₀ degree ψ) hu a
  rw [native_columns_from_pairedClock (pipePre clock) x.1 P hP,
    sum_encodedPair pre hn hall α hα₀ degree ψ] at h
  exact appendOwnedRecovery_recordedSpan_of_inputFits (pipePost clock) M hM weights bX bZ
    α hα₀ degree hdX hdZ hC hFourier _ h x k l (pipeGood_inputFits clock hx)

variable [Fintype A]

/-- Minimal failing physical patterns, with no side-record multiplicity. -/
def pipeWitnesses (clock : Clock ↪ A) : Finset (Finset A) := by
  classical
  exact Finset.univ.filter fun f => PipeBad clock f ∧
    ∀ g ∈ f.powerset.erase f, ¬ PipeBad clock g

theorem pipeBad_iff_witness (clock : Clock ↪ A) (f : Finset A) :
    PipeBad clock f ↔ ∃ g ∈ pipeWitnesses clock, g ⊆ f := by
  classical
  constructor
  · revert f
    intro f
    refine Finset.strongInductionOn f ?_
    intro g ih hg
    by_cases hw : g ∈ pipeWitnesses clock
    · exact ⟨g, hw, Subset.rfl⟩
    · have hnot : ¬ ∀ j ∈ g.powerset.erase g, ¬ PipeBad clock j := by
        intro hh
        exact hw (mem_filter.mpr ⟨mem_univ _, hg, hh⟩)
      simp only [not_forall, not_not] at hnot
      obtain ⟨j, hj, hjb⟩ := hnot
      obtain ⟨hne, hjg⟩ := mem_erase.mp hj
      have hsub := mem_powerset.mp hjg
      obtain ⟨k, hk, hkj⟩ := ih j (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩) hjb
      exact ⟨k, hk, hkj.trans hsub⟩
  · rintro ⟨g, hg, hgf⟩
    exact pipeBad_mono clock hgf (mem_filter.mp hg).2.1

theorem pipeBadMass_le {O : Type} [Fintype O] (a : FTQCLean.FaultRecordLaw A O)
    (clock : Clock ↪ A) :
    a.jointEventMass (fun f _ => PipeBad clock f) ≤ a.budget (pipeWitnesses clock) := by
  classical
  refine (a.jointEventMass_le_marginal _ (PipeBad clock) (fun _ _ _ h => h)).trans ?_
  exact a.stochastic.sum_le_sum_of_exists_subset _ _
    (fun f h => (pipeBad_iff_witness clock f).mp h)

/-- If the concrete schedule rules out failure before the d-th marked
occurrence, the witness estimate starts at degree d. No such schedule
claim is assumed as a theorem of this module. -/
theorem pipeBadMass_le_card_mul_pow {O : Type} [Fintype O] (a : FTQCLean.FaultRecordLaw A O)
    (clock : Clock ↪ A) (d : ℕ) (η : ℝ) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hr : ∀ l, a.rates l ≤ η) (hsafe : ∀ f : Finset A, f.card < d → ¬ PipeBad clock f) :
    a.jointEventMass (fun f _ => PipeBad clock f) ≤ (pipeWitnesses clock).card * η ^ d := by
  apply (pipeBadMass_le a clock).trans
  classical
  calc
    _ ≤ ∑ _w ∈ pipeWitnesses clock, η ^ d := by
      apply Finset.sum_le_sum
      intro w hw
      have hd : d ≤ w.card := by
        by_contra! h
        exact hsafe w h (mem_filter.mp hw).2.1
      calc
        _ ≤ η ^ w.card := by
          rw [← Finset.prod_const]
          exact Finset.prod_le_prod₀ (fun l _ => a.stochastic.rate_nonneg l) (fun l _ => hr l)
        _ ≤ η ^ d := by
          rw [show w.card = d + (w.card - d) by omega, pow_add]
          exact mul_le_of_le_one_right (pow_nonneg hη _) (pow_le_one₀ hη hη1)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

end Pipeline

section CompletePipe

variable {b : Bool → OwnedRecovery.NativeSchedule I p}

set_option maxHeartbeats 800000 in
-- Dependent SUM branches each carry two sets of native reporting alphabets.
/-- On every original draw (passing or failing), sum the actual input
instruments, noisy SUM, and actual outgoing instruments as one complete
family. No conditioning or product of separate fault patterns enters. -/
theorem pipeOwned_complete [Fintype R]
    {order : List I} {K : SUMClock I p order → Type} [∀ i, Fintype (K i)]
    (M : ∀ j, OwnedRecoveryInstrument (b j) A Ω H T J V)
    (N : ∀ j, OwnedRecoveryInstrument (s j) A Ω H T J V)
    (c d : Bool → I → (ZMod p)ˣ) (e z bX bZ uX uZ : Bool → U)
    (x : Finset A × Ω)
    (P : Label → Label →
      FTQCLean.AharonovBenOr.NativeKrausPattern (addressedSUM (p := p) order) K)
    (v w : R × W → ℂ) :
    let M' j : Label → _ := ownedSelectedFamily (M j) (c j) (e j) (z j) (bX j) (bZ j) x
    let N' j : Label → _ := ownedSelectedFamily (N j) (d j) 0 0 (uX j) (uZ j) x
    let out j l (a : (P j l).Outcome) k t (q : R × W → ℂ) :=
      appendPairRecovery (N' false k) (N' true t)
        (onPair ((P j l).operator a) (applyLocalPair (M' false j) (M' true l) q))
    (∑ j, ∑ l, ∑ a, ∑ k, ∑ t, jointPair (out j l a k t v) (out j l a k t w)) =
      jointPair v w := by
  intro M' N' out
  have hh (j l : Label) :
      (∑ a, ∑ k, ∑ t, jointPair (out j l a k t v) (out j l a k t w)) =
        jointPair (applyLocalPair (M' false j) (M' true l) v)
          (applyLocalPair (M' false j) (M' true l) w) :=
    appendOwnedRecovery_afterSUM_complete (P j l) N d uX uZ x _ _
  simp_rw [hh]
  exact sum_localPair_jointPair (M' false) (M' true)
    (ownedSelectedFamily_complete (M false) (c false) (e false) (z false) (bX false) (bZ false) x)
    (ownedSelectedFamily_complete (M true) (c true) (e true) (z true) (bX true) (bZ true) x) v w

end CompletePipe

end

end TwoBlockSumBoundary

end FTQCLean.AharonovBenOr
