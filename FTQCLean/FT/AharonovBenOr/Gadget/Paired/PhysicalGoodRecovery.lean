/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Paired.PhysicalPatternMass

/-!
# Logical output of a stochastic good recovery event

A good event is decided by original physical occurrences, not by raw
measurement outcomes. Every internal Kraus label and both final
reports are kept in the event sum. Supplied clean resources and a
terminal clean recovery pair remain explicit assumptions.
-/

open Matrix QuantumCircuit
open scoped Matrix BigOperators

namespace FTQCLean.AharonovBenOr.RecoveryFaultSets

open FeedbackGate
open AddressedFaultSupport JointExtractionFault JointPhaseExtractionFault
open RecoveryFaultLocations RecoveryLaneFault

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "W" => Word I p
local notation "Env" => OtherPorts I p
local notation "Record" => Raw I p
local notation "Ports" => PrivateReports.Site I p

noncomputable local instance goodEnvFintype : Fintype Env := inferInstance

/-- The four masks refer to the extraction and the tail of each half.
Do not collapse them to a gate count: one gate may touch multiple ports. -/
structure RecoveryMasks (I : Type) where
  ditExtract : Finset I
  ditTail : Finset I
  phaseExtract : Finset I
  phaseTail : Finset I

namespace RecoveryMasks

/-- The mask before the second half's private tail. -/
def beforePhaseTail (m : RecoveryMasks I) : Finset I :=
  (m.ditExtract ∪ m.ditTail) ∪ m.phaseExtract

def terminal (m : RecoveryMasks I) : Finset I :=
  m.beforePhaseTail ∪ m.phaseTail

/-- All three physical budget tests, including nonzero input errors. -/
structure Good (m : RecoveryMasks I) (e z : W) (qX qZ : ℕ) : Prop where
  dit : phaseBudget m.ditExtract e ≤ qX
  phase : phaseBudget m.beforePhaseTail z ≤ qZ
  terminalDit : m.terminal.card ≤ qX
  terminalPhase : m.terminal.card ≤ qZ

/-- The good predicate can be checked on label-independent
overestimates of the physical masks. -/
theorem Good.of_subset {m n : RecoveryMasks I} {e z : W} {qX qZ : ℕ}
    (h : n.Good e z qX qZ) (hX : m.ditExtract ⊆ n.ditExtract)
    (hT : m.ditTail ⊆ n.ditTail) (hZ : m.phaseExtract ⊆ n.phaseExtract)
    (hU : m.phaseTail ⊆ n.phaseTail) : m.Good e z qX qZ := by
  have hp : m.beforePhaseTail ⊆ n.beforePhaseTail :=
    Finset.union_subset_union (Finset.union_subset_union hX hT) hZ
  have ht : m.terminal ⊆ n.terminal := Finset.union_subset_union hp hU
  refine ⟨?_, ?_, (Finset.card_le_card ht).trans h.terminalDit,
    (Finset.card_le_card ht).trans h.terminalPhase⟩
  · have hh := h.dit
    rw [phaseBudget_eq_card_union] at hh ⊢
    exact (Finset.card_le_card (Finset.union_subset_union (Finset.Subset.rfl) hX)).trans hh
  · have hh := h.phase
    rw [phaseBudget_eq_card_union] at hh ⊢
    exact (Finset.card_le_card (Finset.union_subset_union (Finset.Subset.rfl) hp)).trans hh

/-- With zero incoming errors both earlier tests can be
discharged by the terminal union radii. -/
theorem good_zero_iff (m : RecoveryMasks I) (qX qZ : ℕ) :
    m.Good (0 : W) 0 qX qZ ↔ m.terminal.card ≤ min qX qZ := by
  constructor
  · intro h
    exact le_min h.terminalDit h.terminalPhase
  · intro h
    have hX := h.trans (min_le_left qX qZ)
    have hZ := h.trans (min_le_right qX qZ)
    have h0 : wordSupport (0 : W) = ∅ := by ext i; simp [wordSupport]
    have hdit : m.ditExtract ⊆ m.terminal :=
      Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)
    have hphase : m.beforePhaseTail ⊆ m.terminal := Finset.subset_union_left
    refine ⟨?_, ?_, hX, hZ⟩
    · simpa only [phaseBudget_eq_card_union, h0, Finset.empty_union] using
        (Finset.card_le_card hdit).trans hX
    · simpa only [phaseBudget_eq_card_union, h0, Finset.empty_union] using
        (Finset.card_le_card hphase).trans hZ

end RecoveryMasks

/-- The exact chronology-backed mask associated to one executed
selection of the four physical Kraus families. -/
def historyMasks {B C : LinearCode (ZMod p) I} {qX qZ : ℕ} {sX sZ : Schedule I}
    {waitsX waitsZ : List Ports} (HX : ExtractionHistory sX p)
    (TX : TailHistory B qX sX.order waitsX)
    (HZ : ExtractionHistory sZ p) (TZ : TailHistory C qZ sZ.order waitsZ) : RecoveryMasks I :=
  ⟨HX.coordinates, TX.coordinates, HZ.coordinates, TZ.coordinates⟩

/-- Extraction coordinates of an actual native pattern do not
depend on the selected internal Kraus label. -/
theorem nativeExtraction_coordinates_eq {s : Schedule I}
    {K : Fin (RepeatedExtraction.addressedExtraction (p := p) s.visits).length → Type}
    [∀ i, Fintype (K i)]
    (P : FTQCLean.AharonovBenOr.NativeKrausPattern
      (RepeatedExtraction.addressedExtraction (p := p) s.visits) K)
    (u v : P.Outcome) :
    (NativeKrausPattern.extractionHistory P u).coordinates =
      (NativeKrausPattern.extractionHistory P v).coordinates := by
  have h : faultPorts (P.steps u) = faultPorts (P.steps v) := by
    ext t
    rw [P.steps_faultPorts, P.steps_faultPorts]
  change (faultPorts (P.steps u)).image Prod.snd = (faultPorts (P.steps v)).image Prod.snd
  rw [h]

/-- In a tail, lanes are the first rather than the second port
coordinate; all wait locations are retained in the executed list. -/
theorem nativeTail_coordinates_eq {C : LinearCode (ZMod p) I} {q : ℕ}
    {order : List I} {waits : List Ports}
    {K : Fin (tailWithWaits C q order waits).length → Type} [∀ i, Fintype (K i)]
    (P : FTQCLean.AharonovBenOr.NativeKrausPattern (tailWithWaits C q order waits) K)
    (u v : P.Outcome) :
    (NativeKrausPattern.tailHistory P u).coordinates =
      (NativeKrausPattern.tailHistory P v).coordinates := by
  have h : faultPorts (P.steps u) = faultPorts (P.steps v) := by
    ext t
    rw [P.steps_faultPorts, P.steps_faultPorts]
  change (faultPorts (P.steps u)).image Prod.fst = (faultPorts (P.steps v)).image Prod.fst
  rw [h]

/-- Substitute the four actual history operators into the ambient
stochastic outcome. No projection onto a provisional raw bank is
inserted: the selector is applied only after the second full tail. -/
noncomputable def historyOutcome {R : Type}
    {B C : LinearCode (ZMod p) I} {qX qZ : ℕ} {sX sZ : Schedule I}
    {waitsX waitsZ : List Ports}
    (HX : ExtractionHistory sX p) (TX : TailHistory B qX sX.order waitsX)
    (HZ : ExtractionHistory sZ p) (TZ : TailHistory C qZ sZ.order waitsZ)
    (c : I → (ZMod p)ˣ) (bX bZ : W) (rs : Record × Record) (v : R × W → ℂ) :
    (R × Env) × Output I p → ℂ :=
  physicalPatternOutcome B C c bX bZ (evalHistory HX.steps) (evalHistory HZ.steps)
    (evalHistory TX.steps) (evalHistory TZ.steps) rs.1 rs.2 v

theorem historyOutcome_mem_stitchedWeylSpan {R : Type}
    {B C : LinearCode (ZMod p) I} {qX qZ : ℕ} {sX sZ : Schedule I}
    {waitsX waitsZ : List Ports}
    (HX : ExtractionHistory sX p) (TX : TailHistory B qX sX.order waitsX)
    (HZ : ExtractionHistory sZ p) (TZ : TailHistory C qZ sZ.order waitsZ)
    (c : I → (ZMod p)ˣ) (e z bX bZ : W)
    (hg : (historyMasks HX TX HZ TZ).Good e z qX qZ)
    (hB : ((2 * qX + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (B : Set W))
    (hC : ((2 * qZ + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (ψ : R × W → ℂ) (hψ : ∀ y, ψ y ≠ 0 → y.2 ∈ B)
    (hF : ∀ y, wordAction (weightedFourierCircuit p c).op ψ y ≠ 0 → y.2 ∈ C)
    (rs : Record × Record) :
    historyOutcome HX TX HZ TZ c bX bZ rs (dataWeyl e z ψ) ∈
      stitchedWeylSpan (historyMasks HX TX HZ TZ).terminal ψ := by
  unfold historyOutcome physicalPatternOutcome
  rw [← dualHalfRun_eq_phaseHalfInput HZ TZ c bZ, selectBothFinal_dualHalfRun,
    runHalfInput_weyl B e z bX _ _ ψ hψ]
  exact stitched_extraction_tail_histories HX TX HZ TZ c e z bX bZ hg.dit hB hg.phase hC
    ψ hψ hF rs.1 rs.2

/-- Matrix entry after the actual terminal clean pair and trace over
both previous and both terminal workspaces. -/
noncomputable def recoveryTraceEntry {R : Type}
    (B C : LinearCode (ZMod p) I) (qX qZ : ℕ) (sX sZ : Schedule I)
    (c : I → (ZMod p)ˣ) (bTX bTZ : W) (w : (R × Env) × Output I p → ℂ)
    (r r' : R) (x x' : W) : ℂ :=
  let out := cleanWeylKet B C qX qZ sX sZ c bTX bTZ (keepBothEarlier w)
  ∑ u : Env × Env, ∑ t : Env, ∑ v : Env,
    out (((r, u), t), outputSplit.symm (x, v)) *
      star (out (((r', u), t), outputSplit.symm (x', v)))

/-- A coarse pattern weight scales the whole ket coherently. Its
terminal reduced operator has the same logical entries, with the
subnormalized branch mass, for every true report. -/
theorem weighted_history_traceEntry {R : Type} [Fintype R]
    {B C : LinearCode (ZMod p) I} {qX qZ : ℕ} {sX sZ : Schedule I}
    {waitsX waitsZ : List Ports}
    (HX : ExtractionHistory sX p) (TX : TailHistory B qX sX.order waitsX)
    (HZ : ExtractionHistory sZ p) (TZ : TailHistory C qZ sZ.order waitsZ)
    (c : I → (ZMod p)ˣ) (e z bX bZ bTX bTZ : W)
    (hg : (historyMasks HX TX HZ TZ).Good e z qX qZ)
    (hB : ((2 * qX + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (B : Set W))
    (hC : ((2 * qZ + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (ψ : R × W → ℂ) (hψ : ∀ y, ψ y ≠ 0 → y.2 ∈ B)
    (hF : ∀ y, wordAction (weightedFourierCircuit p c).op ψ y ≠ 0 → y.2 ∈ C)
    (hunit : jointPair ψ ψ = 1) (a : ℂ) (rs : Record × Record) (r r' : R) (x x' : W) :
    let w := a • historyOutcome HX TX HZ TZ c bX bZ rs (dataWeyl e z ψ)
    recoveryTraceEntry B C qX qZ sX sZ c bTX bTZ w r r' x x' =
      jointPair w w * (ψ (r, x) * star (ψ (r', x'))) := by
  dsimp only
  exact stitchedGoodSpan_traceEntry B C qX qZ sX sZ c bTX bTZ
    (historyMasks HX TX HZ TZ).terminal hg.terminalDit hg.terminalPhase hB hC ψ hψ hF hunit _
    (Submodule.smul_mem _ a
      (historyOutcome_mem_stitchedWeylSpan HX TX HZ TZ c e z bX bZ hg hB hC ψ hψ hF rs))
    r r' x x'

/-- The incoming Weyl displacement does not alter event normalization. -/
theorem dataWeyl_jointPair {R : Type} [Fintype R]
    (e z : W) (v w : R × W → ℂ) :
    jointPair (dataWeyl e z v) (dataWeyl e z w) = jointPair v w := by
  classical
  unfold jointPair
  apply Finset.sum_congr rfl
  intro r _
  unfold slicePair
  rw [← Equiv.sum_comp (Equiv.addRight e)]
  apply Finset.sum_congr rfl
  intro x _
  change star (QuditPauli.phaseChar p (z ⬝ᵥ (x + e - e)) * v (r, x + e - e)) *
    (QuditPauli.phaseChar p (z ⬝ᵥ (x + e - e)) * w (r, x + e - e)) =
      star (v (r, x)) * w (r, x)
  rw [add_sub_cancel_right, star_mul]
  let a := z ⬝ᵥ x
  let η := QuditPauli.phaseChar p a
  have hη : star η * η = 1 := by
    change star (QuditPauli.phaseChar p a) * QuditPauli.phaseChar p a = 1
    rw [GenPauli.star_addChar, ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
  change (star (v (r, x)) * star η) * (η * w (r, x)) = _
  calc
    _ = (star η * η) * (star (v (r, x)) * w (r, x)) := by ring
    _ = _ := by rw [hη, one_mul]

/-- Every admissible classical pattern contributes its probability
times the same decoded logical/reference operator. This is a joint
statement about physical correctness and event normalization. -/
theorem stochasticGoodRecovery_traceEntry {R P K L J M : Type}
    [Fintype R] [Fintype K] [Fintype L] [Fintype J] [Fintype M]
    {B C : LinearCode (ZMod p) I} {qX qZ : ℕ} {sX sZ : Schedule I}
    {waitsX waitsZ : List Ports}
    (HX : P → K → ExtractionHistory sX p)
    (TX : P → L → TailHistory B qX sX.order waitsX)
    (HZ : P → K × L → J → ExtractionHistory sZ p)
    (TZ : P → K × L → M → TailHistory C qZ sZ.order waitsZ)
    (c : I → (ZMod p)ˣ) (e z bX bZ bTX bTZ : W)
    (good : Finset P) (weight : P → ℝ) (hw : ∀ a ∈ good, 0 ≤ weight a)
    (hA : ∀ a ∈ good, ∑ k, (evalHistory (HX a k).steps)ᴴ * evalHistory (HX a k).steps = 1)
    (hT : ∀ a ∈ good, ∑ l, (evalHistory (TX a l).steps)ᴴ * evalHistory (TX a l).steps = 1)
    (hD : ∀ a ∈ good, ∀ kl, ∑ j,
      (evalHistory (HZ a kl j).steps)ᴴ * evalHistory (HZ a kl j).steps = 1)
    (hE : ∀ a ∈ good, ∀ kl, ∑ m,
      (evalHistory (TZ a kl m).steps)ᴴ * evalHistory (TZ a kl m).steps = 1)
    (hg : ∀ a ∈ good, ∀ (kl : K × L) (jm : J × M),
      (historyMasks (HX a kl.1) (TX a kl.2) (HZ a kl jm.1) (TZ a kl jm.2)).Good e z qX qZ)
    (hB : ((2 * qX + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (B : Set W))
    (hC : ((2 * qZ + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (ψ : R × W → ℂ) (hψ : ∀ y, ψ y ≠ 0 → y.2 ∈ B)
    (hF : ∀ y, wordAction (weightedFourierCircuit p c).op ψ y ≠ 0 → y.2 ∈ C)
    (hunit : jointPair ψ ψ = 1) (r r' : R) (x x' : W) :
    let w (a : P) (kl : K × L) (jm : J × M) (rs : Record × Record) :=
      (Real.sqrt (weight a) : ℂ) • historyOutcome (HX a kl.1) (TX a kl.2) (HZ a kl jm.1)
        (TZ a kl jm.2) c bX bZ rs (dataWeyl e z ψ)
    (∑ a ∈ good, ∑ kl : K × L, ∑ jm : J × M, ∑ rs : Record × Record,
      recoveryTraceEntry B C qX qZ sX sZ c bTX bTZ (w a kl jm rs) r r' x x') =
      ((∑ a ∈ good, weight a : ℝ) : ℂ) * (ψ (r, x) * star (ψ (r', x'))) := by
  classical
  intro w
  have hmass : (∑ a ∈ good, ∑ kl : K × L, ∑ jm : J × M, ∑ rs : Record × Record,
      jointPair (w a kl jm rs) (w a kl jm rs)) = ((∑ a ∈ good, weight a : ℝ) : ℂ) := by
    have H := physicalPattern_event_jointPair B C c bX bZ
      (fun a k => evalHistory (HX a k).steps) (fun a l => evalHistory (TX a l).steps)
      (fun a kl j => evalHistory (HZ a kl j).steps) (fun a kl m => evalHistory (TZ a kl m).steps)
      good weight hw hA hT hD hE (dataWeyl e z ψ) (dataWeyl e z ψ)
    rw [dataWeyl_jointPair, hunit, mul_one] at H
    exact H
  rw [← hmass]
  simp only [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro kl _
  apply Finset.sum_congr rfl
  intro jm _
  apply Finset.sum_congr rfl
  intro rs _
  exact weighted_history_traceEntry (HX a kl.1) (TX a kl.2) (HZ a kl jm.1) (TZ a kl jm.2)
    c e z bX bZ bTX bTZ (hg a ha kl jm) hB hC ψ hψ hF hunit _ rs r r' x x'

end FTQCLean.AharonovBenOr.RecoveryFaultSets
