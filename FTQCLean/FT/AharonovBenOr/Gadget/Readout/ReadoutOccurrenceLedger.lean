/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Paired.OwnedPipelineOutput
import FTQCLean.FT.AharonovBenOr.Gadget.Paired.OwnedRecoveryChainReadout

/-!
# Shared physical occurrence budget for noisy destructive readout

The same realized draw controls the outgoing recovery, the addressed
terminal gates and waits, and the final classical report shifts.
-/

open Matrix Finset
open scoped Matrix BigOperators

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary

open RepeatedExtraction AddressedFaultSupport RecoveryFaultSets RecoveryLaneFault
open JointExtractionFault JointPhaseExtractionFault RecoveryFaultLocations

noncomputable section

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

noncomputable local instance ledgerEnv : Fintype Env := inferInstance
noncomputable local instance ledgerEnvPair : Fintype (Env × Env) := inferInstance
noncomputable local instance ledgerLabel : Fintype Label := inferInstance
noncomputable local instance ledgerWork : Fintype ((Env × Env) × (Env × Env)) := inferInstance
noncomputable local instance ledgerRight : Fintype (Label × (Env × Env) × (Env × Env)) :=
  inferInstance
noncomputable local instance ledgerRec : Fintype Rec := inferInstance

local notation "postClock" => pipePost (p := p) (b := b) (s := s) (pre := pre) (post := post)

/-- Each entry covers the union of columns affected by that physical
origin, even when it drives more than one stage or report dit. -/
structure ReadoutOccurrenceLedger (clock : Clock ↪ A)
    (gs : List (Gate X)) where
  columns : A → Finset I
  terminalOrigin : Fin gs.length → A
  reportOrigin : Wire I → A
  recovery : ∀ u : IncomingClock s,
    ((pairedIncoming (postClock clock)).footprint u.1 u.2).terminal ⊆
      columns (incomingEmbedding (postClock clock) u)
  terminal : ∀ u, (gs[u]).ports.image Prod.snd ⊆ columns (terminalOrigin u)
  report : ∀ w, w.2 ∈ columns (reportOrigin w)

local notation "Ledger" =>
  ReadoutOccurrenceLedger (I := I) (A := A) (p := p) (b := b) (s := s) (pre := pre) (post := post)

namespace ReadoutOccurrenceLedger

/-- Construct the least ledger for these schedules and origin maps.
The three fibers are unioned before applying the per-origin width cap. -/
def ofOrigins (clock : Clock ↪ A) (gs : List (Gate X))
    (gate : Fin gs.length → A) (report : Wire I → A) :
    Ledger clock gs where
  columns a :=
    ((univ.filter fun u : IncomingClock s =>
        incomingEmbedding (postClock clock) u = a).biUnion
      fun u => ((pairedIncoming (postClock clock)).footprint u.1 u.2).terminal) ∪
    ((univ.filter fun u => gate u = a).biUnion fun u => (gs[u]).ports.image Prod.snd) ∪
    ((univ.filter fun w => report w = a).image Prod.snd)
  terminalOrigin := gate
  reportOrigin := report
  recovery := by
    intro u i hi
    exact mem_union_left _ (mem_union_left _
      (mem_biUnion.mpr ⟨u, mem_filter.mpr ⟨mem_univ _, rfl⟩, hi⟩))
  terminal := by
    intro u i hi
    exact mem_union_left _ (mem_union_right _
      (mem_biUnion.mpr ⟨u, mem_filter.mpr ⟨mem_univ _, rfl⟩, hi⟩))
  report := fun w => mem_union_right _
    (mem_image.mpr ⟨w, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩)

/-- No effect outside the three declared fibers is needed for the
canonical ledger. Existing conservative ledgers dominate it. -/
theorem ofOrigins_le {clock : Clock ↪ A} {gs : List (Gate X)}
    (L : Ledger clock gs) (a : A) :
    (ofOrigins (p := p) (b := b) (s := s) (pre := pre) (post := post)
      clock gs L.terminalOrigin L.reportOrigin).columns a ⊆ L.columns a := by
  intro i hi
  simp only [ofOrigins, mem_union, mem_biUnion, mem_filter, mem_univ, true_and,
    mem_image] at hi
  rcases hi with ((⟨u, h, hi⟩ | ⟨u, h, hi⟩) | ⟨w, h, rfl⟩)
  · rw [← h]
    exact L.recovery u hi
  · rw [← h]
    exact L.terminal u (mem_image.mpr hi)
  · rw [← h]
    exact L.report w

/-- Quantum and classical effects share the same marked set. -/
def budget {clock : Clock ↪ A} {gs : List (Gate X)}
    (L : Ledger clock gs) (f : Finset A) : Finset I :=
  f.biUnion L.columns

/-- A raw report dit may change only at a marked report origin.
Origins may be shared across the two blocks. -/
def reporterColumns {clock : Clock ↪ A} {gs : List (Gate X)}
    (L : Ledger clock gs) (f : Finset A) : Finset I :=
  (univ.filter fun w : Wire I => L.reportOrigin w ∈ f).image Prod.snd

theorem reporterColumns_subset {clock : Clock ↪ A} {gs : List (Gate X)}
    (L : Ledger clock gs) (f : Finset A) :
    L.reporterColumns f ⊆ L.budget f := by
  intro i hi
  obtain ⟨w, hw, rfl⟩ := mem_image.mp hi
  exact mem_biUnion.mpr ⟨L.reportOrigin w, (mem_filter.mp hw).2, L.report w⟩

/-- Convert a raw-word support condition at classical locations into
the paired column support needed by the polynomial decoder. -/
def reportKernel {clock : Clock ↪ A} {gs : List (Gate X)}
    (L : Ledger clock gs) (f : Finset A)
    (k : W → W → ℝ) (hn : ∀ raw report, 0 ≤ k raw report)
    (hc : ∀ raw, ∑ report, k raw report = 1)
    (hs : ∀ raw report, k raw report ≠ 0 → ∀ w,
      report w ≠ raw w → L.reportOrigin w ∈ f) :
    PairReportKernel (p := p) (L.reporterColumns f) where
  weight := k
  nonneg := hn
  complete := hc
  support := by
    intro raw report hk j i hi
    have hh : report (j, i) - raw (j, i) ≠ 0 := by
      exact (mem_wordSupport (fun t => report (j, t) - raw (j, t)) i).mp hi
    exact mem_image.mpr ⟨(j, i), mem_filter.mpr
      ⟨mem_univ _, hs raw report hk (j, i) (sub_ne_zero.mp hh)⟩, rfl⟩

theorem successor_subset {clock : Clock ↪ A} {gs : List (Gate X)}
    (L : Ledger clock gs) (f : Finset A) :
    successorColumns (p := p) (s := s) (postClock clock) f ⊆ L.budget f := by
  rw [successorColumns_eq_occurrences]
  intro i hi
  obtain ⟨u, hmark, hcol⟩ := (OccurrenceCover.mem_columns _ _ _ _).mp hi
  exact mem_biUnion.mpr ⟨_, hmark, L.recovery u hcol⟩

omit [DecidableEq A] in
theorem markedPorts_subset {clock : Clock ↪ A} {gs : List (Gate X)}
    {K' : Fin gs.length → Type} [∀ i, Fintype (K' i)]
    (L : Ledger clock gs) (f : Finset A)
    (B : NativeKrausPattern gs K')
    (hB : ∀ j, B.marked j = true ↔ L.terminalOrigin j ∈ f)
    (u : B.Outcome) :
    (@FTQCLean.AddressedFaultSupport.faultPorts (Wire I) _ _ X _ _ (B.steps u)) ⊆
      region (L.budget f) := by
  intro w hw
  obtain ⟨j, hj, hjw⟩ := (B.steps_faultPorts u w).mp hw
  exact (mem_region _ _).mpr (mem_biUnion.mpr
    ⟨L.terminalOrigin j, (hB j).mp hj, L.terminal j (mem_image_of_mem _ hjw)⟩)

/-- The canonical ledger has no slack: when the native marks match
the draw, its union is exactly the three stage footprints. -/
theorem ofOrigins_budget_eq (clock : Clock ↪ A) (f : Finset A)
    {gs : List (Gate X)} {K' : Fin gs.length → Type} [∀ i, Fintype (K' i)]
    (gate : Fin gs.length → A) (report : Wire I → A)
    (B : NativeKrausPattern gs K')
    (hB : ∀ j, B.marked j = true ↔ gate j ∈ f) :
    (ofOrigins (p := p) (b := b) (s := s) (pre := pre) (post := post)
      clock gs gate report).budget f =
      (successorColumns (p := p) (s := s) (postClock clock) f ∪
        terminalMarkedColumns (p := p) (gs := gs) (K := K') B) ∪
        (ofOrigins (p := p) (b := b) (s := s) (pre := pre) (post := post)
          clock gs gate report).reporterColumns f := by
  rw [successorColumns_eq_occurrences]
  ext i
  simp only [budget, ofOrigins, reporterColumns, terminalMarkedColumns,
    mem_union, mem_image, mem_biUnion, mem_filter, mem_univ, true_and,
    OccurrenceCover.mem_columns, hB]
  constructor
  · rintro ⟨a, ha, (⟨u, hu, hi⟩ | ⟨u, hu, hi⟩) | ⟨w, hw, hi⟩⟩
    · exact Or.inl (Or.inl ⟨u, hu.symm ▸ ha, hi⟩)
    · exact Or.inl (Or.inr ⟨u, hu.symm ▸ ha, hi⟩)
    · exact Or.inr ⟨w, mem_filter.mpr ⟨mem_univ _, hw.symm ▸ ha⟩, hi⟩
  · rintro ((⟨u, hu, hi⟩ | ⟨u, hu, hi⟩) | ⟨w, hw, hi⟩)
    · exact ⟨_, hu, Or.inl (Or.inl ⟨u, rfl, hi⟩)⟩
    · exact ⟨_, hu, Or.inl (Or.inr ⟨u, rfl, hi⟩)⟩
    · exact ⟨_, (mem_filter.mp hw).2, Or.inr ⟨w, rfl, hi⟩⟩

omit [DecidableEq A] in
theorem budget_card_le {clock : Clock ↪ A} {gs : List (Gate X)}
    (L : Ledger clock gs) (f : Finset A)
    (r : ℕ) (hr : ∀ a, (L.columns a).card ≤ r) : (L.budget f).card ≤ r * f.card := by
  calc
    _ ≤ ∑ a ∈ f, (L.columns a).card := card_biUnion_le
    _ ≤ ∑ _a ∈ f, r := sum_le_sum fun a _ => hr a
    _ = _ := by simp [Nat.mul_comm]

/-- Passing the shared occurrence test simultaneously pays for both
types of terminal faults and all outgoing recovery columns. -/
theorem readout_headroom_of_budget {clock : Clock ↪ A} {gs : List (Gate X)}
    (L : Ledger clock gs) (f : Finset A) {d : ℕ}
    (h : 2 * (L.budget f).card ≤ Fintype.card I - (d + 1)) :
    2 * (((L.budget f) ∪ successorColumns (p := p) (s := s) (postClock clock) f) ∪
      L.reporterColumns f).card ≤ Fintype.card I - (d + 1) := by
  have he : ((L.budget f ∪ successorColumns (p := p) (s := s) (postClock clock) f) ∪
      L.reporterColumns f) = L.budget f := by
    rw [union_eq_left.mpr (L.successor_subset f), union_eq_left.mpr (L.reporterColumns_subset f)]
  simpa only [he] using h

/-- A bad draw may fail an incoming or outgoing recovery, or exceed
the common capacity of the terminal polynomial decoder. -/
def Bad {clock : Clock ↪ A} {gs : List (Gate X)}
    (L : Ledger clock gs) (d : ℕ) (f : Finset A) : Prop :=
  PipeBad (p := p) (b := b) (s := s) (pre := pre) (post := post) clock f ∨
    Fintype.card I - (d + 1) < 2 * (L.budget f).card

theorem not_bad_of_card_le {clock : Clock ↪ A} {gs : List (Gate X)}
    (L : Ledger clock gs) {m r d : ℕ}
    (hm : PipeHeadroom b s m) {f : Finset A} (hf : f.card ≤ m)
    (hr : ∀ a, (L.columns a).card ≤ r)
    (hcard : 2 * (r * m) ≤ Fintype.card I - (d + 1)) :
    ¬ L.Bad d f := by
  rintro (hb | hb)
  · exact not_pipeBad_of_card_le (p := p) (b := b) (s := s) (pre := pre) (post := post)
      clock hm hf hb
  · exact (not_lt_of_ge ((Nat.mul_le_mul_left _
      ((L.budget_card_le f r hr).trans (Nat.mul_le_mul_left r hf))).trans hcard)) hb

variable [Fintype A] [Fintype Ω]

/-- Joint probability that the shared budget fails. In particular,
a gate and report sharing an origin do not generate two stochastic
witnesses, and arbitrary wider footprints use their actual width. -/
theorem badMass_le {clock : Clock ↪ A} {gs : List (Gate X)}
    (L : Ledger clock gs) (law : FTQCLean.FaultRecordLaw A Ω)
    {m r d : ℕ} (hm : PipeHeadroom b s m) (hr : ∀ a, (L.columns a).card ≤ r)
    (hcard : 2 * (r * m) ≤ Fintype.card I - (d + 1))
    (η : ℝ) (hη : ∀ a, law.rates a ≤ η) :
    law.jointEventMass (fun f _ => L.Bad d f) ≤
      (Nat.choose (Fintype.card A) (m + 1) : ℝ) * η ^ (m + 1) :=
  occurrenceBadMass_le_of_small_good law (L.Bad d)
    (fun _ hf => L.not_bad_of_card_le hm hf hr hcard) η hη

end ReadoutOccurrenceLedger

set_option maxHeartbeats 2600000 in
-- Instantiate the same physical draw at all stages of the instrument.
/-- A draw with sufficient physical headroom implements exact logical
readout, even if a single origin participates in several stages. -/
theorem ownedRecoveryChainReadout_eq_onLedger
    (clock : Clock ↪ A)
    (M : ∀ j, OwnedRecoveryInstrument (b j) A Ω H T₀ J V)
    (N : ∀ j, OwnedRecoveryInstrument (s j) A Ω H T₀ J V)
    (hM : ∀ j, (M j).MatchesDraw b (incomingEmbedding (pipePre clock)) j)
    (hN : ∀ j, (N j).MatchesDraw s (incomingEmbedding (postClock clock)) j)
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
    (x : Finset A × Ω)
    (P : Label → Label → NativeKrausPattern (addressedSUM (p := p) pre) K)
    (hP : ∀ j l k, (P j l).marked k = true ↔ sumEmbedding (pipePre clock) k ∈ x.1)
    {gs : List (Gate X)} {K' : Fin gs.length → Type} [∀ i, Fintype (K' i)]
    (L : Ledger clock gs)
    (B : NativeKrausPattern gs K')
    (hB : ∀ j, B.marked j = true ↔ L.terminalOrigin j ∈ x.1)
    (k : PairReportKernel (p := p) (L.reporterColumns x.1))
    (hg : ∀ g ∈ gs, ReadoutCopyOutside (∅ : Finset I) g.op)
    (hx : ¬ L.Bad d x.1)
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
  exact ownedRecoveryChainReadout_eq (p := p) clock M N hM hN w₀ w₁ e z bX bZ uX uZ he hz
    α hi hα hd h₀X h₀Z h₁X h₁Z h₀C h₀F h₁C h₁F hn hall x
    (fun hb => hx (Or.inl hb)) P hP B k hg (L.markedPorts_subset x.1 B hB)
    (L.readout_headroom_of_budget x.1 (Nat.le_of_not_gt fun hf => hx (Or.inr hf))) ψ q

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary
