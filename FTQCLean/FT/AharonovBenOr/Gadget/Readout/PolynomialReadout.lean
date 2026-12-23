/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Paired.LiveRecovery
import FTQCLean.FT.AharonovBenOr.Foundation.Majority
import FTQCLean.Circuit.BornMarginal
import Mathlib.Computability.TuringMachine.Computable

/-!
# Recursive polynomial decoding of measured digits

Readout over a finite alphabet, recursive decoding of measured polynomial blocks, and the count of
faults in a noisy readout.
-/

section

open Matrix Finset
open scoped Matrix BigOperators

/-!
## Shared physical occurrence budget for noisy destructive readout

The same realized draw controls the outgoing recovery, the addressed
terminal gates and waits, and the final classical report shifts.
-/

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

/-!
## Recursive polynomial decoding of measured reports

This is direct classical decoding, not majority on raw polynomial
evaluations or a circuit for Aharonov--Ben-Or's redundant quantum
decoder. It reuses the established tree and sparse-mask predicates.
-/

namespace FTQCLean.AharonovBenOr

namespace Word

variable {A : Type} {m : ℕ}

/-- An ideal report tree has a valid outer row of logical child
symbols, with each child separately encoded by the same row rule. -/
def RowEncoded (C : A → (Fin m → A) → Prop) : {r : ℕ} → A → Word A m r → Prop
  | 0, a, x => x = a
  | _ + 1, a, x => ∃ row, C a row ∧ ∀ i, RowEncoded C (row i) (x i)

/-- Apply a total row decoder bottom-up. No fault mask is passed to the
decoder; it appears only in the proof of correctness. -/
def decodeRows (D : (Fin m → A) → A) : {r : ℕ} → Word A m r → A
  | 0, x => x
  | _ + 1, x => D (fun i => decodeRows D (x i))

variable [DecidableEq A]

/-- At each level only the number of failed children matters. No
assumption is made on the outputs of the failed children. -/
theorem decodeRows_of_sparse (C : A → (Fin m → A) → Prop)
    (D : (Fin m → A) → A) {k : ℕ}
    (hD : ∀ a row y, C a row → tally (fun i => decide (y i ≠ row i)) ≤ k → D y = a)
    {r : ℕ} {a : A} {x y : Word A m r}
    (hx : RowEncoded C a x) (hy : Labels.Sparse k (differs y x)) :
    decodeRows D y = a := by
  induction r generalizing a with
  | zero =>
    change A at x y
    have h : decide ((show A from y) ≠ (show A from x)) = false := hy
    have hxy : y = x := by simpa using h
    exact hxy.trans hx
  | succ r ih =>
    obtain ⟨row, hrow, hchild⟩ := hx
    let bad : Fin m → Bool := fun i => Labels.bad k (differs (y i) (x i))
    let out : Fin m → A := fun i => decodeRows D (y i)
    have hcnt : tally bad ≤ k := (Labels.sparse_succ _).mp hy
    change D out = a
    apply hD a row out hrow
    refine (tally_mono (g := bad) ?_).trans hcnt
    intro i hi
    cases hb : bad i
    · have hcorrect : out i = row i := ih (hchild i) hb
      simp [hcorrect] at hi
    · rfl

/-- An explicitly supplied sparse superset of the disagreements is
also sufficient, including masks that contain unchanged leaves. -/
theorem decodeRows_of_retained_eq (C : A → (Fin m → A) → Prop)
    (D : (Fin m → A) → A) {k : ℕ}
    (hD : ∀ a row y, C a row → tally (fun i => decide (y i ≠ row i)) ≤ k → D y = a)
    {r : ℕ} {a : A} {x y : Word A m r} {mask : Labels m r}
    (filler : A) (hx : RowEncoded C a x) (hm : Labels.Sparse k mask)
    (hview : retain filler mask y = retain filler mask x) :
    decodeRows D y = a := by
  apply decodeRows_of_sparse C D hD hx
  have hc := (retain_eq_iff filler mask y x).mp hview
  cases h : Labels.bad k (differs y x)
  · exact h
  · have hh := hc.bad_mono h
    rw [show Labels.bad k mask = false from hm] at hh
    contradiction

end Word

open TwoBlockSumBoundary RecoveryFaultSets

variable {m p : ℕ} [Fact p.Prime]

/-- An ideal row is in the support of the normalized one-level
polynomial ket. This keeps the classical readout radius separate
from the quantum code's correction radius. -/
theorem polynomialRow_of_tally (α : Fin m → ZMod p) (hi : Function.Injective α)
    (hα : ∀ i, α i ≠ 0) {d k : ℕ} (hd : d < m) (hk : 2 * k ≤ m - (d + 1))
    (a : ZMod p) (x y : Fin m → ZMod p)
    (hx : polynomialLabelKet α hα d a x ≠ 0)
    (hy : tally (fun i => decide (y i ≠ x i)) ≤ k) :
    polynomialReadLabel α d y = a := by
  let e := y - x
  have he : (wordSupport e).card ≤ k := by
    rw [tally_eq_filter_card] at hy
    simpa [e, wordSupport, sub_eq_zero] using hy
  have hcard : 2 * (wordSupport e).card ≤ Fintype.card (Fin m) - (d + 1) := by
    simpa only [Fintype.card_fin] using (Nat.mul_le_mul_left 2 he).trans hk
  have hd' : d < Fintype.card (Fin m) := by simpa using hd
  have hr := readoutDistance_of_support α hi hd' (e := e) (Subset.rfl) hcard
  have hxy : x + e = y := by dsimp [e]; abel
  simpa only [hxy] using polynomialReadLabel_of_error α hi hα hd' hx hr

/-- Exact recursive Reed--Solomon decoding of a hierarchically sparse
measured report. The physical noise model must supply this sparsity. -/
theorem recursivePolynomialReadout_of_sparse
    (α : Fin m → ZMod p) (hi : Function.Injective α) (hα : ∀ i, α i ≠ 0)
    {d k r : ℕ} (hd : d < m) (hk : 2 * k ≤ m - (d + 1))
    {a : ZMod p} {x y : Word (ZMod p) m r}
    (hx : Word.RowEncoded (fun b row => polynomialLabelKet α hα d b row ≠ 0) a x)
    (hy : Labels.Sparse k (Word.differs y x)) :
    Word.decodeRows (polynomialReadLabel α d) y = a :=
  Word.decodeRows_of_sparse _ _ (polynomialRow_of_tally α hi hα hd hk) hx hy

section Instrument

variable {A O R : Type} [Fintype A] [Fintype O]

/-- The measured alphabet can include hidden work and native history;
only its reported word is used to classify an outcome. -/
noncomputable def decodedReportBlock (tag : O → A) [DecidableEq A] (V : Matrix O A ℂ)
    (ψ : R × A → ℂ) (a : A) : Matrix R R ℂ :=
  fun r r' => ∑ o with tag o = a,
    (V *ᵥ fun b => ψ (r, b)) o * star ((V *ᵥ fun b => ψ (r', b)) o)

/-- Coherent amplitudes supported in the correct bucket give the exact
unnormalized conditional reference matrix. The completeness hypothesis
is on the physical dilation, not on any selected good outcome. -/
theorem decodedReportBlock_eq_ideal [DecidableEq A]
    (tag : O → A) (V : Matrix O A ℂ) (hv : Vᴴ * V = 1)
    (hs : ∀ o b, b ≠ tag o → V o b = 0)
    (ψ : R × A → ℂ) (a : A) :
    decodedReportBlock tag V ψ a = idealOutput (fun r => ψ (r, a)) := by
  classical
  have hn : (∑ o, V o a * star (V o a)) = 1 := by
    have h := congrArg (fun M : Matrix A A ℂ => M a a) hv
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      mul_comm] using h
  have hmass : (∑ o with tag o = a, V o a * star (V o a)) = 1 := by
    rw [← hn, sum_filter]
    apply sum_congr rfl
    intro o _
    by_cases h : tag o = a
    · simp [h]
    · simp [h, hs o a (Ne.symm h)]
  have he (r : R) (o : O) (ho : tag o = a) :
      (V *ᵥ fun b => ψ (r, b)) o = V o a * ψ (r, a) := by
    rw [Matrix.mulVec, dotProduct, sum_eq_single a]
    · intro b _ hb
      rw [hs o b (ho.symm ▸ hb), zero_mul]
    · simp
  ext r r'
  change _ = ψ (r, a) * star (ψ (r', a))
  rw [← one_mul (ψ (r, a) * star (ψ (r', a))), ← hmass, sum_mul]
  apply sum_congr rfl
  intro o ho
  have htag := (mem_filter.mp ho).2
  rw [he r o htag, he r' o htag, star_mul]
  ring

end Instrument

/-- Sufficient all-label support condition for an exact terminal
instrument. Different populated outcomes may use different allowed
sparse masks, and no independence of the reports is required. -/
theorem recursivePolynomialReadout_eq_ideal {O R : Type} [Fintype O]
    (α : Fin m → ZMod p) (hi : Function.Injective α) (hα : ∀ i, α i ≠ 0)
    {d k r : ℕ} (hd : d < m) (hk : 2 * k ≤ m - (d + 1))
    (report : O → Word (ZMod p) m r) (V : Matrix O (ZMod p) ℂ) (hv : Vᴴ * V = 1)
    (hs : ∀ o a, V o a ≠ 0 → ∃ x,
      Word.RowEncoded (fun b row => polynomialLabelKet α hα d b row ≠ 0) a x ∧
        Labels.Sparse k (Word.differs (report o) x))
    (ψ : R × ZMod p → ℂ) (a : ZMod p) :
    decodedReportBlock (fun o => Word.decodeRows (polynomialReadLabel α d) (report o))
      V ψ a = idealOutput (fun x => ψ (x, a)) := by
  apply decodedReportBlock_eq_ideal _ V hv _ ψ a
  intro o b hb
  by_contra hn
  obtain ⟨x, hx, hr⟩ := hs o b hn
  exact hb (recursivePolynomialReadout_of_sparse α hi hα hd hk hx hr).symm

end FTQCLean.AharonovBenOr

end

/-!
## Halting configurations are unique independently of any time bound
-/

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

variable {E : Type}

open StateTransition

theorem terminal_unique {f : E → Option E} {x y z : E}
    (h : EvalsTo f x (some y)) (g : EvalsTo f x (some z))
    (hy : f y = none) (hz : f z = none) : y = z := by
  let step (a : Option E) := a.bind f
  have aux (a b : E) (p : EvalsTo f x (some a)) (q : EvalsTo f x (some b))
      (ha : f a = none) (hle : p.steps ≤ q.steps) : a = b := by
    have hp : step^[p.steps] (some x) = some a := p.evals_in_steps
    have hq : step^[q.steps] (some x) = some b := q.evals_in_steps
    rw [← Nat.sub_add_cancel hle, Function.iterate_add_apply, hp] at hq
    generalize q.steps - p.steps = i at hq
    cases i with
    | zero => exact Option.some.inj hq
    | succ i =>
      have hn (j : ℕ) : step^[j] none = none := by
        induction j with
        | zero => rfl
        | succ j ih => rw [Function.iterate_succ_apply', ih]; rfl
      have hs : step (some a) = none := ha
      rw [Function.iterate_succ_apply, hs, hn] at hq
      cases hq
  rcases le_total h.steps g.steps with hl | hl
  · exact aux y z h g hy hl
  exact (aux z y g h hz hl).symm

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

/-!
## Qudit basis partition for a sparse mixed-symbol readout

Only the support mask is Boolean. The basis partition itself is a
bijection between an arbitrary-alphabet block word and its retained
and discarded physical symbol registers.
-/

namespace FTQCLean.AharonovBenOr

namespace Word

variable {α : Type} {m : Nat}

/-- Access one raw coordinate of the physical word. -/
def get : {r : Nat} → Word α m r → Address m r → α
  | 0, x, _ => x
  | _r + 1, x, (i, a) => get (x i) a

/-- Fill the physical word with specified leaf values. -/
def ofLeaves : {r : Nat} → (Address m r → α) → Word α m r
  | 0, f => f ()
  | _r + 1, f => fun i => ofLeaves (fun a => f (i, a))

@[simp] theorem get_ofLeaves {r : Nat} (f : Address m r → α) (a : Address m r) :
    get (ofLeaves f) a = f a := by
  induction r with
  | zero =>
      cases a
      rfl
  | succ r ih =>
      obtain ⟨i, a⟩ := a
      exact ih (fun b => f (i, b)) a

@[simp] theorem ofLeaves_get {r : Nat} (x : Word α m r) :
    ofLeaves (get x) = x := by
  induction r with
  | zero => rfl
  | succ r ih => exact funext (fun i => ih (x i))

def toLeafBasis (α : Type) (m r : Nat) : Word α m r ≃ (Address m r → α) where
  toFun := get
  invFun := ofLeaves
  left_inv := ofLeaves_get
  right_inv f := funext (get_ofLeaves f)

theorem get_retain {r : Nat} (filler : α) (mask : Labels m r)
    (x : Word α m r) (a : Address m r) :
    get (retain filler mask x) a = if Address.get mask a then filler else get x a := by
  induction r with
  | zero => rfl
  | succ r ih =>
      obtain ⟨i, a⟩ := a
      exact ih (mask i) (x i) a

variable {ι : Type} {r : Nat}

/-- Reindex the raw quantum measurement basis by retained and discarded
registers. Matrix partial trace can then use its direct product-basis API. -/
def basisSplit (α : Type) (mask : ι → Labels m r) :
    (ι → Word α m r) ≃ (CleanAddress mask → α) × (DirtyAddress mask → α) :=
  (Equiv.piCongrRight (fun _ => toLeafBasis α m r)).trans
    ((Equiv.curry ι (Address m r) α).symm.trans
      (Equiv.piEquivPiSubtypeProd (fun a : ι × Address m r =>
        Address.get (mask a.1) a.2 = false) (fun _ => α)))

@[simp] theorem basisSplit_clean_apply (mask : ι → Labels m r) (x : ι → Word α m r)
    (a : CleanAddress mask) : (basisSplit α mask x).1 a = get (x a.val.1) a.val.2 := rfl

theorem basisSplit_clean_eq_iff (filler : α) (mask : ι → Labels m r)
    (x y : ι → Word α m r) :
    (basisSplit α mask x).1 = (basisSplit α mask y).1 ↔
      ∀ i, retain filler (mask i) (x i) = retain filler (mask i) (y i) := by
  constructor
  · intro h i
    apply (toLeafBasis α m r).injective
    funext a
    change get (retain filler (mask i) (x i)) a = get (retain filler (mask i) (y i)) a
    rw [get_retain, get_retain]
    cases ha : Address.get (mask i) a
    · exact congrFun h ⟨(i, a), ha⟩
    · rfl
  · intro h
    funext a
    have hc := congrArg (fun z => get z a.val.2) (h a.val.1)
    simpa [get_retain, a.property] using hc

variable [DecidableEq α]

theorem majority_of_basisSplit_clean_eq
    (alphabet : List α) (fallback : α) (mask : ι → Labels m r)
    {k : Nat} (hradius : 2 * k < m) (hm : ∀ i, Labels.Sparse k (mask i))
    {x : ι → Word α m r} {b : ι → α} (hb : ∀ i, b i ∈ alphabet)
    (hview : (basisSplit α mask x).1 = (basisSplit α mask (fun i => repetition (b i) r)).1) :
    (fun i => majority alphabet fallback (x i)) = b :=
  funext (fun i => majority_of_retained_eq alphabet fallback fallback (hb i) hradius (hm i)
    ((basisSplit_clean_eq_iff fallback mask _ _).mp hview i))

end Word

end FTQCLean.AharonovBenOr

/-! ## Exact terminal readout over a finite qudit alphabet -/

section

open Finset
open scoped BigOperators ComplexOrder

namespace FTQCLean.AharonovBenOr.Word

variable {ι α : Type} [DecidableEq α]
  {m r k : Nat}

abbrev QuditOutputBasis (mask : ι → Labels m r) (α : Type) :=
  (CleanAddress mask → α) × (DirtyAddress mask → α)

/-- The ideal terminal repetition encoding on all physical coordinates. -/
def encodeRepetition (mask : ι → Labels m r) (b : ι → α) : QuditOutputBasis mask α :=
  basisSplit α mask (fun i => repetition (b i) r)

/-- Decode all logical symbols from raw outputs by recursive majority. -/
def decodeReadout (alphabet : List α) (fallback : α) (mask : ι → Labels m r)
    (a : QuditOutputBasis mask α) : ι → α :=
  fun i => majority alphabet fallback ((basisSplit α mask).symm a i)

theorem decodeReadout_of_clean_eq
    (alphabet : List α) (fallback : α) (mask : ι → Labels m r)
    (hradius : 2 * k < m) (hm : ∀ i, Labels.Sparse k (mask i))
    (hall : ∀ a, a ∈ alphabet) (a : QuditOutputBasis mask α) (b : ι → α)
    (hview : a.1 = (encodeRepetition mask b).1) :
    decodeReadout alphabet fallback mask a = b := by
  apply majority_of_basisSplit_clean_eq alphabet fallback mask hradius hm (fun i => hall (b i))
  rwa [Equiv.apply_symm_apply]

variable [Fintype ι] [DecidableEq ι] [Fintype α]

/-- Equality of retained reduced states suffices for exact qudit readout on
all logical outputs jointly. This assertion does not posit a fault-tolerant
syndrome circuit: it consumes the clean marginal identity. -/
theorem decodedReadout_eq_of_ideal_diagonal
    (alphabet : List α) (fallback : α) (mask : ι → Labels m r)
    (hradius : 2 * k < m) (hm : ∀ i, Labels.Sparse k (mask i))
    (hall : ∀ a, a ∈ alphabet)
    (ρ ρ₀ : Matrix (QuditOutputBasis mask α) (QuditOutputBasis mask α) ℂ)
    (hρ : ρ.PosSemidef) (p : (ι → α) → ℝ)
    (hdiag : ∀ a, (ρ₀ a a).re = ∑ b with encodeRepetition mask b = a, p b)
    (htrace : ρ.partialTraceRight = ρ₀.partialTraceRight)
    (b : ι → α) : (∑ a with decodeReadout alphabet fallback mask a = b, (ρ a a).re) = p b := by
  have hd := decodeReadout_of_clean_eq alphabet fallback mask hradius hm hall
  have hinj : Function.Injective (Prod.fst ∘ encodeRepetition (α := α) mask) := by
    intro x y he
    exact (hd (encodeRepetition mask x) x rfl).symm.trans (hd (encodeRepetition mask x) y he)
  exact FTQCLean.decodedBorn_eq_of_ideal_diagonal (decodeReadout alphabet fallback mask)
    (encodeRepetition mask) ρ ρ₀ hρ p hinj hd hdiag htrace b

end FTQCLean.AharonovBenOr.Word

end
