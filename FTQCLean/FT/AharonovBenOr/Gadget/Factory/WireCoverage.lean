/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.GateCoverage
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.WaitCoverage

/-!
# Coverage of position-indexed factory waits

The terminal phase is checked against the physical live set of the
native prefix. It includes every surviving nonactive wire, including
paired flags whose individual readouts have yet to occur.
-/

open Matrix

namespace FTQCLean.AharonovBenOr.FactoryWireCoverage

open PreparedFactory
open PreparedFactory.Schedule (Step nativeSchedule)
open FactoryWireClock

variable {I : Type} [Fintype I] [DecidableEq I]
variable (p : ℕ) [Fact p.Prime]

local notation "W" => I → ZMod p
local notation "DitOp" => Matrix (ZMod p) (ZMod p) ℂ

private noncomputable def selectedSteps : List (Step I p) :=
  (Fintype.univList I).map Step.selectedIdle

private noncomputable def readSteps : List (Step I p) :=
  (Fintype.univList I).map Step.flagReadout

/-- The native terminal suffix and the absence of measurements before it. -/
structure TerminalPrefix (xs : List (Step I p)) where
  prior : List (Step I p)
  split : xs = prior ++ selectedSteps p ++ readSteps p
  noRead : retired p prior = ∅

private noncomputable def terminalPrefix (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) :
    TerminalPrefix p (nativeSchedule p α ha h₀ e) := by
  classical
  unfold nativeSchedule Schedule.NativeSegments.steps Schedule.nativeSegments
  refine ⟨_, rfl, ?_⟩
  simp only [retired, List.filterMap_append, List.filterMap_flatMap, List.filterMap_map,
    Function.comp_def, apply_ite]
  simp [retirement]

private noncomputable def TerminalPrefix.delaySlice {xs : List (Step I p)}
    (h : TerminalPrefix p xs) :
    Slice p xs (selectedSteps p) :=
  ⟨h.prior, readSteps p, h.split⟩

private noncomputable def TerminalPrefix.readSlice {xs : List (Step I p)}
    (h : TerminalPrefix p xs) :
    Slice p xs (readSteps p) :=
  ⟨h.prior ++ selectedSteps p, [], by simpa only [List.append_nil] using h.split⟩

omit [DecidableEq I] in
private theorem map_length {A : Type} (f : I → A) (j : Fin (Fintype.univList I).length) :
    j.val < ((Fintype.univList I).map f).length := by simpa only [List.length_map] using j.isLt

/-- Position of a delay or individual readout in the actual native list. -/
noncomputable def TerminalPrefix.at {xs : List (Step I p)} (h : TerminalPrefix p xs) :
    FactoryTerminalClock.Tick I → Occurrence p xs
  | .selectedIdle j => (h.delaySlice p).at p ⟨j.val, map_length Step.selectedIdle j⟩
  | .flagReadout j => (h.readSlice p).at p ⟨j.val, map_length Step.flagReadout j⟩

theorem TerminalPrefix.operation_at {xs : List (Step I p)} (h : TerminalPrefix p xs)
    (t : FactoryTerminalClock.Tick I) :
    operation p (h.at p t) = t.step p := by
  cases t with
  | selectedIdle j =>
    rw [TerminalPrefix.at, Slice.operation_at]
    simp [operation, selectedSteps, FactoryTerminalClock.Tick.step]
  | flagReadout j =>
    rw [TerminalPrefix.at, Slice.operation_at]
    simp [operation, readSteps, FactoryTerminalClock.Tick.step]

/-- The terminal lift tracks every actual post-selection position. -/
theorem TerminalPrefix.at_surjective {xs : List (Step I p)} (h : TerminalPrefix p xs)
    (j : Occurrence p xs) (hj : h.prior.length ≤ j.val) :
    ∃ t, h.at p t = j := by
  have hl := congrArg List.length h.split
  simp only [List.length_append, selectedSteps, readSteps, List.length_map] at hl
  have hj' := j.isLt
  by_cases hs : j.val < h.prior.length + (Fintype.univList I).length
  · refine ⟨.selectedIdle ⟨j.val - h.prior.length, by omega⟩, Fin.ext ?_⟩
    change h.prior.length + (j.val - h.prior.length) = j.val
    omega
  · refine ⟨.flagReadout ⟨j.val - (h.prior.length + (Fintype.univList I).length), by
        omega⟩, Fin.ext ?_⟩
    change (h.prior ++ selectedSteps p).length +
      (j.val - (h.prior.length + (Fintype.univList I).length)) = j.val
    simp only [selectedSteps, List.length_append, List.length_map]
    omega

private theorem TerminalPrefix.retired_at {xs : List (Step I p)} (h : TerminalPrefix p xs)
    (t : FactoryTerminalClock.Tick I) (i : I) :
    pairedFlag p i ∈ retired p (through p (h.at p t)) ↔ i ∈ t.before := by
  cases t with
  | selectedIdle j =>
    rw [TerminalPrefix.at, Slice.through_at, retired_append, TerminalPrefix.delaySlice, h.noRead]
    simp [through, selectedSteps, FactoryTerminalClock.Tick.before, retired,
      ← List.map_take, List.filterMap_map, Function.comp_def, retirement]
  | flagReadout j =>
    rw [TerminalPrefix.at, Slice.through_at, retired_append, TerminalPrefix.readSlice,
      retired_append, h.noRead]
    simp [through, readSteps, selectedSteps, FactoryTerminalClock.Tick.before, retired, pairedFlag,
      ← List.map_take, List.filterMap_map, Function.comp_def, retirement]

/-- Each global wire has its actual terminal address. A paired bank
flag has a separate address because its quantum lifetime ends on readout. -/
def terminalAddress : Wire p I → FactoryTerminalClock.Wire p I ⊕ I
  | .word b i =>
    if b = 0 then .inl (.selected i)
    else if b = 1 then .inl (.record (.probe (false, i)))
    else if b = 2 then .inl (.record (.probe (true, i)))
    else if b = 3 then .inl (.record (.earlyRecord (.fourth i)))
    else .inl (.spare i)
  | .preliminary j s => .inl (.record (.earlyRecord (.preliminary j s)))
  | .paired j s =>
    if hs : s = PrivateRejectionFlags.flagSite p then .inr j
    else .inl (.record (.workspace j ⟨s, hs⟩))
  | .scratch i => .inl (.scratch i)

/-- Interpret a terminal address in the global physical register. -/
def terminalWire : FactoryTerminalClock.Wire p I ⊕ I → Wire p I
  | .inr i => pairedFlag p i
  | .inl (.selected i) => .word 0 i
  | .inl (.spare i) => .word 4 i
  | .inl (.scratch i) => .scratch i
  | .inl (.record (.probe s)) => pairedSource p s
  | .inl (.record (.workspace j s)) => .paired j s.val
  | .inl (.record (.earlyRecord (.fourth i))) => .word 3 i
  | .inl (.record (.earlyRecord (.preliminary j s))) => .preliminary j s

theorem terminalWire_address (w : Wire p I) :
    terminalWire p (terminalAddress p w) = w := by
  cases w with
  | word b i => fin_cases b <;> rfl
  | paired j s =>
    by_cases hs : s = PrivateRejectionFlags.flagSite p
    · simp [terminalAddress, hs, terminalWire, pairedFlag]
    · simp [terminalAddress, hs, terminalWire]
  | preliminary j s => rfl
  | scratch i => rfl

private theorem touches_mem_ports (t : FactoryTerminalClock.Tick I)
    (w : FactoryTerminalClock.Wire p I) (h : FactoryTerminalClock.touches p t w) :
    terminalWire p (.inl w) ∈ ports p (t.step p) := by
  cases t <;> cases w <;>
    simp_all [FactoryTerminalClock.touches, FactoryTerminalClock.Tick.step, terminalWire, ports]

variable {R : Type} [Fintype R] [DecidableEq R]

local instance : Fintype (TailReference R I p) := inferInstance
local instance : Fintype (LiveData (TailReference R I p) I p) := inferInstance
local instance : Fintype (PairedReplacement.Bank I p) := inferInstance
local instance : Fintype (PairedReplacement.Output (TailReference R I p) I p) := inferInstance
local instance : Fintype (TailOutput R I p) := inferInstance

/-- The terminal branches use actual quantum waits derived from the
global state. The unread-flag constructor carries the physical lifetime
condition, not an existence claim about its fault witness. -/
inductive TerminalWait (I : Type) [Fintype I] where
  | spectator (s : FactoryTerminalClock.Slot p I)
  | unreadFlag (s : FactoryTerminalClock.UnreadFlagSlot I)

def TerminalWait.tick : TerminalWait p I → FactoryTerminalClock.Tick I
  | .spectator s => s.tick
  | .unreadFlag s => s.tick

def TerminalWait.wire : TerminalWait p I → Wire p I
  | .spectator s => terminalWire p (.inl s.wire)
  | .unreadFlag s => pairedFlag p s.site

/-- Exact position of the beginning of the last two native phases. -/
noncomputable def terminalStart (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) : ℕ :=
  (terminalPrefix p α ha h₀ e).prior.length

/-- The global position of a selected delay or physical flag read. -/
noncomputable def terminalOccurrence (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (s : FactoryTerminalClock.Tick I) :
    Occurrence p (nativeSchedule p α ha h₀ e) :=
  (terminalPrefix p α ha h₀ e).at p s

theorem terminalOccurrence_operation (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (s : FactoryTerminalClock.Tick I) :
    operation p (terminalOccurrence p α ha h₀ e s) = s.step p :=
  (terminalPrefix p α ha h₀ e).operation_at p s

theorem terminalOccurrence_exists (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (t : Occurrence p (nativeSchedule p α ha h₀ e))
    (ht : terminalStart p α ha h₀ e ≤ t.val) :
    ∃ s, terminalOccurrence p α ha h₀ e s = t :=
  (terminalPrefix p α ha h₀ e).at_surjective p t ht

noncomputable def TerminalWait.occurrence (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (s : TerminalWait p I) :
    Occurrence p (nativeSchedule p α ha h₀ e) :=
  (terminalPrefix p α ha h₀ e).at p (s.tick p)

/-- Every actual post-selection wait on a schedule with the native
terminal suffix has a descriptor at its own occurrence and wire. -/
theorem TerminalPrefix.wait_complete {xs : List (Step I p)} (z : TerminalPrefix p xs)
    (t : Occurrence p xs) (w : Wire p I) (ht : z.prior.length ≤ t.val)
    (hw : IsWait p t w) :
    ∃ s : TerminalWait p I, z.at p (s.tick p) = t ∧ s.wire p = w := by
  obtain ⟨u, rfl⟩ := z.at_surjective p t ht
  have hwire := terminalWire_address p w
  cases h : terminalAddress p w with
  | inl v =>
    rw [h] at hwire
    have hd : ¬ FactoryTerminalClock.touches p u v := by
      intro hv
      apply hw.2
      rw [z.operation_at, ← hwire]
      exact touches_mem_ports p u v hv
    exact ⟨.spectator ⟨u, v, hd⟩, rfl, hwire⟩
  | inr i =>
    rw [h] at hwire
    have hu : i ∉ u.before := by
      intro hm
      have hn := (z.retired_at p u i).mpr hm
      have hl := (Finset.mem_sdiff.mp hw.1).2
      exact hl (hwire ▸ hn)
    exact ⟨.unreadFlag ⟨u, i, hu⟩, rfl, hwire⟩

/-- Every actual post-selection wait has an exact local clock descriptor
at the same global index and wire. The global domain is formed only
from allocation, measurement and native ports. -/
theorem terminal_wait_complete (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I)
    (t : Occurrence p (nativeSchedule p α ha h₀ e)) (w : Wire p I)
    (ht : terminalStart p α ha h₀ e ≤ t.val) (hw : IsWait p t w) :
    ∃ s : TerminalWait p I, s.occurrence p α ha h₀ e = t ∧ s.wire p = w :=
  (terminalPrefix p α ha h₀ e).wait_complete p t w ht hw

noncomputable def TerminalWait.branch (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (s : TerminalWait p I)
    (K : DitOp) (f : W) : Matrix (TailOutput R I p) R ℂ :=
  match s with
  | .spectator z => z.branch p α ha h₀ e K f
  | .unreadFlag z => z.branch p α ha h₀ e K f

/-- The same resolved terminal operator works for all unnormalized
report branches, with the live reference. A quantum flag wait is moved
before that flag's projection; a nonflag wait is after the report. -/
theorem TerminalWait.resolve (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (s : TerminalWait p I) (K : DitOp) :
    ∃ E : Matrix (TailOutput R I p) (TailOutput R I p) ℂ, ∀ f : W,
      s.branch p α ha h₀ e K f =
        match s with
        | .spectator _ => E * nativeFactoryBranch p R α ha h₀ e 0 f
        | .unreadFlag _ => FinalFactoryFault.projectReport p f *
            (E * FactoryTerminalClock.beforeReadout p α ha h₀ e) := by
  cases s with
  | spectator z =>
    exact ⟨z.wire.op p K, z.branch_terminal (R := R) p α ha h₀ e K⟩
  | unreadFlag z =>
    let E := FinalFactoryFault.workOp (R := TailReference R I p) p (ManyBody.placeAt
      (X := fun _ : ElementarySwap.Site I => ZMod p) (z.site, some .reject) K)
    exact ⟨E, z.branch_terminal (R := R) p α ha h₀ e K⟩

private def inverseSlice (s : Schedule.NativeSegments p I) : Slice p (s.steps p) s.inverse where
  prior := s.resources ++ s.forward ++ s.preCopyAlloc ++ s.preCopy ++ s.preWorkAlloc ++
    s.preArithmetic ++ s.coupling
  suffix := s.finalCopyAlloc ++ s.finalCopy ++ s.finalWorkAlloc ++ s.finalArithmetic ++
    s.scratch ++ s.swap ++ s.delay ++ s.read
  split := by simp only [Schedule.NativeSegments.steps, List.append_assoc]

/-- The inverse layer has one genuine Fourier occurrence per coordinate. -/
noncomputable def inverseStart (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) : ℕ :=
  (inverseSlice p (Schedule.nativeSegments p α ha h₀ e)).prior.length

noncomputable def inverseOccurrence (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I)
    (t : Fin (Fintype.univList I).length) : Occurrence p (nativeSchedule p α ha h₀ e) :=
  (inverseSlice p (Schedule.nativeSegments p α ha h₀ e)).at p
    ⟨t.val, map_length Step.inverseFourier t⟩

theorem inverseOccurrence_operation (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (t : Fin (Fintype.univList I).length) :
    operation p (inverseOccurrence p α ha h₀ e t) =
      Step.inverseFourier (Fintype.univList I)[t.val] := by
  unfold nativeSchedule
  rw [inverseOccurrence, Slice.operation_at]
  simp [operation, Schedule.nativeSegments]

/-- No paired bank or scratch site has been allocated at the inverse layer. -/
private theorem inverse_allocated_scope (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (t : Fin (Fintype.univList I).length)
    (w : Wire p I) (hw : w ∈ allocated p (through p (inverseOccurrence p α ha h₀ e t))) :
    match w with
    | .word .. | .preliminary .. => True
    | .paired .. | .scratch .. => False := by
  classical
  let early : Option (Wire p I) → Prop
    | some (.paired ..) | some (.scratch _) => False
    | _ => True
  have hb (b : Fin 5) (i : I) :
      early (birth p (if i ∈ Set.range e then Step.initializeSeed b i else
        Step.initializeResource b i)) := by
    split <;> trivial
  let s := Schedule.nativeSegments p α ha h₀ e
  let z := inverseSlice p s
  let cut : Occurrence p s.inverse := ⟨t.val, map_length Step.inverseFourier t⟩
  change w ∈ allocated p (through p (z.at p cut)) at hw
  rw [Slice.through_at] at hw
  obtain ⟨g, hg, hbirth⟩ := (mem_allocated p).mp hw
  have hsafe : ∀ step ∈ z.prior ++ through p cut, early (birth p step) := by
    simp only [z, s, cut, inverseSlice, Schedule.nativeSegments, through,
      ← List.map_take, List.forall_mem_append, List.forall_mem_flatMap, List.forall_mem_map,
      List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff]
    exact ⟨⟨⟨⟨⟨⟨⟨
      fun b _ => ⟨⟨fun i _ => hb b i, fun _ _ => trivial⟩, fun _ _ => trivial⟩,
      by simp [birth, early]⟩, fun _ _ => trivial⟩, fun _ _ => trivial⟩,
      fun _ _ _ _ => trivial⟩, fun _ _ _ _ => trivial⟩, fun _ _ _ _ => trivial⟩,
      fun _ _ => trivial⟩
  have hs := hsafe g hg
  rw [hbirth] at hs
  cases w <;> exact hs

/-- Physical address of an inverse-stage idle. -/
def inverseWire : FactoryInverseClock.Idle p I → Wire p I
  | .first s => .word 0 s.coordinate
  | .probe _ s => pairedSource p s
  | .spare _ i => .word 4 i
  | .record _ (.fourth i) => .word 3 i
  | .record _ (.preliminary j s) => .preliminary j s

/-- Every global wait in the inverse layer resolves in the existing
native inverse clock, at the cut immediately after that occurrence. -/
theorem inverse_wait_complete (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (j : Occurrence p (nativeSchedule p α ha h₀ e))
    (w : Wire p I) (lo : inverseStart p α ha h₀ e ≤ j.val)
    (hi : j.val < inverseStart p α ha h₀ e + (Fintype.univList I).length) (hw : IsWait p j w) :
    ∃ t : Fin (Fintype.univList I).length, inverseOccurrence p α ha h₀ e t = j ∧
      ∃ s : FactoryInverseClock.Idle p I, inverseWire p s = w ∧
        (match s with
        | .first k => k.cut.val
        | .probe k _ | .spare k _ | .record k _ => k.val) = t.val + 1 := by
  let t : Fin (Fintype.univList I).length := ⟨j.val - inverseStart p α ha h₀ e, by omega⟩
  have ht : inverseOccurrence p α ha h₀ e t = j := by
    apply Fin.ext
    change inverseStart p α ha h₀ e + t.val = j.val
    dsimp only [t]
    omega
  refine ⟨t, ht, ?_⟩
  have hs := inverse_allocated_scope p α ha h₀ e t w
    ((Finset.mem_sdiff.mp (show w ∈ live p (through p (inverseOccurrence p α ha h₀ e t)) from
      ht.symm ▸ hw.1)).1)
  let cut : FactoryInverseClock.Cut I := ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩
  cases w with
  | word b i =>
    fin_cases b
    · have hd : i ≠ (Fintype.univList I)[t.val] := by
        intro hi'
        apply hw.2
        rw [← ht, inverseOccurrence_operation, ports, Finset.mem_singleton, hi']
        rfl
      exact ⟨.first ⟨t, i, hd⟩, rfl, rfl⟩
    · exact ⟨.probe cut (false, i), rfl, rfl⟩
    · exact ⟨.probe cut (true, i), rfl, rfl⟩
    · exact ⟨.record cut (.fourth i), rfl, rfl⟩
    · exact ⟨.spare cut i, rfl, rfl⟩
  | preliminary lane site => exact ⟨.record cut (.preliminary lane site), rfl, rfl⟩
  | paired _ _ | scratch _ => exact hs.elim

private theorem terminal_start_length (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) :
    let s := Schedule.nativeSegments p α ha h₀ e
    terminalStart p α ha h₀ e =
      ((FactorySelectionCoverage.selectionSlice p s).prior ++ s.swap).length :=
  rfl

private theorem inverse_length (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) :
    (Schedule.nativeSegments p α ha h₀ e).inverse.length = (Fintype.univList I).length :=
  List.length_map _

private theorem program_intervals (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (t : Occurrence p (nativeSchedule p α ha h₀ e)) :
    let s := Schedule.nativeSegments p α ha h₀ e
    let sl := fun g : FactoryPrivateWireCoverage.ProgramStage => g.slice p s
    FactoryPrivateGateCoverage.IsProgram p α ha h₀ e t ↔
      (sl .preCopy).Contains p t ∨ (sl .prePredicate).Contains p t ∨
      (sl .finalCopy).Contains p t ∨ (sl .finalPredicate).Contains p t := by
  constructor
  · rintro ⟨g, h⟩
    cases g
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
  · rintro (h | h | h | h)
    · exact ⟨.preCopy, h⟩
    · exact ⟨.prePredicate, h⟩
    · exact ⟨.finalCopy, h⟩
    · exact ⟨.finalPredicate, h⟩

open FactoryHeadCouplingCoverage (IsForward IsCoupling)
open FactorySelectionCoverage (IsScratch IsSelection)
open FactoryResourceCoverage (IsResource)
open FactoryPrivateWireCoverage (IsPrivateAllocation ProgramStage)

def IsInverse (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (t : Occurrence p (nativeSchedule p α ha h₀ e)) : Prop :=
  (inverseSlice p (Schedule.nativeSegments p α ha h₀ e)).Contains p t

theorem inverseOccurrence_exists (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (t : Occurrence p (nativeSchedule p α ha h₀ e))
    (h : IsInverse p α ha h₀ e t) :
    ∃ j, inverseOccurrence p α ha h₀ e j = t := by
  obtain ⟨j, rfl⟩ := Slice.at_exists p _ t h
  exact ⟨⟨j.val, by simpa only [inverse_length] using j.isLt⟩, rfl⟩

/-- The stage ranges exhaust the original native list, independently
of any physical replacement witness. -/
theorem occurrence_partition (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (t : Occurrence p (nativeSchedule p α ha h₀ e)) :
    IsResource p α ha h₀ e t ∨ IsForward p α ha h₀ e t ∨ IsPrivateAllocation p α ha h₀ e t ∨
      FactoryPrivateGateCoverage.IsProgram p α ha h₀ e t ∨ IsCoupling p α ha h₀ e t ∨
      IsInverse p α ha h₀ e t ∨ IsScratch p α ha h₀ e t ∨
      IsSelection p α ha h₀ e t ∨ terminalStart p α ha h₀ e ≤ t.val := by
  have hp := program_intervals p α ha h₀ e t
  dsimp only at hp
  rw [terminal_start_length p α ha h₀ e, hp]
  simp only [IsResource, FactoryResourceCoverage.resourceSlice, IsForward,
    FactoryHeadCouplingCoverage.forwardSlice, IsPrivateAllocation,
    FactoryPrivateWireCoverage.preCopySlice, FactoryPrivateWireCoverage.preWorkSlice,
    FactoryPrivateWireCoverage.finalCopySlice, FactoryPrivateWireCoverage.finalWorkSlice,
    IsCoupling, FactoryHeadCouplingCoverage.couplingSlice, IsInverse, inverseSlice, IsScratch,
    FactorySelectionCoverage.scratchSlice, IsSelection, FactorySelectionCoverage.selectionSlice,
    ProgramStage.slice, ProgramStage.body, Slice.Contains, List.length_append, List.length_nil]
  omega

private theorem inverse_ports_live (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (t : Occurrence p (nativeSchedule p α ha h₀ e))
    (hi : IsInverse p α ha h₀ e t) : ports p (operation p t) ⊆ live p (before p t) := by
  let s := Schedule.nativeSegments p α ha h₀ e
  obtain ⟨j, rfl⟩ := Slice.at_exists p _ t hi
  have hj' : j.val < (Fintype.univList I).length := by
    simpa only [s, inverse_length] using j.isLt
  intro w hw
  change w ∈ ports p (operation p ((inverseSlice p s).at p j)) at hw
  rw [Slice.operation_at] at hw
  have he : operation p j = Step.inverseFourier ((Fintype.univList I)[j.val]'hj') :=
    List.getElem_map ..
  rw [he, ports, Finset.mem_singleton] at hw
  subst w
  change Wire.word 0 (Fintype.univList I)[j.val] ∈
    live p (before p ((inverseSlice p s).at p j))
  rw [Slice.before_at, live]
  have hword := (FactoryPrivateWireCoverage.resources_live_iff p α ha h₀ e
    (Wire.word 0 (Fintype.univList I)[j.val])).mpr ⟨0, _, rfl⟩
  refine Finset.mem_sdiff.mpr ⟨?_, no_retirement_of_mem p (by intro _ h; cases h)⟩
  have halloc := (Finset.mem_sdiff.mp hword).1
  have hb : ∃ a ∈ s.resources, birth p a = some (Wire.word 0 (Fintype.univList I)[j.val]) :=
    (mem_allocated p).mp halloc
  obtain ⟨a, hj, ha'⟩ := hb
  refine (mem_allocated p).mpr ⟨a, ?_, ha'⟩
  simp only [inverseSlice, List.append_assoc]
  exact List.mem_append_left _ hj

private theorem terminal_ports_live (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (t : Occurrence p (nativeSchedule p α ha h₀ e))
    (ht : terminalStart p α ha h₀ e ≤ t.val) : ports p (operation p t) ⊆ live p (before p t) := by
  let z := terminalPrefix p α ha h₀ e
  obtain ⟨g, rfl⟩ := z.at_surjective p t ht
  have hall (w : Wire p I) : w ∈ allocated p z.prior :=
    (Finset.mem_sdiff.mp (FactorySelectionCoverage.selection_end_live p α ha h₀ e w)).1
  intro w hw
  rw [z.operation_at] at hw
  cases g with
  | selectedIdle j =>
    rw [FactoryTerminalClock.Tick.step, ports, Finset.mem_singleton] at hw
    subst w
    rw [TerminalPrefix.at, Slice.before_at, live, TerminalPrefix.delaySlice, allocated_append]
    exact Finset.mem_sdiff.mpr
      ⟨Finset.mem_union_left _ (hall _), no_retirement_of_mem p (by intro _ h; cases h)⟩
  | flagReadout j =>
    rw [FactoryTerminalClock.Tick.step, ports, Finset.mem_singleton] at hw
    subst w
    rw [TerminalPrefix.at, Slice.before_at, live, TerminalPrefix.readSlice,
      allocated_append, retired_append, allocated_append, retired_append, z.noRead]
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (hall _)), ?_⟩
    have hd : retired p (selectedSteps (I := I) p) = ∅ := by
      simp [retired, selectedSteps, List.filterMap_map, Function.comp_def, retirement]
    rw [hd, Finset.empty_union, Finset.empty_union]
    have hnot : (Fintype.univList I)[j.val] ∉ (Fintype.univList I).take j.val := by
      intro hm
      have hp := (Finset.nodup_toList (Finset.univ : Finset I)).sublist
        ((Fintype.univList I).take_sublist (j.val + 1))
      rw [List.take_succ_eq_append_getElem j.isLt] at hp
      exact (List.nodup_append.mp hp).2.2 _ hm _ (by simp) rfl
    simpa [before, retired, readSteps, ← List.map_take, List.filterMap_map,
      Function.comp_def, retirement, pairedFlag] using hnot

section
attribute [local irreducible] FactoryWireClock.ports FactoryWireClock.live
  FactoryWireClock.operation PreparedFactory.Schedule.nativeSchedule

/-- Every nonbirth native port is live before its gate or readout.
The cases include initially absent workspace and the ordered flag
retirements. -/
theorem native_ports_live_or_birth (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (t : Occurrence p (nativeSchedule p α ha h₀ e))
    (w : Wire p I) (hw : w ∈ ports p (operation p t)) :
    w ∈ live p (before p t) ∨ birth p (operation p t) = some w := by
  rcases occurrence_partition p α ha h₀ e t with hr | hf | ha' | hg | hc | hi | hs | hx | ht
  · exact FactoryResourceCoverage.ports_live_or_birth p α ha h₀ e t hr w hw
  · exact Or.inl (FactoryHeadCouplingCoverage.forward_ports_live p α ha h₀ e t hf hw)
  · obtain ⟨v, hb, hp, _⟩ :=
      FactoryPrivateWireCoverage.private_occurrence_fresh_singleton p α ha h₀ e t ha'
    rw [hp, Finset.mem_singleton] at hw
    exact Or.inr (hw.symm ▸ hb)
  · exact Or.inl (FactoryPrivateGateCoverage.active_ports_at_occurrence p α ha h₀ e t hg hw)
  · exact Or.inl (FactoryHeadCouplingCoverage.coupling_ports_live p α ha h₀ e t hc hw)
  · exact Or.inl (inverse_ports_live p α ha h₀ e t hi hw)
  · exact Or.inr (FactorySelectionCoverage.scratch_ports_are_birth p α ha h₀ e t hs w hw)
  · exact Or.inl (FactorySelectionCoverage.selection_ports_live p α ha h₀ e t hx hw)
  · exact Or.inl (terminal_ports_live p α ha h₀ e t ht hw)

end

/-- The physical wait descriptor retains its occurrence as well as
its wire. Inverse descriptors carry the actual post-gate cut. -/
inductive NativeWait (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) where
  | resource (s : FactoryResourceCoverage.Wait p α ha h₀ e)
  | forward (s : FactoryHeadCouplingCoverage.ForwardWait I)
  | privateAllocation (s : FactoryPrivateBankClock.Wait p I ⊕ FactoryPrivateBankClock.HeldWait p I)
  | privateProgram (s : FactoryPrivateGateCoverage.Wait p (zeroLabelCode α h₀ d : Set W)
      (reedSolomon α (2 * d + 1) : Set W))
  | coupling (s : FactoryHeadCouplingCoverage.CouplingWait p I)
  | inverse (j : Fin (Fintype.univList I).length) (s : FactoryInverseClock.Idle p I)
      (cut : (match s with
        | .first k => k.cut.val
        | .probe k _ | .spare k _ | .record k _ => k.val) = j.val + 1)
  | scratch (s : FactoryScratchClock.Wait p I)
  | selection (s : FactorySelectionCoverage.SelectionWait p I)
  | terminal (s : TerminalWait p I)

noncomputable def NativeWait.occurrence {α : W} {ha : Function.Injective α} {h₀ : ∀ i, α i ≠ 0}
    {d : ℕ} {e : Fin d ↪ I} : NativeWait p α ha h₀ e →
    Occurrence p (nativeSchedule p α ha h₀ e)
  | .resource s => FactoryResourceCoverage.occurrence p α ha h₀ e
      (FactoryResourceCoverage.blockTick (s.block p)) (s.tick p)
  | .forward s => FactoryHeadCouplingCoverage.forwardOccurrence p α ha h₀ e s.tick
  | .privateAllocation s => FactoryPrivateWireCoverage.occurrence p α ha h₀ e
      (s.elim (FactoryPrivateBankClock.Wait.tick p) (FactoryPrivateBankClock.HeldWait.tick p))
  | .privateProgram s => FactoryPrivateGateCoverage.occurrence p α ha h₀ e (s.tick p)
  | .coupling s => FactoryHeadCouplingCoverage.couplingOccurrence p α ha h₀ e (s.tick p)
  | .inverse j .. => inverseOccurrence p α ha h₀ e j
  | .scratch s => FactorySelectionCoverage.scratchOccurrence p α ha h₀ e
      (FactorySelectionCoverage.scratchTick p s)
  | .selection s => FactorySelectionCoverage.selectionOccurrence p α ha h₀ e (s.tick p)
  | .terminal s => s.occurrence p α ha h₀ e

noncomputable def NativeWait.wire {α : W} {ha : Function.Injective α} {h₀ : ∀ i, α i ≠ 0} {d : ℕ}
    {e : Fin d ↪ I} : NativeWait p α ha h₀ e → Wire p I
  | .resource s => s.wire p
  | .forward s => s.wire p
  | .privateAllocation s => FactoryPrivateWireCoverage.wire p s
  | .privateProgram s => s.wire p
  | .coupling s => s.wire p
  | .inverse _ s _ => inverseWire p s
  | .scratch s => FactorySelectionCoverage.scratchWire p s
  | .selection s => s.wire p
  | .terminal s => s.wire p

/-- Every declared quantum wait has a descriptor at the identical
native occurrence and physical wire. Classification uses births,
retirements and active ports in the native list. -/
theorem partition_wait (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (t : Occurrence p (nativeSchedule p α ha h₀ e))
    (w : Wire p I) (hw : classify p t w = .wait) :
    ∃ s : NativeWait p α ha h₀ e, s.occurrence p = t ∧ s.wire p = w := by
  have h := (classify_wait_iff p t w).mp hw
  rcases occurrence_partition p α ha h₀ e t with hr | hf | ha' | hg | hc | hi | hs | hx | ht
  · obtain ⟨s, ht, hw⟩ := FactoryResourceCoverage.wait_at_occurrence p α ha h₀ e t w hr h
    exact ⟨.resource s, ht, hw⟩
  · obtain ⟨s, ht, hw⟩ := FactoryHeadCouplingCoverage.forward_wait p α ha h₀ e t w hf h
    exact ⟨.forward s, ht, hw⟩
  · obtain ⟨s, ht, hw⟩ := FactoryPrivateWireCoverage.wait_at_occurrence p α ha h₀ e t w ha' h
    exact ⟨.privateAllocation s, ht, hw⟩
  · obtain ⟨s, ht, hw⟩ := FactoryPrivateGateCoverage.wait_at_occurrence p α ha h₀ e t w hg h
    exact ⟨.privateProgram s, ht, hw⟩
  · obtain ⟨s, ht, hw⟩ := FactoryHeadCouplingCoverage.coupling_wait p α ha h₀ e t w hc h
    exact ⟨.coupling s, ht, hw⟩
  · have hhi : t.val < inverseStart p α ha h₀ e + (Fintype.univList I).length := by
      simpa only [inverseStart, inverse_length] using hi.2
    obtain ⟨j, ht, s, hw, hcut⟩ := inverse_wait_complete p α ha h₀ e t w hi.1 hhi h
    exact ⟨.inverse j s hcut, ht, hw⟩
  · obtain ⟨s, ht, hw⟩ := FactorySelectionCoverage.scratch_wait p α ha h₀ e t w hs h
    exact ⟨.scratch s, ht, hw⟩
  · obtain ⟨s, ht, hw⟩ := FactorySelectionCoverage.selection_wait p α ha h₀ e t w hx h
    exact ⟨.selection s, ht, hw⟩
  · obtain ⟨s, ht, hw⟩ := terminal_wait_complete p α ha h₀ e t w ht h
    exact ⟨.terminal s, ht, hw⟩

/-- A branch normalizes to a covered gate, an operator on a retained
quantum output, or an operation before the same flag's projection. -/
inductive WaitWitness (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) where
  | core (v : FactoryPrivateBankClock.Witness p α ha h₀ e)
  | held (w : FactorySelectionLifetime.Wire p I)
  | terminal (w : FactoryTerminalClock.Wire p I)
  | beforeFlagReadout (i : I)

noncomputable def WaitWitness.branch [Nonempty I] {α : W} {ha : Function.Injective α}
    {h₀ : ∀ i, α i ≠ 0} {d : ℕ} {e : Fin d ↪ I} (s : WaitWitness p α ha h₀ e)
    (K : DitOp) (f : W) : Matrix (TailOutput R I p) R ℂ :=
  match s with
  | .core v => v.branch p K f
  | .held w => FactoryClockedIdle.heldOutputOp p (w.op p K) *
      nativeFactoryBranch p R α ha h₀ e 0 f
  | .terminal w => w.op p K * nativeFactoryBranch p R α ha h₀ e 0 f
  | .beforeFlagReadout i => FinalFactoryFault.projectReport p f *
      (FinalFactoryFault.workOp (R := TailReference R I p) p (ManyBody.placeAt
        (X := fun _ : ElementarySwap.Site I => ZMod p) (i, some .reject) K) *
        FactoryTerminalClock.beforeReadout p α ha h₀ e)

/-- Execute the physical clocked branch at its original wait. All
phase maps retain the original unnormalized report and live reference. -/
noncomputable def NativeWait.branch {α : W} {ha : Function.Injective α} {h₀ : ∀ i, α i ≠ 0}
    {d : ℕ} {e : Fin d ↪ I} (s : NativeWait p α ha h₀ e)
    (K : DitOp) (f : W) : Matrix (TailOutput R I p) R ℂ :=
  match s with
  | .resource z => z.branch p α ha h₀ e K f
  | .forward z => z.branch p α ha h₀ e K f
  | .privateAllocation (.inl z) => z.branch p α ha h₀ e K f
  | .privateAllocation (.inr z) => z.branch p α ha h₀ e K f
  | .privateProgram z => z.branch p α ha h₀ e K f
  | .coupling z => z.branch p α ha h₀ e K f
  | .inverse _ z _ => z.branch p α ha h₀ e K f
  | .scratch z => z.factoryBranch p α ha h₀ e K f
  | .selection z => z.branch p α ha h₀ e K f
  | .terminal z => z.branch p α ha h₀ e K f

theorem NativeWait.resolve [Nonempty I] {α : W} {ha : Function.Injective α} {h₀ : ∀ i, α i ≠ 0}
    {d : ℕ} {e : Fin d ↪ I} (hd : 1 ≤ d) (s : NativeWait p α ha h₀ e) (K : DitOp) :
    ∃ v : WaitWitness p α ha h₀ e, ∀ f : W, s.branch (R := R) p K f = v.branch p K f := by
  cases s with
  | resource z =>
    obtain ⟨v, hv⟩ := z.resolve (R := R) p α ha h₀ e hd K
    exact ⟨.core (.gate v), hv⟩
  | forward z =>
    obtain ⟨v, hv⟩ := z.resolve (R := R) p α ha h₀ e K
    exact ⟨.core (.gate v), hv⟩
  | privateAllocation z =>
    obtain ⟨v, _, hv⟩ := FactoryPrivateWireCoverage.coverage_at (R := R) p α ha h₀ e z K
    refine ⟨.core v, ?_⟩
    cases z <;> exact hv
  | privateProgram z =>
    obtain ⟨v, hv⟩ := z.resolve (R := R) p α ha h₀ e K
    exact ⟨.core v, hv⟩
  | coupling z =>
    obtain ⟨v, hv⟩ := z.resolve (R := R) p α ha h₀ e K
    exact ⟨.core v, hv⟩
  | inverse _ z _ =>
    obtain ⟨v, hv⟩ := z.resolve (R := R) p α ha h₀ e K
    rcases v with v | v
    · exact ⟨.core (.gate v), hv⟩
    · exact ⟨.core (.earlyRecord v), hv⟩
  | scratch z =>
    obtain ⟨v, hv⟩ := z.resolve (R := R) p α ha h₀ e K
    rcases v with v | v
    · exact ⟨.core (.gate v), hv⟩
    · exact ⟨.held v, hv⟩
  | selection z =>
    obtain ⟨v, hv⟩ := z.resolve (R := R) p α ha h₀ e K
    rcases v with v | v
    · exact ⟨.core (.gate v), hv⟩
    · exact ⟨.held v, hv⟩
  | terminal z =>
    cases z with
    | spectator t =>
      exact ⟨.terminal t.wire, t.branch_terminal (R := R) p α ha h₀ e K⟩
    | unreadFlag t =>
      exact ⟨.beforeFlagReadout t.site, t.branch_terminal (R := R) p α ha h₀ e K⟩

/-- Every declared single quantum wait has one branch witness for all
reports, at its original occurrence and site. The source fault label
remains distinct even if several waits have the same resolved gate. -/
theorem native_wait_coverage [Nonempty I] (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (hd : 1 ≤ d)
    (t : Occurrence p (nativeSchedule p α ha h₀ e)) (w : Wire p I)
    (hw : IsWait p t w) (K : DitOp) :
    ∃ s : NativeWait p α ha h₀ e, s.occurrence p = t ∧ s.wire p = w ∧
      ∃ v : WaitWitness p α ha h₀ e, ∀ f : W, s.branch (R := R) p K f = v.branch p K f := by
  obtain ⟨s, ht, hs⟩ := partition_wait p α ha h₀ e t w ((classify_wait_iff p t w).mpr hw)
  exact ⟨s, ht, hs, s.resolve (R := R) p hd K⟩

end FTQCLean.AharonovBenOr.FactoryWireCoverage
