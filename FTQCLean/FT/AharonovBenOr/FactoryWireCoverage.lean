/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.FactoryPrivateGateCoverage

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
open ElementaryReplacement (coordinates)

variable {I : Type} [Fintype I] [DecidableEq I]
variable (p : ℕ) [Fact p.Prime]

local notation "W" => I → ZMod p
local notation "DitOp" => Matrix (ZMod p) (ZMod p) ℂ

private noncomputable def selectedSteps : List (Step I p) :=
  (coordinates I).map Step.selectedIdle

private noncomputable def readSteps : List (Step I p) :=
  (coordinates I).map Step.flagReadout

/-- The native terminal suffix and the absence of measurements before it. -/
private structure TerminalPrefix (xs : List (Step I p)) where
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
private theorem map_length {A : Type} (f : I → A) (j : Fin (coordinates I).length) :
    j.val < ((coordinates I).map f).length := by simpa only [List.length_map] using j.isLt

/-- Position of a delay or individual readout in the actual native list. -/
private noncomputable def TerminalPrefix.at {xs : List (Step I p)} (h : TerminalPrefix p xs) :
    FactoryTerminalClock.Tick I → Occurrence p xs
  | .selectedIdle j => (h.delaySlice p).at p ⟨j.val, map_length Step.selectedIdle j⟩
  | .flagReadout j => (h.readSlice p).at p ⟨j.val, map_length Step.flagReadout j⟩

private theorem TerminalPrefix.operation_at {xs : List (Step I p)} (h : TerminalPrefix p xs)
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
private theorem TerminalPrefix.at_surjective {xs : List (Step I p)} (h : TerminalPrefix p xs)
    (j : Occurrence p xs) (hj : h.prior.length ≤ j.val) :
    ∃ t, h.at p t = j := by
  have hl := congrArg List.length h.split
  simp only [List.length_append, selectedSteps, readSteps, List.length_map] at hl
  have hj' := j.isLt
  by_cases hs : j.val < h.prior.length + (coordinates I).length
  · refine ⟨.selectedIdle ⟨j.val - h.prior.length, by omega⟩, Fin.ext ?_⟩
    change h.prior.length + (j.val - h.prior.length) = j.val
    omega
  · refine ⟨.flagReadout ⟨j.val - (h.prior.length + (coordinates I).length), by omega⟩, Fin.ext ?_⟩
    change (h.prior ++ selectedSteps p).length +
      (j.val - (h.prior.length + (coordinates I).length)) = j.val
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
local instance : Fintype (PairedReplacement.Live (TailReference R I p) I p) := inferInstance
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

noncomputable def TerminalWait.occurrence (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (s : TerminalWait p I) :
    Occurrence p (nativeSchedule p α ha h₀ e) :=
  (terminalPrefix p α ha h₀ e).at p (s.tick p)

/-- Every actual post-selection wait has an exact local clock descriptor
at the same global index and wire. The global domain is formed only
from allocation, measurement and native ports. -/
theorem terminal_wait_complete (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I)
    (t : Occurrence p (nativeSchedule p α ha h₀ e)) (w : Wire p I)
    (ht : terminalStart p α ha h₀ e ≤ t.val) (hw : IsWait p t w) :
    ∃ s : TerminalWait p I, s.occurrence p α ha h₀ e = t ∧ s.wire p = w := by
  let z := terminalPrefix p α ha h₀ e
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
    (t : Fin (coordinates I).length) : Occurrence p (nativeSchedule p α ha h₀ e) :=
  (inverseSlice p (Schedule.nativeSegments p α ha h₀ e)).at p
    ⟨t.val, map_length Step.inverseFourier t⟩

theorem inverseOccurrence_operation (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (t : Fin (coordinates I).length) :
    operation p (inverseOccurrence p α ha h₀ e t) =
      Step.inverseFourier (coordinates I)[t.val] := by
  unfold nativeSchedule
  rw [inverseOccurrence, Slice.operation_at]
  simp [operation, Schedule.nativeSegments]

/-- No paired bank or scratch site has been allocated at the inverse layer. -/
private theorem inverse_allocated_scope (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (t : Fin (coordinates I).length)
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
    (hi : j.val < inverseStart p α ha h₀ e + (coordinates I).length) (hw : IsWait p j w) :
    ∃ t : Fin (coordinates I).length, inverseOccurrence p α ha h₀ e t = j ∧
      ∃ s : FactoryInverseClock.Idle p I, inverseWire p s = w ∧
        (match s with
        | .first k => k.cut.val
        | .probe k _ | .spare k _ | .record k _ => k.val) = t.val + 1 := by
  let t : Fin (coordinates I).length := ⟨j.val - inverseStart p α ha h₀ e, by omega⟩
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
    · have hd : i ≠ (coordinates I)[t.val] := by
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

/-- Only physical lifetime tests precede the positional partition.
The remaining phase label is returned directly from the native gate. -/
inductive WaitRegion where
  | terminal | inverse | preliminaryCopyAllocation | privateAllocation | privateProgram
  | remaining (phase : Phase)
  deriving DecidableEq

noncomputable def waitRegion (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I)
    (t : Occurrence p (nativeSchedule p α ha h₀ e)) : WaitRegion := by
  classical
  exact if terminalStart p α ha h₀ e ≤ t.val then .terminal
    else if inverseStart p α ha h₀ e ≤ t.val ∧
        t.val < inverseStart p α ha h₀ e + (coordinates I).length then .inverse
    else if FactoryPrivateWireCoverage.preCopyStart p α ha h₀ e ≤ t.val ∧
        t.val < FactoryPrivateWireCoverage.preCopyStart p α ha h₀ e +
          (PrivateRejectionFlags.visits I).length then .preliminaryCopyAllocation
    else if FactoryPrivateWireCoverage.IsPrivateAllocation p α ha h₀ e t then .privateAllocation
    else if FactoryPrivateGateCoverage.IsProgram p α ha h₀ e t then .privateProgram
    else .remaining (phase p (operation p t))

/-- Evidence associated with each physical wait region. -/
def WaitRegion.Covers (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (t : Occurrence p (nativeSchedule p α ha h₀ e))
    (w : Wire p I) : WaitRegion → Prop
    | .terminal =>
      ∃ s : TerminalWait p I, s.occurrence p α ha h₀ e = t ∧ s.wire p = w
    | .inverse =>
      ∃ j : Fin (coordinates I).length, inverseOccurrence p α ha h₀ e j = t ∧
        ∃ s : FactoryInverseClock.Idle p I, inverseWire p s = w ∧
          (match s with
          | .first k => k.cut.val
          | .probe k _ | .spare k _ | .record k _ => k.val) = j.val + 1
    | .preliminaryCopyAllocation | .privateAllocation =>
      ∃ z : FactoryPrivateBankClock.Wait p I ⊕ FactoryPrivateBankClock.HeldWait p I,
        FactoryPrivateWireCoverage.occurrence p α ha h₀ e
          (z.elim (FactoryPrivateBankClock.Wait.tick p) (FactoryPrivateBankClock.HeldWait.tick p)) =
            t ∧ FactoryPrivateWireCoverage.wire p z = w
    | .privateProgram =>
      ∃ z : FactoryPrivateGateCoverage.Wait p (zeroLabelCode α h₀ d : Set W)
          (reedSolomon α (2 * d + 1) : Set W),
        FactoryPrivateGateCoverage.occurrence p α ha h₀ e (z.tick p) = t ∧ z.wire p = w
    | .remaining ph => phase p (operation p t) = ph

/-- Every globally live idle is either lifted to an exact local
descriptor in a verified region or assigned its remaining native
phase. Regions are decided from positions, not from witnesses. -/
theorem partition_wait (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (t : Occurrence p (nativeSchedule p α ha h₀ e))
    (w : Wire p I) (hw : classify p t w = .wait) :
    (waitRegion p α ha h₀ e t).Covers p α ha h₀ e t w := by
  have h := (classify_wait_iff p t w).mp hw
  unfold waitRegion
  by_cases ht : terminalStart p α ha h₀ e ≤ t.val
  · rw [ite_eq_left ht]
    exact terminal_wait_complete p α ha h₀ e t w ht h
  rw [ite_eq_right ht]
  by_cases hi : inverseStart p α ha h₀ e ≤ t.val ∧
        t.val < inverseStart p α ha h₀ e + (coordinates I).length
  · rw [ite_eq_left hi]
    exact inverse_wait_complete p α ha h₀ e t w hi.1 hi.2 h
  rw [ite_eq_right hi]
  by_cases hp : FactoryPrivateWireCoverage.preCopyStart p α ha h₀ e ≤ t.val ∧
        t.val < FactoryPrivateWireCoverage.preCopyStart p α ha h₀ e +
          (PrivateRejectionFlags.visits I).length
  · rw [ite_eq_left hp]
    obtain ⟨j, hj⟩ := FactoryPrivateWireCoverage.preCopy_occurrence_exists p α ha h₀ e t
      hp.1 hp.2
    obtain ⟨z, hz, hwire⟩ := FactoryPrivateWireCoverage.preCopy_wait_complete p α ha h₀ e j
      w (hj.symm ▸ h)
    exact ⟨z, by rw [hz, hj], hwire⟩
  rw [ite_eq_right hp]
  by_cases hpa : FactoryPrivateWireCoverage.IsPrivateAllocation p α ha h₀ e t
  · rw [ite_eq_left hpa]
    exact FactoryPrivateWireCoverage.wait_at_occurrence p α ha h₀ e t w hpa h
  rw [ite_eq_right hpa]
  by_cases hg : FactoryPrivateGateCoverage.IsProgram p α ha h₀ e t
  · rw [ite_eq_left hg]
    exact FactoryPrivateGateCoverage.wait_at_occurrence p α ha h₀ e t w hg h
  rw [ite_eq_right hg]
  rfl

end FTQCLean.AharonovBenOr.FactoryWireCoverage
