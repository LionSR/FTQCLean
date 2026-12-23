/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.PrivateWireCoverage

/-!
# Private copy and predicate gates on the global wire clock

A lane/gate tick and a copy visit select a native position. During
each such program the completed allocation inventory remains live.
The reverse lifts preserve the physical site and reuse the local
clock's exact fixed-report branches.
-/

open Matrix

namespace FTQCLean.AharonovBenOr.FactoryPrivateGateCoverage

open PreparedFactory
open PreparedFactory.Schedule (Step nativeSegments nativeSchedule)
open FactoryWireClock
open FactoryPrivateWireCoverage (ProgramStage preCopyWire finalCopyWire)
open FactoryHeldRecordClock (FinalTick)
open ElementaryReplacement (coordinates)

variable {I : Type} [Fintype I] [DecidableEq I]
variable (p : ℕ) [Fact p.Prime]

local notation "W" => I → ZMod p
local notation "DitOp" => Matrix (ZMod p) (ZMod p) ℂ
local notation "Pre" => PrivateRejectionFlags.CompilerSite I p

abbrev PreCompiler (C : Set W) :=
  FactoryLaneClock.Tick (I := I) p (PrivateRejectionFlags.laneSchedule p C)

/-- Exact local position in the preliminary copy or predicate program. -/
inductive PreTick (C : Set W) where
  | copy (j : Fin (PrivateRejectionFlags.visits I).length)
  | compiler (j : PreCompiler p C)

abbrev Tick (C D : Set W) := PreTick p C ⊕ FinalTick p C D

def Tick.stage {C D : Set W} : Tick p C D → ProgramStage
  | .inl (.copy _) => .preCopy
  | .inl (.compiler _) => .prePredicate
  | .inr (.copy _) => .finalCopy
  | .inr (.compiler _) => .finalPredicate

private noncomputable def prePosition {C : Set W} (j : PreCompiler p C) : ℕ :=
  (AddressedLaneClock.Tick.mk j.lane j.gate).position (PrivateRejectionFlags.laneSchedule p C)

private noncomputable def finalPosition {C D : Set W} (j : FactoryCompilerClock.Tick p C D) : ℕ :=
  (AddressedLaneClock.Tick.mk j.lane j.gate).position (PairedReplacement.laneSchedule p C D)

noncomputable def Tick.index {C D : Set W} : Tick p C D → ℕ
  | .inl (.copy j) => j.val
  | .inl (.compiler j) => prePosition p j
  | .inr (.copy j) => j.val
  | .inr (.compiler j) => finalPosition p j

noncomputable def Tick.label {C D : Set W} : Tick p C D → Step I p
  | .inl (.copy j) =>
    let q := (PrivateRejectionFlags.visits I)[j.val]
    .preliminaryCopy q.1 q.2
  | .inl (.compiler j) => .prePredicate (j.activeLane p _) (j.activeGate p _)
  | .inr (.copy j) =>
    let q := (PairedReplacement.visits I)[j.val]
    .finalCopy q.1 q.2
  | .inr (.compiler j) => .finalPredicate (j.activeLane p C D) (j.activeGate p C D)

private theorem pre_body (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) :
    (nativeSegments p α ha h₀ e).preArithmetic =
      (AddressedLaneClock.schedule (I := I)
        (PrivateRejectionFlags.laneSchedule p (zeroLabelCode α h₀ d : Set W))).map
          (fun x => Step.prePredicate x.1 x.2) :=
  (FactoryPreliminaryChronology.compiler_schedule_labels p _).symm

private theorem final_body (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) :
    (nativeSegments p α ha h₀ e).finalArithmetic =
      (AddressedLaneClock.schedule (I := I)
        (PairedReplacement.laneSchedule p (zeroLabelCode α h₀ d : Set W)
          (reedSolomon α (2 * d + 1) : Set W))).map (fun x => Step.finalPredicate x.1 x.2) :=
  (FactoryCompilerClock.schedule_labels p _ _).symm

abbrev FactoryTick (α : W) (h₀ : ∀ i, α i ≠ 0) (d : ℕ) :=
  Tick p (zeroLabelCode α h₀ d : Set W) (reedSolomon α (2 * d + 1) : Set W)

private theorem index_lt (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (t : FactoryTick p α h₀ d) :
    t.index p < (t.stage p |>.body p (nativeSegments p α ha h₀ e)).length := by
  rcases t with (j | j) | (j | j)
  · simpa only [Tick.stage, Tick.index, ProgramStage.body, nativeSegments, List.length_map]
      using j.isLt
  · simp only [Tick.stage, Tick.index, ProgramStage.body, pre_body, List.length_map]
    exact AddressedLaneClock.Tick.position_lt _ ⟨j.lane, j.gate⟩
  · simpa only [Tick.stage, Tick.index, ProgramStage.body, nativeSegments, List.length_map]
      using j.isLt
  · simp only [Tick.stage, Tick.index, ProgramStage.body, final_body, List.length_map]
    exact AddressedLaneClock.Tick.position_lt _ ⟨j.lane, j.gate⟩

/-- Embed the local tick into the contiguous native slice. -/
noncomputable def occurrence (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (t : FactoryTick p α h₀ d) :
    Occurrence p (nativeSchedule p α ha h₀ e) :=
  (t.stage p |>.slice p (nativeSegments p α ha h₀ e)).at p ⟨t.index p, index_lt p α ha h₀ e t⟩

theorem operation_occurrence (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (t : FactoryTick p α h₀ d) :
    operation p (occurrence p α ha h₀ e t) = t.label p := by
  unfold nativeSchedule
  rw [occurrence, Slice.operation_at]
  rcases t with (j | j) | (j | j)
  · simp [operation, Tick.index, Tick.stage, Tick.label, ProgramStage.body, nativeSegments]
  · simp only [operation, Tick.index, Tick.stage, Tick.label, ProgramStage.body]
    rw [List.getElem_of_eq (pre_body p α ha h₀ e), List.getElem_map]
    exact congrArg (fun x => Step.prePredicate (p := p) x.1 x.2)
      (AddressedLaneClock.Tick.getElem_position _ ⟨j.lane, j.gate⟩)
  · simp [operation, Tick.index, Tick.stage, Tick.label, ProgramStage.body, nativeSegments]
  · simp only [operation, Tick.index, Tick.stage, Tick.label, ProgramStage.body]
    rw [List.getElem_of_eq (final_body p α ha h₀ e), List.getElem_map]
    exact congrArg (fun x => Step.finalPredicate (p := p) x.1 x.2)
      (AddressedLaneClock.Tick.getElem_position _ ⟨j.lane, j.gate⟩)

/-- At either side of a private program gate, the exact live set is the
completed inventory for that phase. -/
theorem live_before (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (t : FactoryTick p α h₀ d) (w : Wire p I) :
    w ∈ live p (before p (occurrence p α ha h₀ e t)) ↔ (t.stage p).Ready p w := by
  unfold nativeSchedule
  rw [occurrence, Slice.before_at]
  exact (t.stage p).live_prefix_iff p α ha h₀ e (t.index p) w

theorem live_through (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (t : FactoryTick p α h₀ d) (w : Wire p I) :
    w ∈ live p (through p (occurrence p α ha h₀ e t)) ↔ (t.stage p).Ready p w := by
  unfold nativeSchedule
  rw [occurrence, Slice.through_at]
  exact (t.stage p).live_prefix_iff p α ha h₀ e (t.index p + 1) w

/-- Both physical copy ports and every active arithmetic port are live
before their gate, as opposed to being introduced by it. -/
theorem active_ports_live (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (t : FactoryTick p α h₀ d) :
    ports p (operation p (occurrence p α ha h₀ e t)) ⊆
      live p (before p (occurrence p α ha h₀ e t)) := by
  intro w hw
  rw [operation_occurrence] at hw
  rw [live_before]
  rcases t with (j | j) | (j | j)
  · simp only [Tick.label, ports, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> simp [Tick.stage, ProgramStage.Ready, Schedule.isCopySite]
  · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hw
    simp [Tick.stage, ProgramStage.Ready]
  · simp only [Tick.label, ports, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;>
      simp [Tick.stage, ProgramStage.Ready, Schedule.isCopySite, pairedSource]
  · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hw
    simp [Tick.stage, ProgramStage.Ready]

/-- A global position lies in one of the four allocated private gate
programs, determined solely by the native list intervals. -/
def IsProgram (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (j : Occurrence p (nativeSchedule p α ha h₀ e)) : Prop :=
  ∃ g : ProgramStage,
    let s := nativeSegments p α ha h₀ e
    (g.slice p s).prior.length ≤ j.val ∧
      j.val < (g.slice p s).prior.length + (g.body p s).length

private theorem exists_tick_at (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (g : ProgramStage)
    (n : Fin (g.body p (nativeSegments p α ha h₀ e)).length) :
    ∃ t : FactoryTick p α h₀ d, t.stage p = g ∧ t.index p = n.val := by
  have hn := n.isLt
  cases g with
  | preCopy =>
    exact ⟨.inl (.copy ⟨n.val, by
      simpa only [ProgramStage.body, nativeSegments, List.length_map] using hn⟩), rfl, rfl⟩
  | prePredicate =>
    have hn' : n.val < (AddressedLaneClock.schedule (I := I)
        (PrivateRejectionFlags.laneSchedule p (zeroLabelCode α h₀ d : Set W))).length := by
      simpa only [ProgramStage.body, pre_body, List.length_map] using hn
    obtain ⟨t, ht⟩ := AddressedLaneClock.exists_tick_at _ ⟨n.val, hn'⟩
    exact ⟨.inl (.compiler ⟨t.lane, t.gate⟩), rfl, ht⟩
  | finalCopy =>
    exact ⟨.inr (.copy ⟨n.val, by
      simpa only [ProgramStage.body, nativeSegments, List.length_map] using hn⟩), rfl, rfl⟩
  | finalPredicate =>
    have hn' : n.val < (AddressedLaneClock.schedule (I := I)
        (PairedReplacement.laneSchedule p (zeroLabelCode α h₀ d : Set W)
          (reedSolomon α (2 * d + 1) : Set W))).length := by
      simpa only [ProgramStage.body, final_body, List.length_map] using hn
    obtain ⟨t, ht⟩ := AddressedLaneClock.exists_tick_at _ ⟨n.val, hn'⟩
    exact ⟨.inr (.compiler ⟨t.lane, t.gate⟩), rfl, ht⟩

/-- Recover the local tick with no assumptions about distinct gate labels. -/
theorem occurrence_exists (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (j : Occurrence p (nativeSchedule p α ha h₀ e))
    (h : IsProgram p α ha h₀ e j) : ∃ t, occurrence p α ha h₀ e t = j := by
  obtain ⟨g, hlo, hhi⟩ := h
  let s := nativeSegments p α ha h₀ e
  let prior := (g.slice p s).prior.length
  obtain ⟨t, hg, ht⟩ := exists_tick_at p α ha h₀ e g
    ⟨j.val - prior, Nat.sub_lt_left_of_lt_add hlo hhi⟩
  refine ⟨t, Fin.ext ?_⟩
  change ((t.stage p).slice p s).prior.length + t.index p = j.val
  rw [hg, ht]
  exact Nat.add_sub_of_le hlo

/-- Every active port is live at any global position in these programs. -/
theorem active_ports_at_occurrence (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (j : Occurrence p (nativeSchedule p α ha h₀ e))
    (h : IsProgram p α ha h₀ e j) :
    ports p (operation p j) ⊆ live p (before p j) := by
  obtain ⟨t, rfl⟩ := occurrence_exists p α ha h₀ e j h
  exact active_ports_live p α ha h₀ e t

/-- The same chronological cut viewed by a held noncompiler wire. -/
def PreTick.heldCut {C : Set W} : PreTick p C → FactoryFrontierClock.HeldCut p C
  | .copy j => .copying ⟨j.val, by
      simpa only [FactoryClockedIdle.copy_address, List.length_map] using j.isLt⟩
  | .compiler j => .compiling j

/-- Local clock descriptors. In-bank idles carry port exclusions;
held sites use the existing nondisturbing-factor branches. -/
inductive Wait (C D : Set W) where
  | preCopy (s : FactoryClockedIdle.PreliminarySlot p I)
  | preCompiler (s : FactoryPreliminaryChronology.ArithmeticSlot p C)
  | preData (t : PreTick p C) (s : FactoryFrontierClock.DataPort) (i : I)
  | preOther (t : PreTick p C) (s : FactoryEarlyLifetimes.Word) (i : I)
  | preFourth (t : PreCompiler p C) (i : I)
  | finalCopy (s : FactoryClockedIdle.FinalSlot p I)
  | finalCompiler (s : FactoryCompilerClock.Slot p C D)
  | finalData (t : FinalTick p C D) (spare : Bool) (i : I)
  | finalRecord (t : FinalTick p C D) (s : FactoryInverseClock.RecordWire p I)
  | finalProbe (t : FactoryCompilerClock.Tick p C D) (i : Bool × I)

def Wait.tick {C D : Set W} : Wait p C D → Tick p C D
  | .preCopy s => .inl (.copy s.tick)
  | .preCompiler s => .inl (.compiler s.tick)
  | .preData t .. | .preOther t .. => .inl t
  | .preFourth t _ => .inl (.compiler t)
  | .finalCopy s => .inr (.copy s.tick)
  | .finalCompiler s => .inr (.compiler s.tick)
  | .finalData t .. | .finalRecord t _ => .inr t
  | .finalProbe t _ => .inr (.compiler t)

def Wait.wire {C D : Set W} : Wait p C D → Wire p I
  | .preCopy s => preCopyWire p s.wire
  | .preCompiler s => .preliminary s.lane s.wire
  | .preData _ .first i => .word 0 i
  | .preData _ .third i => .word 2 i
  | .preOther _ .second i => .word 1 i
  | .preOther _ .spare i => .word 4 i
  | .preFourth _ i => .word 3 i
  | .finalCopy s => finalCopyWire p s.wire
  | .finalCompiler s => .paired s.lane s.wire
  | .finalData _ spare i => .word (if spare then 4 else 0) i
  | .finalRecord _ (.fourth i) => .word 3 i
  | .finalRecord _ (.preliminary j s) => .preliminary j s
  | .finalProbe _ i => pairedSource p i

private theorem raw_of_copySite {A : Type} {n : ℕ} {s : FeedbackCircuit.Site (Option A) n}
    (h : Schedule.isCopySite s = true) : ∃ a : A, s = .raw (some a) := by
  cases s with
  | raw s =>
    cases s with
    | none => cases h
    | some a => exact ⟨a, rfl⟩
  | data _ | product _ | factor | coefficient => cases h

omit [DecidableEq I] in
private theorem copy_idle {A J : Type} [Fintype A] [DecidableEq A]
    [Fintype J] [DecidableEq J] (visits : List (J × A)) (n : Fin visits.length)
    (s : RepeatedExtraction.Site A J) (address : RepeatedExtraction.Site A J → Wire p I)
    (h : address s ≠ address (none, visits[n.val].2) ∧
      address s ≠ address (some visits[n.val].1, visits[n.val].2)) :
    s ∈ AddressedIdle.idleSites Finset.univ
      (FactoryInitialization.copyGate p visits[n.val]) := by
  simp only [AddressedIdle.idleSites, Finset.mem_sdiff, Finset.mem_univ, true_and]
  intro hm
  have hm' : s = (none, visits[n.val].2) ∨ s = (some visits[n.val].1, visits[n.val].2) := by
    simpa [FactoryInitialization.copyGate, RepeatedExtraction.extractionGate,
      FeedbackGate.addressed, FeedbackGate.ports, Finset.mem_insert, Finset.mem_singleton]
      using hm
  exact hm'.elim (fun he => h.1 (congrArg address he)) (fun he => h.2 (congrArg address he))

private theorem lane_idle {A : Type} [Fintype A] [DecidableEq A]
    (g : FeedbackGate A p) (j k : I) (s : A) (address : I → A → Wire p I)
    (h : address j s ∉ g.addressed.ports.image (address k)) :
    j ≠ k ∨ s ∉ g.addressed.ports := by
  by_cases he : j = k
  · exact Or.inr fun hm => h (Finset.mem_image.mpr ⟨s, hm, by rw [he]⟩)
  · exact Or.inl he

private abbrev Describes {C D : Set W} (t : Tick p C D) (w : Wire p I) :=
  ∃ z : Wait p C D, z.tick p = t ∧ z.wire p = w

private theorem preCopy_bank (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (n : Fin (PrivateRejectionFlags.visits I).length)
    (s : RepeatedExtraction.Site I I)
    (h : preCopyWire p s ∉ ports p (operation p (occurrence p α ha h₀ e (.inl (.copy n))))) :
    Describes p (D := (reedSolomon α (2 * d + 1) : Set W))
      (C := (zeroLabelCode α h₀ d : Set W)) (.inl (.copy n)) (preCopyWire p s) := by
  rw [operation_occurrence] at h
  have hd : preCopyWire p s ≠ preCopyWire p (none, (PrivateRejectionFlags.visits I)[n.val].2) ∧
      preCopyWire p s ≠
        preCopyWire p (some (PrivateRejectionFlags.visits I)[n.val].1,
          (PrivateRejectionFlags.visits I)[n.val].2) := by
    simpa only [preCopyWire, Tick.label, ports, Finset.mem_insert, Finset.mem_singleton, not_or]
      using h
  exact ⟨.preCopy ⟨n, s, copy_idle p _ n s (preCopyWire p) hd⟩, rfl, rfl⟩

private theorem finalCopy_bank {C D : Set W} (n : Fin (PairedReplacement.visits I).length)
    (s : RepeatedExtraction.Site (Bool × I) I)
    (h : finalCopyWire p s ∉ ports p (Tick.label p (C := C) (D := D) (.inr (.copy n)))) :
    Describes p (D := D) (C := C) (.inr (.copy n)) (finalCopyWire p s) := by
  have hd : finalCopyWire p s ≠ finalCopyWire p (none, (PairedReplacement.visits I)[n.val].2) ∧
      finalCopyWire p s ≠
        finalCopyWire p (some (PairedReplacement.visits I)[n.val].1,
          (PairedReplacement.visits I)[n.val].2) := by
    simpa only [finalCopyWire, Tick.label, ports, Finset.mem_insert, Finset.mem_singleton, not_or]
      using h
  exact ⟨.finalCopy ⟨n, s, copy_idle p _ n s (finalCopyWire p) hd⟩, rfl, rfl⟩

/-- The final local clock depends only on the physical live set and
current gate, not on the algebraic choice of the paired predicate. -/
theorem finalWait_of_inventory {C D : Set W} (t : FinalTick p C D) (w : Wire p I)
    (hl : (Tick.stage p (.inr t)).Ready p w)
    (hd : w ∉ ports p (Tick.label p (.inr t))) :
    ∃ z : Wait p C D, z.tick p = .inr t ∧ z.wire p = w := by
  rcases t with j | j
  · cases w with
    | word b i =>
      fin_cases b
      · exact ⟨.finalData (.copy j) false i, rfl, rfl⟩
      · exact finalCopy_bank p j (none, (false, i)) hd
      · exact finalCopy_bank p j (none, (true, i)) hd
      · exact ⟨.finalRecord (.copy j) (.fourth i), rfl, rfl⟩
      · exact ⟨.finalData (.copy j) true i, rfl, rfl⟩
    | preliminary lane site => exact ⟨.finalRecord (.copy j) (.preliminary lane site), rfl, rfl⟩
    | paired lane site =>
      have hr : Schedule.isCopySite site = true := by
        simpa [Tick.stage, ProgramStage.Ready] using hl
      obtain ⟨a, rfl⟩ := raw_of_copySite hr
      exact finalCopy_bank p j (some lane, a) hd
    | scratch _ => exact hl.elim
  · cases w with
    | word b i =>
      fin_cases b
      · exact ⟨.finalData (.compiler j) false i, rfl, rfl⟩
      · exact ⟨.finalProbe j (false, i), rfl, rfl⟩
      · exact ⟨.finalProbe j (true, i), rfl, rfl⟩
      · exact ⟨.finalRecord (.compiler j) (.fourth i), rfl, rfl⟩
      · exact ⟨.finalData (.compiler j) true i, rfl, rfl⟩
    | preliminary lane site =>
      exact ⟨.finalRecord (.compiler j) (.preliminary lane site), rfl, rfl⟩
    | paired lane site =>
      have hdis := lane_idle p (j.activeGate p _ _) lane (j.activeLane p _ _) site
        (fun a b => Wire.paired a b) hd
      exact ⟨.finalCompiler ⟨j, lane, site, hdis⟩, rfl, rfl⟩
    | scratch _ => exact hl.elim

/-- Every live disjoint wire has an exact local descriptor in each
copy and predicate stage. -/
theorem wait_complete (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (t : FactoryTick p α h₀ d) (w : Wire p I)
    (h : IsWait p (occurrence p α ha h₀ e t) w) : Describes p t w := by
  have hl := (live_through p α ha h₀ e t w).mp h.1
  have hd := h.2
  rcases t with (j | j) | (j | j)
  · cases w with
    | word b i =>
      fin_cases b
      · exact ⟨.preData (.copy j) .first i, rfl, rfl⟩
      · exact ⟨.preOther (.copy j) .second i, rfl, rfl⟩
      · exact ⟨.preData (.copy j) .third i, rfl, rfl⟩
      · exact preCopy_bank p α ha h₀ e j (none, i) hd
      · exact ⟨.preOther (.copy j) .spare i, rfl, rfl⟩
    | preliminary lane site =>
      have hr : Schedule.isCopySite site = true := hl.resolve_left (fun h => h rfl)
      obtain ⟨a, rfl⟩ := raw_of_copySite hr
      exact preCopy_bank p α ha h₀ e j (some lane, a) hd
    | paired _ _ => simp [Tick.stage, ProgramStage.Ready] at hl
    | scratch _ => exact hl.elim
  · cases w with
    | word b i =>
      fin_cases b
      · exact ⟨.preData (.compiler j) .first i, rfl, rfl⟩
      · exact ⟨.preOther (.compiler j) .second i, rfl, rfl⟩
      · exact ⟨.preData (.compiler j) .third i, rfl, rfl⟩
      · exact ⟨.preFourth j i, rfl, rfl⟩
      · exact ⟨.preOther (.compiler j) .spare i, rfl, rfl⟩
    | preliminary lane site =>
      rw [operation_occurrence] at hd
      have hdis := lane_idle p (j.activeGate p _) lane (j.activeLane p _) site
        (fun a b => Wire.preliminary a b) hd
      exact ⟨.preCompiler ⟨j, lane, site, hdis⟩, rfl, rfl⟩
    | paired _ _ => simp [Tick.stage, ProgramStage.Ready] at hl
    | scratch _ => exact hl.elim
  · exact finalWait_of_inventory p (.copy j) w hl
      (by rwa [← operation_occurrence p α ha h₀ e (.inr (.copy j))])
  · exact finalWait_of_inventory p (.compiler j) w hl
      (by rwa [← operation_occurrence p α ha h₀ e (.inr (.compiler j))])

/-- Global version of the reverse lift, preserving both position and wire. -/
theorem wait_at_occurrence (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (j : Occurrence p (nativeSchedule p α ha h₀ e))
    (w : Wire p I) (hp : IsProgram p α ha h₀ e j) (hw : IsWait p j w) :
    ∃ z : Wait p (zeroLabelCode α h₀ d : Set W) (reedSolomon α (2 * d + 1) : Set W),
      occurrence p α ha h₀ e (z.tick p) = j ∧ z.wire p = w := by
  obtain ⟨t, ht⟩ := occurrence_exists p α ha h₀ e j hp
  obtain ⟨z, hz, hwire⟩ := wait_complete p α ha h₀ e t w (ht.symm ▸ hw)
  exact ⟨z, by rw [hz, ht], hwire⟩

variable {R : Type} [Fintype R] [DecidableEq R]

local notation "TR" => TailReference R I p
local notation "In" => TailInput R I p
local notation "PBank" => PairedReplacement.Bank I p
local notation "Raw" => I → PairedReplacement.Probe I p

open scoped Kronecker

local instance : DecidableEq W := inferInstance
local instance : DecidableEq TR := inferInstance
local instance : DecidableEq (PairedReplacement.Probe I p) := inferInstance
local instance : DecidableEq (PairedReplacement.Live TR I p) := inferInstance
local instance : DecidableEq In := inferInstance
local instance : DecidableEq PBank := inferInstance
local instance : Fintype TR := inferInstance
local instance : Fintype (PairedReplacement.Live TR I p) := inferInstance
local instance : Fintype In := inferInstance
local instance : Fintype (In × Raw) := inferInstance
local instance : DecidableEq (PairedReplacement.Output TR I p) := inferInstance
local instance : Fintype (PairedReplacement.Output TR I p) := inferInstance
local instance : Fintype (TailOutput R I p) := inferInstance

/-- Native final-copy columns with a replacement at a disjoint resident slot. -/
noncomputable def finalCopyColumns (z : FactoryClockedIdle.FinalSlot p I) (K : DitOp) :
    Matrix (In × Raw) In ℂ :=
  let E := ManyBody.placeAt (X := fun _ : RepeatedExtraction.Site (Bool × I) I => ZMod p)
    z.wire K
  Matrix.of fun y x => (1 : Matrix (PairedReplacement.Live TR I p)
    (PairedReplacement.Live TR I p) ℂ) y.1.1 x.1 *
      FactoryClockedIdle.copyIdleColumns p z E (y.1.2, y.2) x.2

private noncomputable def finalCopyWait (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (z : FactoryClockedIdle.FinalSlot p I)
    (K : DitOp) (f : W) : Matrix (TailOutput R I p) R ℂ :=
  let C := (zeroLabelCode α h₀ d : Set W)
  let D := (reedSolomon α (2 * d + 1) : Set W)
  let B := (((1 : Matrix In In ℂ) ⊗ₖ PairedReplacement.predicateBank p C D) *
    Matrix.basisInclusion (PairedReplacement.allocateBank p)) * finalCopyColumns p z K
  FinalFactoryFault.predicateBranchWithColumns p B f *
    (nativeBeforeTail p R α ha h₀ e 0).submatrix (tailLayout p).symm id

private theorem finalCopyWait_resolve (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (z : FactoryClockedIdle.FinalSlot p I)
    (K : DitOp) :
    ∃ r : FinalFactoryFault.CopyCut (I := I) p, ∀ f : W,
      finalCopyWait (R := R) p α ha h₀ e z K f =
        FinalFactoryFault.nativeCopyBranch p α ha h₀ e r f := by
  obtain ⟨r, hr⟩ := FactoryClockedIdle.finalCopy_withReference (R := TR) p z K
  have he : finalCopyColumns (R := R) p z K = FinalFactoryFault.copyColumnsWithFault p r :=
    Matrix.ext hr
  refine ⟨r, fun f => ?_⟩
  simp only [finalCopyWait, he, FinalFactoryFault.predicateBranchWithColumns,
    FinalFactoryFault.nativeCopyBranch, FinalFactoryFault.copyBranch,
    FinalFactoryFault.prepareWithCopyFault]

/-- Run the actual local clocked wait and the remainder of the native
factory with the original joint, unnormalized report. -/
noncomputable def Wait.branch (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I)
    (z : Wait p (zeroLabelCode α h₀ d : Set W) (reedSolomon α (2 * d + 1) : Set W))
    (K : DitOp) (f : W) : Matrix (TailOutput R I p) R ℂ :=
  match z with
  | .preCopy s => (FactoryPreliminaryChronology.Idle.copy s).factoryBranch p α ha h₀ e K f
  | .preCompiler s => (FactoryPreliminaryChronology.Idle.compiler s).factoryBranch p α ha h₀ e K f
  | .preData t s i => (t.heldCut p).branch p α ha h₀ e s i K f
  | .preOther t s i =>
    (FactoryEarlyLifetimes.Slot.preliminary (t.heldCut p) s).branch p α ha h₀ e i K f
  | .preFourth t i => FactoryHeldRecordClock.preliminaryBranch p α ha h₀ e t i K f
  | .finalCopy s => finalCopyWait p α ha h₀ e s K f
  | .finalCompiler s => (FactoryTailChronology.CompilerIdle.bank s).factoryBranch p α ha h₀ e K f
  | .finalData (.copy n) s i =>
    (FactoryTailChronology.IdleLocation.waiting (.raw ⟨n.val + 1, by omega⟩) s i).factoryBranch
      p α ha h₀ e K f
  | .finalData (.compiler t) s i =>
    (FactoryTailChronology.CompilerIdle.data t s i).factoryBranch p α ha h₀ e K f
  | .finalRecord t s => t.factoryBranch p α ha h₀ e s K f
  | .finalProbe t i => FactoryHeldRecordClock.pairedProbeBranch p α ha h₀ e t i K f

/-- The same exact gate or retained-site witness works for all
reports in the copy and compiler phases. -/
theorem Wait.resolve [Nonempty I] (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I)
    (z : Wait p (zeroLabelCode α h₀ d : Set W) (reedSolomon α (2 * d + 1) : Set W)) (K : DitOp) :
    ∃ v : FactoryPrivateBankClock.Witness p α ha h₀ e, ∀ f : W,
      z.branch (R := R) p α ha h₀ e K f = v.branch p K f := by
  cases z with
  | preCopy s =>
    obtain ⟨r, hr⟩ := (FactoryPreliminaryChronology.Idle.copy s).factoryBranch_resolve
      (R := R) p α ha h₀ e K
    exact ⟨.gate r, hr⟩
  | preCompiler s =>
    obtain ⟨r, hr⟩ := (FactoryPreliminaryChronology.Idle.compiler s).factoryBranch_resolve
      (R := R) p α ha h₀ e K
    exact ⟨.gate r, hr⟩
  | preData t s i =>
    obtain ⟨g, hg⟩ := (FactoryFrontierClock.CouplingCut.entry i s).resolve_branch
      (R := R) p α ha h₀ e K
    exact ⟨.gate g, fun f => ((t.heldCut p).branch_eq_entry p α ha h₀ e s i K f).trans (hg f)⟩
  | preOther t s i =>
    obtain ⟨g, hg⟩ := (FactoryEarlyLifetimes.Slot.preliminary (t.heldCut p) s).resolve
      (R := R) p α ha h₀ e i K
    exact ⟨.gate g, hg⟩
  | preFourth t i =>
    exact ⟨.earlyRecord (.fourth i), fun f =>
      FactoryHeldRecordClock.preliminaryBranch_terminal p α ha h₀ e t i K f⟩
  | finalCopy s =>
    obtain ⟨r, hr⟩ := finalCopyWait_resolve (R := R) p α ha h₀ e s K
    exact ⟨.gate (.finalCopy r), hr⟩
  | finalCompiler s =>
    obtain ⟨r, hr⟩ := (FactoryTailChronology.CompilerIdle.bank s).factoryBranch_resolve
      (R := R) p α ha h₀ e K
    exact ⟨.gate (.finalTail r), hr⟩
  | finalData t s i =>
    cases t with
    | copy n =>
      obtain ⟨r, hr⟩ := (FactoryTailChronology.IdleLocation.waiting
        (.raw ⟨n.val + 1, by omega⟩) s i).factoryBranch_resolve (R := R) p α ha h₀ e K
      exact ⟨.gate (.finalTail (.swap r)), hr⟩
    | compiler j =>
      obtain ⟨r, hr⟩ := (FactoryTailChronology.CompilerIdle.data j s i).factoryBranch_resolve
        (R := R) p α ha h₀ e K
      exact ⟨.gate (.finalTail r), hr⟩
  | finalRecord t s =>
    exact ⟨.earlyRecord s, fun f => t.factoryBranch_terminal p α ha h₀ e s K f⟩
  | finalProbe t i =>
    exact ⟨.pairedProbe i, fun f =>
      FactoryHeldRecordClock.pairedProbeBranch_terminal p α ha h₀ e t i K f⟩

end FTQCLean.AharonovBenOr.FactoryPrivateGateCoverage
