/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.PrivateWireCoverage

/-!
# Gates of the private banks and of the head

Every private copy gate, predicate gate, forward gate and coupling gate has a position in the
schedule.
-/

open Matrix

/-!
## Private copy and predicate gates on the global wire clock

A lane/gate tick and a copy visit select a native position. During
each such program the completed allocation inventory remains live.
The reverse lifts preserve the physical site and reuse the local
clock's exact fixed-report branches.
-/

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

/-!
## Forward head and weighted coupling on the native wire clock
-/

namespace FTQCLean.AharonovBenOr.FactoryHeadCouplingCoverage

open PreparedFactory
open PreparedFactory.Schedule (HeadGate Step NativeSegments nativeSegments nativeSchedule)
open FactoryWireClock
open FactoryPrivateWireCoverage (ProgramStage)

variable {I : Type} [Fintype I] [DecidableEq I]

variable (p : ℕ) [Fact p.Prime]

local notation "W" => I → ZMod p
local notation "DitOp" => Matrix (ZMod p) (ZMod p) ℂ

abbrev ForwardTick (I : Type) [Fintype I] := Fin (FactoryForwardClock.schedule I).length

abbrev CouplingTick := FactoryFrontierClock.CouplingTick (I := I) p

def forwardSlice (s : NativeSegments p I) : Slice p (s.steps p) s.forward :=
  ⟨s.resources,
    s.preCopyAlloc ++ s.preCopy ++ s.preWorkAlloc ++ s.preArithmetic ++ s.coupling ++
      s.inverse ++ s.finalCopyAlloc ++ s.finalCopy ++ s.finalWorkAlloc ++ s.finalArithmetic ++
      s.scratch ++ s.swap ++ s.delay ++ s.read, by simp [NativeSegments.steps, List.append_assoc]⟩

def couplingSlice (s : NativeSegments p I) : Slice p (s.steps p) s.coupling :=
  ⟨(ProgramStage.prePredicate.slice p s).prior ++ s.preArithmetic,
    s.inverse ++ s.finalCopyAlloc ++ s.finalCopy ++ s.finalWorkAlloc ++ s.finalArithmetic ++
      s.scratch ++ s.swap ++ s.delay ++ s.read,
    by simp [ProgramStage.slice, NativeSegments.steps, List.append_assoc]⟩

private theorem forward_labels (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) :
    (nativeSegments p α ha h₀ e).forward =
      (FactoryForwardClock.schedule I).map (fun x => Step.head (p := p) x.2 x.1) :=
  (FactoryForwardClock.schedule_labels (I := I) p).symm

private theorem coupling_labels (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) :
    (nativeSegments p α ha h₀ e).coupling =
      (AddressedLaneClock.schedule (I := I) (ElementaryCoupling.cellSteps p)).map
        (fun x => Step.coupling x.1 x.2) :=
  (FactoryFrontierClock.coupling_schedule_labels p).symm

noncomputable def forwardOccurrence (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (t : ForwardTick I) : Occurrence p (nativeSchedule p α ha h₀ e) :=
  (forwardSlice p _).at p ⟨t.val, by simpa only [forward_labels p α ha h₀ e, List.length_map]
    using t.isLt⟩

noncomputable def couplingOccurrence (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (t : CouplingTick (I := I) p) :
    Occurrence p (nativeSchedule p α ha h₀ e) :=
  (couplingSlice p _).at p ⟨t.position _, by
    rw [coupling_labels p α ha h₀ e, List.length_map]
    exact t.position_lt _⟩

theorem forward_operation (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (t : ForwardTick I) :
    let q := (FactoryForwardClock.schedule I)[t.val]
    operation p (forwardOccurrence p α ha h₀ e t) = .head q.2 q.1 := by
  dsimp only
  unfold nativeSchedule
  rw [forwardOccurrence, Slice.operation_at]
  unfold operation
  rw [List.getElem_of_eq (forward_labels p α ha h₀ e), List.getElem_map]

theorem coupling_operation (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (t : CouplingTick (I := I) p) :
    operation p (couplingOccurrence p α ha h₀ e t) =
      .coupling (t.activeLane _) (t.activeGate _) := by
  unfold nativeSchedule
  rw [couplingOccurrence, Slice.operation_at]
  unfold operation
  rw [List.getElem_of_eq (coupling_labels p α ha h₀ e), List.getElem_map]
  exact congrArg (fun x => Step.coupling x.1 x.2) (t.getElem_position _)

def IsForward (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (t : Occurrence p (nativeSchedule p α ha h₀ e)) : Prop :=
  (forwardSlice p (nativeSegments p α ha h₀ e)).Contains p t

def IsCoupling (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (t : Occurrence p (nativeSchedule p α ha h₀ e)) : Prop :=
  (couplingSlice p (nativeSegments p α ha h₀ e)).Contains p t

theorem forward_occurrence_exists (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I)
    (t : Occurrence p (nativeSchedule p α ha h₀ e)) (ht : IsForward p α ha h₀ e t) :
    ∃ j, forwardOccurrence p α ha h₀ e j = t := by
  obtain ⟨j, rfl⟩ := Slice.at_exists p _ t ht
  refine ⟨⟨j.val, ?_⟩, rfl⟩
  have hj := j.isLt
  simpa only [forward_labels p α ha h₀ e, List.length_map] using hj

theorem coupling_occurrence_exists (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I)
    (t : Occurrence p (nativeSchedule p α ha h₀ e)) (ht : IsCoupling p α ha h₀ e t) :
    ∃ j, couplingOccurrence p α ha h₀ e j = t := by
  obtain ⟨j, rfl⟩ := Slice.at_exists p _ t ht
  have hn : j.val < (AddressedLaneClock.schedule (I := I)
      (ElementaryCoupling.cellSteps p)).length := by
    simpa only [coupling_labels p α ha h₀ e, List.length_map] using j.isLt
  obtain ⟨k, hk⟩ := AddressedLaneClock.exists_tick_at _ ⟨j.val, hn⟩
  exact ⟨k, congrArg ((couplingSlice p _).at p) (Fin.ext hk)⟩

private theorem forward_live_prefix (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (n : ℕ) (w : Wire p I) :
    let s := nativeSegments p α ha h₀ e
    w ∈ live p (s.resources ++ s.forward.take n) ↔ ∃ b i, w = Wire.word b i := by
  let s := nativeSegments p α ha h₀ e
  have hm (g : Step I p) (hg : g ∈ s.forward) : ∃ k i, g = Step.head k i := by
    rw [forward_labels p α ha h₀ e] at hg
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hg
    exact ⟨q.2, q.1, rfl⟩
  change w ∈ live p (s.resources ++ s.forward.take n) ↔ _
  rw [live_append_quiet p _ _ _ (fun g hg => by obtain ⟨_, _, rfl⟩ := hm g hg; rfl)
    (fun g hg => by obtain ⟨_, _, rfl⟩ := hm g hg; rfl)]
  exact FactoryPrivateWireCoverage.resources_live_iff p α ha h₀ e w

private theorem coupling_live_prefix (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (n : ℕ) (w : Wire p I) :
    let s := nativeSegments p α ha h₀ e
    w ∈ live p ((couplingSlice p s).prior ++ s.coupling.take n) ↔
      ProgramStage.prePredicate.Ready p w := by
  let s := nativeSegments p α ha h₀ e
  have hm (g : Step I p) (hg : g ∈ s.coupling) : ∃ j k, g = Step.coupling j k := by
    rw [coupling_labels p α ha h₀ e] at hg
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hg
    exact ⟨q.1, q.2, rfl⟩
  change w ∈ live p ((couplingSlice p s).prior ++ s.coupling.take n) ↔ _
  rw [live_append_quiet p _ _ _ (fun g hg => by obtain ⟨_, _, rfl⟩ := hm g hg; rfl)
    (fun g hg => by obtain ⟨_, _, rfl⟩ := hm g hg; rfl)]
  simpa only [s, couplingSlice, ProgramStage.body, List.take_length] using
    ProgramStage.prePredicate.live_prefix_iff p α ha h₀ e
      (nativeSegments p α ha h₀ e).preArithmetic.length w

def forwardWire : FactoryForwardClock.Wire → I → Wire p I
  | .first => .word 0
  | .second => .word 1
  | .third => .word 2
  | .fourth => .word 3

private theorem forward_port_iff (s : FactoryForwardClock.Wire) (i j : I) (g : HeadGate) :
    forwardWire p s i ∈ ports p (Step.head g j) ↔ i = j ∧ s.touches g := by
  cases s <;> cases g <;>
    simp [forwardWire, ports, FactoryForwardClock.Wire.touches]

/-- Forward word waits are on one of four active or held data words,
or on the independent spare. -/
inductive ForwardWait (I : Type) [Fintype I] where
  | addressed (z : FactoryForwardClock.Slot I)
  | spare (t : ForwardTick I) (i : I)

def ForwardWait.tick : ForwardWait I → ForwardTick I
  | .addressed z => z.tick
  | .spare t _ => t

def ForwardWait.wire : ForwardWait I → Wire p I
  | .addressed z => forwardWire p z.wire z.lane
  | .spare _ i => .word 4 i

private theorem forward_addressed (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (t : ForwardTick I) (s : FactoryForwardClock.Wire) (i : I)
    (h : forwardWire p s i ∉ ports p (operation p (forwardOccurrence p α ha h₀ e t))) :
    ∃ z : ForwardWait I, z.tick = t ∧ z.wire p = forwardWire p s i := by
  rw [forward_operation, forward_port_iff, not_and_or] at h
  exact ⟨.addressed ⟨t, i, s, h⟩, rfl, rfl⟩

theorem forward_wait (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (t : Occurrence p (nativeSchedule p α ha h₀ e))
    (w : Wire p I) (ht : IsForward p α ha h₀ e t) (hw : IsWait p t w) :
    ∃ z : ForwardWait I, forwardOccurrence p α ha h₀ e z.tick = t ∧ z.wire p = w := by
  obtain ⟨j, rfl⟩ := forward_occurrence_exists p α ha h₀ e t ht
  obtain ⟨hl, hd⟩ := hw
  unfold nativeSchedule at hl
  rw [forwardOccurrence, Slice.through_at, through] at hl
  obtain ⟨b, i, rfl⟩ := (forward_live_prefix p α ha h₀ e (j.val + 1) w).mp hl
  have hs : ∃ z : ForwardWait I, z.tick = j ∧ z.wire p = .word b i := by
    fin_cases b
    · exact forward_addressed p α ha h₀ e j .first i hd
    · exact forward_addressed p α ha h₀ e j .second i hd
    · exact forward_addressed p α ha h₀ e j .third i hd
    · exact forward_addressed p α ha h₀ e j .fourth i hd
    · exact ⟨.spare j i, rfl, rfl⟩
  obtain ⟨z, hz, he⟩ := hs
  exact ⟨z, by rw [hz], he⟩

/-- Both ports of a forward SUM, and the port of a Fourier gate, are
present before the operation. -/
theorem forward_ports_live (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (t : Occurrence p (nativeSchedule p α ha h₀ e))
    (ht : IsForward p α ha h₀ e t) : ports p (operation p t) ⊆ live p (before p t) := by
  obtain ⟨j, rfl⟩ := forward_occurrence_exists p α ha h₀ e t ht
  intro w hw
  rw [forward_operation] at hw
  unfold nativeSchedule
  rw [forwardOccurrence, Slice.before_at, before]
  apply (forward_live_prefix p α ha h₀ e j.val w).mpr
  generalize (FactoryForwardClock.schedule I)[j.val] = q at hw
  rcases q with ⟨i, k⟩
  cases k <;> simp only [ports, Finset.mem_insert, Finset.mem_singleton] at hw
  all_goals first | exact ⟨_, i, hw⟩ | rcases hw with h | h <;> exact ⟨_, i, h⟩

/-- The weighted coupling grid acts on the first and third data words
and on the preliminary flags. Remaining live sites keep their own
word or record addresses. -/
inductive CouplingWait (I : Type) [Fintype I] [DecidableEq I] where
  | addressed (z : FactoryFrontierClock.CouplingSlot (I := I) p)
  | held (t : CouplingTick (I := I) p) (w : FactoryEarlyLifetimes.Word) (i : I)
  | record (t : CouplingTick (I := I) p) (w : FactoryCouplingRecordClock.Wire p I)

def CouplingWait.tick : CouplingWait p I → CouplingTick (I := I) p
  | .addressed z => z.tick
  | .held t .. | .record t _ => t

def CouplingWait.wire : CouplingWait p I → Wire p I
  | .addressed z => couplingPort p z.lane z.wire
  | .held _ .second i => .word 1 i
  | .held _ .spare i => .word 4 i
  | .record _ (.fourth i) => .word 3 i
  | .record _ (.nonflag j s) => .preliminary j s.val

private theorem coupling_addressed (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (t : CouplingTick (I := I) p) (i : I) (s : FlaggedCoupling.Port)
    (h : couplingPort p i s ∉ ports p (operation p (couplingOccurrence p α ha h₀ e t))) :
    ∃ z : CouplingWait p I, z.tick p = t ∧ z.wire p = couplingPort p i s := by
  rw [coupling_operation] at h
  have hd : i ≠ t.activeLane _ ∨ s ∉ ((t.activeGate _).addressed p).ports := by
    by_cases he : i = t.activeLane _
    · exact Or.inr fun hs => h (Finset.mem_image.mpr ⟨s, hs, by rw [he]⟩)
    · exact Or.inl he
  exact ⟨.addressed ⟨t, i, s, hd⟩, rfl, rfl⟩

theorem coupling_wait (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (t : Occurrence p (nativeSchedule p α ha h₀ e))
    (w : Wire p I) (ht : IsCoupling p α ha h₀ e t) (hw : IsWait p t w) :
    ∃ z : CouplingWait p I, couplingOccurrence p α ha h₀ e (z.tick p) = t ∧ z.wire p = w := by
  obtain ⟨j, rfl⟩ := coupling_occurrence_exists p α ha h₀ e t ht
  obtain ⟨hl, hd⟩ := hw
  unfold nativeSchedule at hl
  rw [couplingOccurrence, Slice.through_at, through] at hl
  have hready := (coupling_live_prefix p α ha h₀ e (j.position _ + 1) w).mp hl
  have hs : ∃ z : CouplingWait p I, z.tick p = j ∧ z.wire p = w := by
    cases w with
    | word b i =>
      fin_cases b
      · exact coupling_addressed p α ha h₀ e j i .data hd
      · exact ⟨.held j .second i, rfl, rfl⟩
      · exact coupling_addressed p α ha h₀ e j i .target hd
      · exact ⟨.record j (.fourth i), rfl, rfl⟩
      · exact ⟨.held j .spare i, rfl, rfl⟩
    | preliminary i s =>
      by_cases hf : s = PrivateRejectionFlags.flagSite p
      · subst s
        exact coupling_addressed p α ha h₀ e j i .reject hd
      · exact ⟨.record j (.nonflag i ⟨s, hf⟩), rfl, rfl⟩
    | paired _ _ => simp [ProgramStage.Ready] at hready
    | scratch _ => exact hready.elim
  obtain ⟨z, hz, he⟩ := hs
  exact ⟨z, by rw [hz], he⟩

theorem coupling_ports_live (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (t : Occurrence p (nativeSchedule p α ha h₀ e))
    (ht : IsCoupling p α ha h₀ e t) : ports p (operation p t) ⊆ live p (before p t) := by
  obtain ⟨j, rfl⟩ := coupling_occurrence_exists p α ha h₀ e t ht
  intro w hw
  rw [coupling_operation] at hw
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hw
  unfold nativeSchedule
  rw [couplingOccurrence, Slice.before_at, before]
  apply (coupling_live_prefix p α ha h₀ e (j.position _) _).mpr
  cases a <;> simp [couplingPort, ProgramStage.Ready]

variable {R : Type} [Fintype R] [DecidableEq R]

/-- The physical forward wait, with all later operations and the
complete unnormalized report. -/
noncomputable def ForwardWait.branch (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (z : ForwardWait I) (K : DitOp) (f : W) :
    Matrix (TailOutput R I p) R ℂ :=
  match z with
  | .addressed s => s.branch p α ha h₀ e K f
  | .spare j i => (FactoryEarlyLifetimes.Slot.headSpare j).branch p α ha h₀ e i K f

theorem ForwardWait.resolve [Nonempty I] (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (z : ForwardWait I) (K : DitOp) :
    ∃ r : LocatedFault p α ha h₀ e, ∀ f : W,
      z.branch (R := R) p α ha h₀ e K f = r.branch p f := by
  cases z with
  | addressed s =>
    obtain ⟨g, hg⟩ := s.resolve (R := R) p α ha h₀ e K
    exact ⟨.initialGate s.lane g, hg⟩
  | spare j i =>
    exact (FactoryEarlyLifetimes.Slot.headSpare j).resolve (R := R) p α ha h₀ e i K

/-- Execute the original coupling clock with only the named site's
identity replaced. -/
noncomputable def CouplingWait.branch (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (z : CouplingWait p I) (K : DitOp) (f : W) :
    Matrix (TailOutput R I p) R ℂ :=
  match z with
  | .addressed s => (FactoryFrontierClock.CouplingCut.idle s).branch p α ha h₀ e K f
  | .held t s i => (FactoryEarlyLifetimes.Slot.coupling t s).branch p α ha h₀ e i K f
  | .record t s => FactoryCouplingRecordClock.branch p α ha h₀ e t s K f

theorem CouplingWait.resolve [Nonempty I] (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (z : CouplingWait p I) (K : DitOp) :
    ∃ r : FactoryPrivateBankClock.Witness p α ha h₀ e, ∀ f : W,
      z.branch (R := R) p α ha h₀ e K f = r.branch p K f := by
  cases z with
  | addressed s =>
    obtain ⟨r, hr⟩ := (FactoryFrontierClock.CouplingCut.idle s).resolve_branch
      (R := R) p α ha h₀ e K
    exact ⟨.gate r, hr⟩
  | held t s i =>
    obtain ⟨r, hr⟩ := (FactoryEarlyLifetimes.Slot.coupling t s).resolve (R := R) p α ha h₀ e i K
    exact ⟨.gate r, hr⟩
  | record t s =>
    exact ⟨.earlyRecord (s.record p), FactoryCouplingRecordClock.branch_terminal p α ha h₀ e t s K⟩

end FTQCLean.AharonovBenOr.FactoryHeadCouplingCoverage
