/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.WireClock
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.PrivateBankClock

/-!
# Private bank waits at global native positions

The four allocation lists are actual contiguous native slices.
Their local initializer indices lift by adding the length of the
preceding schedule. Equal gate labels elsewhere are immaterial.
-/

open Matrix

namespace FTQCLean.AharonovBenOr.FactoryPrivateWireCoverage

open PreparedFactory
open PreparedFactory.Schedule (Step NativeSegments nativeSegments nativeSchedule)
open FactoryWireClock
open FactoryPrivateBankClock (Tick PreliminaryTick Wait HeldWait Witness)

variable {I : Type} [Fintype I] [DecidableEq I]
variable (p : ℕ) [Fact p.Prime]

local notation "W" => I → ZMod p
local notation "DitOp" => Matrix (ZMod p) (ZMod p) ℂ

def preCopySlice (s : NativeSegments p I) : Slice p (s.steps p) s.preCopyAlloc where
  prior := s.resources ++ s.forward
  suffix := s.preCopy ++ s.preWorkAlloc ++ s.preArithmetic ++ s.coupling ++ s.inverse ++
    s.finalCopyAlloc ++ s.finalCopy ++ s.finalWorkAlloc ++ s.finalArithmetic ++ s.scratch ++
    s.swap ++ s.delay ++ s.read
  split := by simp only [NativeSegments.steps, List.append_assoc]

def preWorkSlice (s : NativeSegments p I) : Slice p (s.steps p) s.preWorkAlloc where
  prior := s.resources ++ s.forward ++ s.preCopyAlloc ++ s.preCopy
  suffix := s.preArithmetic ++ s.coupling ++ s.inverse ++ s.finalCopyAlloc ++ s.finalCopy ++
    s.finalWorkAlloc ++ s.finalArithmetic ++ s.scratch ++ s.swap ++ s.delay ++ s.read
  split := by simp only [NativeSegments.steps, List.append_assoc]

def finalCopySlice (s : NativeSegments p I) : Slice p (s.steps p) s.finalCopyAlloc where
  prior := s.resources ++ s.forward ++ s.preCopyAlloc ++ s.preCopy ++ s.preWorkAlloc ++
    s.preArithmetic ++ s.coupling ++ s.inverse
  suffix := s.finalCopy ++ s.finalWorkAlloc ++ s.finalArithmetic ++ s.scratch ++ s.swap ++
    s.delay ++ s.read
  split := by simp only [NativeSegments.steps, List.append_assoc]

def finalWorkSlice (s : NativeSegments p I) : Slice p (s.steps p) s.finalWorkAlloc where
  prior := s.resources ++ s.forward ++ s.preCopyAlloc ++ s.preCopy ++ s.preWorkAlloc ++
    s.preArithmetic ++ s.coupling ++ s.inverse ++ s.finalCopyAlloc ++ s.finalCopy
  suffix := s.finalArithmetic ++ s.scratch ++ s.swap ++ s.delay ++ s.read
  split := by simp only [NativeSegments.steps, List.append_assoc]

private theorem preWork_steps (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) :
    (nativeSegments p α ha h₀ e).preWorkAlloc =
      (FactoryWorkspaceClock.allocationOrder (J := I) (A := I) p).map
        (fun s => Step.initializePreWorkspace s.1 s.2) := by
  simp [nativeSegments, FactoryWorkspaceClock.allocationOrder, List.map_flatMap, List.map_map,
    Function.comp_def]

private theorem finalWork_steps (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) :
    (nativeSegments p α ha h₀ e).finalWorkAlloc =
      (FactoryWorkspaceClock.allocationOrder (J := I) (A := Bool × I) p).map
        (fun s => Step.initializeFinalWorkspace s.1 s.2) := by
  simp [nativeSegments, FactoryWorkspaceClock.allocationOrder, List.map_flatMap, List.map_map,
    Function.comp_def]

private def index (t : Tick p I) : ℕ :=
  match t with
  | .inl (.copy j) => j.val
  | .inl (.workspace j) => j.val
  | .inr (.copy j) => j.val
  | .inr (.workspace j) => j.val

private def allocationBody (s : NativeSegments p I) : Tick p I → List (Step I p)
  | .inl (.copy _) => s.preCopyAlloc
  | .inl (.workspace _) => s.preWorkAlloc
  | .inr (.copy _) => s.finalCopyAlloc
  | .inr (.workspace _) => s.finalWorkAlloc

private def allocationSlice (s : NativeSegments p I) (t : Tick p I) :
    Slice p (s.steps p) (allocationBody p s t) :=
  match t with
  | .inl (.copy _) => preCopySlice p s
  | .inl (.workspace _) => preWorkSlice p s
  | .inr (.copy _) => finalCopySlice p s
  | .inr (.workspace _) => finalWorkSlice p s

private theorem index_lt (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (t : Tick p I) :
    index p t < (allocationBody p (nativeSegments p α ha h₀ e) t).length := by
  rcases t with (j | j) | (j | j)
  · simpa only [index, allocationBody, nativeSegments, List.length_map,
      FactoryCopyAllocationClock.targets] using j.isLt
  · simpa only [index, allocationBody, preWork_steps, List.length_map] using j.isLt
  · simpa only [index, allocationBody, nativeSegments, List.length_map,
      FactoryCopyAllocationClock.targets] using j.isLt
  · simpa only [index, allocationBody, finalWork_steps, List.length_map] using j.isLt

/-- An initializer tick in either private bank determines an exact
occurrence in the shared native clock, including its list offset. -/
noncomputable def occurrence (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (t : Tick p I) :
    Occurrence p (nativeSchedule p α ha h₀ e) :=
  (allocationSlice p (nativeSegments p α ha h₀ e) t).at p
    ⟨index p t, index_lt p α ha h₀ e t⟩

/-- Changing only the subsequent final arithmetic does not move any
private allocation tick. The result uses the new total circuit length. -/
noncomputable def occurrenceWithFinalArithmetic (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (newArithmetic : List (Step I p))
    (t : Tick p I) : Occurrence p
      (({ nativeSegments p α ha h₀ e with finalArithmetic := newArithmetic } :
        NativeSegments p I).steps p) := by
  let s := { nativeSegments p α ha h₀ e with finalArithmetic := newArithmetic }
  have hb : allocationBody p s t = allocationBody p (nativeSegments p α ha h₀ e) t := by
    rcases t with (j | j) | (j | j) <;> rfl
  exact (allocationSlice p s t).at p ⟨index p t, by rw [hb]; exact index_lt p α ha h₀ e t⟩

section

attribute [local irreducible] Schedule.nativeSegments

/-- The two final private allocation intervals of an arbitrary native schedule. -/
def IsFinalAllocation (s : NativeSegments p I) (j : Occurrence p (s.steps p)) : Prop :=
  (finalCopySlice p s).Contains p j ∨ (finalWorkSlice p s).Contains p j

/-- An arbitrary position in either of the unchanged paired
allocation intervals is an original copy/workspace tick. -/
theorem occurrenceWithFinalArithmetic_final_exists (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (newArithmetic : List (Step I p))
    (j : Occurrence p
      (({ nativeSegments p α ha h₀ e with finalArithmetic := newArithmetic } :
        NativeSegments p I).steps p))
    (h : IsFinalAllocation p
      { nativeSegments p α ha h₀ e with finalArithmetic := newArithmetic } j) :
    ∃ t : FactoryTailChronology.AllocationTick p I,
      occurrenceWithFinalArithmetic p α ha h₀ e newArithmetic (.inr t) = j := by
  let s := { nativeSegments p α ha h₀ e with finalArithmetic := newArithmetic }
  change (finalCopySlice p s).Contains p j ∨ (finalWorkSlice p s).Contains p j at h
  rcases h with h | h
  · obtain ⟨n, hn⟩ := (finalCopySlice p s).at_exists p j h
    have hn' : n.val < (FactoryCopyAllocationClock.targets (PairedReplacement.visits I)).length :=
      by simpa only [s, nativeSegments, List.length_map, FactoryCopyAllocationClock.targets]
        using n.isLt
    refine ⟨.copy ⟨n.val, hn'⟩, ?_⟩
    rw [← hn]
    exact Fin.ext rfl
  · obtain ⟨n, hn⟩ := (finalWorkSlice p s).at_exists p j h
    have hlen : s.finalWorkAlloc = (nativeSegments p α ha h₀ e).finalWorkAlloc := rfl
    have hn' : n.val <
        (FactoryWorkspaceClock.allocationOrder (J := I) (A := Bool × I) p).length :=
      by simpa only [hlen, finalWork_steps p α ha h₀ e, List.length_map] using n.isLt
    refine ⟨.workspace ⟨n.val, hn'⟩, ?_⟩
    rw [← hn]
    exact Fin.ext rfl

/-- Recompiling the later arithmetic keeps the actual allocator operation. -/
theorem occurrenceWithFinalArithmetic_operation (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (newArithmetic : List (Step I p))
    (t : Tick p I) :
    operation p (occurrenceWithFinalArithmetic p α ha h₀ e newArithmetic t) =
      operation p (occurrence p α ha h₀ e t) := by
  unfold nativeSchedule
  rcases t with (j | j) | (j | j) <;>
    rw [occurrenceWithFinalArithmetic, occurrence, Slice.operation_at, Slice.operation_at]
  all_goals rfl

/-- Both the immediately preceding initializer and the live inventory
are identical at the original tick, regardless of the new suffix. -/
theorem occurrenceWithFinalArithmetic_wait_iff (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (newArithmetic : List (Step I p))
    (t : Tick p I) (w : Wire p I) :
    IsWait p (occurrenceWithFinalArithmetic p α ha h₀ e newArithmetic t) w ↔
      IsWait p (occurrence p α ha h₀ e t) w := by
  have hthrough : through p (occurrenceWithFinalArithmetic p α ha h₀ e newArithmetic t) =
      through p (occurrence p α ha h₀ e t) := by
    unfold nativeSchedule
    rcases t with (j | j) | (j | j) <;>
      rw [occurrenceWithFinalArithmetic, occurrence, Slice.through_at, Slice.through_at]
    all_goals rfl
  unfold IsWait
  rw [occurrenceWithFinalArithmetic_operation, hthrough]

end

/-- The lifted position has the exact initializer on that lane/site. -/
theorem operation_occurrence (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (t : Tick p I) :
    operation p (occurrence p α ha h₀ e t) =
      (FactoryPrivateBankClock.initializer (e := e) p t).step p := by
  unfold nativeSchedule
  rcases t with (j | j) | (j | j)
  · rw [occurrence, Slice.operation_at]
    simp [operation, index, allocationBody, nativeSegments, FactoryPrivateBankClock.initializer,
      FactoryInitialization.Initializer.step]
  · rw [occurrence, Slice.operation_at]
    simp only [operation, index, allocationBody]
    rw [List.getElem_of_eq (preWork_steps p α ha h₀ e)]
    simp [FactoryPrivateBankClock.initializer, FactoryInitialization.Initializer.step]
  · rw [occurrence, Slice.operation_at]
    simp [operation, index, allocationBody, nativeSegments, FactoryPrivateBankClock.initializer,
      FactoryInitialization.Initializer.step]
  · rw [occurrence, Slice.operation_at]
    simp only [operation, index, allocationBody]
    rw [List.getElem_of_eq (finalWork_steps p α ha h₀ e)]
    simp [FactoryPrivateBankClock.initializer, FactoryInitialization.Initializer.step]

def preCopyWire : RepeatedExtraction.Site I I → Wire p I
  | (none, i) => .word 3 i
  | (some j, i) => .preliminary j (.raw (some i))

def finalCopyWire : RepeatedExtraction.Site (Bool × I) I → Wire p I
  | (none, i) => pairedSource p i
  | (some j, i) => .paired j (.raw (some i))

/-- Same wire names as the global quantum clock. A private copy
source occupies its original word address throughout the circuit. -/
def wire : Wait p I ⊕ HeldWait p I → Wire p I
  | .inl (.preliminaryCopy s) => preCopyWire p s.site
  | .inl (.preliminaryWorkspace s) => .preliminary s.site.1 s.site.2
  | .inl (.finalCopy s) => finalCopyWire p s.site
  | .inl (.finalWorkspace s) => .paired s.site.1 s.site.2
  | .inr (.preData _ .first i) => .word 0 i
  | .inr (.preData _ .third i) => .word 2 i
  | .inr (.preOther _ .second i) => .word 1 i
  | .inr (.preOther _ .spare i) => .word 4 i
  | .inr (.preFourth _ i) => .word 3 i
  | .inr (.finalData _ spare i) => .word (if spare then 4 else 0) i
  | .inr (.finalRecord _ (.fourth i)) => .word 3 i
  | .inr (.finalRecord _ (.preliminary j s)) => .preliminary j s
  | .inr (.finalProbe _ i) => pairedSource p i

private abbrev preLane := PrivateRejectionFlags.CompilerSite I p
private abbrev finalLane := PairedReplacement.LaneSite I p

private def rawPre (q : I × I) : Wire p I := .preliminary q.1 (.raw (some q.2))
private def rawFinal (q : I × (Bool × I)) : Wire p I := .paired q.1 (.raw (some q.2))
private def workPre (q : I × preLane (I := I) p) : Wire p I := .preliminary q.1 q.2
private def workFinal (q : I × finalLane (I := I) p) : Wire p I := .paired q.1 q.2

private noncomputable def preOrder : List (I × preLane (I := I) p) :=
  FactoryWorkspaceClock.allocationOrder p
private noncomputable def finalOrder : List (I × finalLane (I := I) p) :=
  FactoryWorkspaceClock.allocationOrder p

/-- The sites visited in the elapsed prefix of a segment of initializers. -/
private theorem allocated_map_take {A : Type} (order : List A) (f : A → Step I p)
    (address : A → Wire p I) (h : ∀ i, birth p (f i) = some (address i)) (n : ℕ) :
    allocated p ((order.map f).take n) = ((order.take n).map address).toFinset := by
  rw [← List.map_take, allocated, List.filterMap_map]
  exact congrArg List.toFinset (List.filterMap_eq_map_iff_forall_eq_some.mpr
    (fun i _ => h i))

private theorem resources_word_only (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) {w : Wire p I}
    (hw : w ∈ allocated p (nativeSegments p α ha h₀ e).resources) :
    ∃ b i, w = .word b i := by
  classical
  obtain ⟨g, hg, hb⟩ := (mem_allocated p).mp hw
  simp only [nativeSegments, List.mem_flatMap, List.mem_append, List.mem_map] at hg
  obtain ⟨b, _, (⟨i, _, rfl⟩ | ⟨j, _, rfl⟩) | ⟨u, _, rfl⟩⟩ := hg
  · refine ⟨b, i, ?_⟩
    split_ifs at hb <;> exact (Option.some.inj hb).symm
  · simp [birth] at hb
  · simp [birth] at hb

private theorem no_births_between_allocations (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) :
    let s := nativeSegments p α ha h₀ e
    allocated p s.forward = ∅ ∧ allocated p s.preCopy = ∅ ∧ allocated p s.preArithmetic = ∅ ∧
      allocated p s.coupling = ∅ ∧ allocated p s.inverse = ∅ ∧ allocated p s.finalCopy = ∅ := by
  simp [nativeSegments, allocated, birth, List.filterMap_flatMap, List.filterMap_map,
    Function.comp_def]

private theorem preCopy_births (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (n : ℕ) :
    allocated p ((nativeSegments p α ha h₀ e).preCopyAlloc.take n) =
      (((PrivateRejectionFlags.visits I).take n).map (rawPre p)).toFinset :=
  allocated_map_take p _ _ _ (fun _ => rfl) n

private theorem preWork_births (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (n : ℕ) :
    allocated p ((nativeSegments p α ha h₀ e).preWorkAlloc.take n) =
      (((preOrder (I := I) p).take n).map (workPre p)).toFinset := by
  rw [preWork_steps]
  exact allocated_map_take p _ _ _ (fun _ => rfl) n

private theorem finalCopy_births (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (n : ℕ) :
    allocated p ((nativeSegments p α ha h₀ e).finalCopyAlloc.take n) =
      (((PairedReplacement.visits I).take n).map (rawFinal p)).toFinset :=
  allocated_map_take p _ _ _ (fun _ => rfl) n

private theorem finalWork_births (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (n : ℕ) :
    allocated p ((nativeSegments p α ha h₀ e).finalWorkAlloc.take n) =
      (((finalOrder (I := I) p).take n).map (workFinal p)).toFinset := by
  rw [finalWork_steps]
  exact allocated_map_take p _ _ _ (fun _ => rfl) n

private noncomputable def targetOrder (t : Tick p I) : List (Wire p I) :=
  match t with
  | .inl (.copy _) => (PrivateRejectionFlags.visits I).map (rawPre p)
  | .inl (.workspace _) => (preOrder p).map (workPre p)
  | .inr (.copy _) => (PairedReplacement.visits I).map (rawFinal p)
  | .inr (.workspace _) => (finalOrder p).map (workFinal p)

private noncomputable def resident (words : Finset (Wire p I)) (t : Tick p I) : Finset (Wire p I) :=
  let preRaw := ((PrivateRejectionFlags.visits I).map (rawPre p)).toFinset
  let preWork := ((preOrder (I := I) p).map (workPre p)).toFinset
  let finalRaw := ((PairedReplacement.visits I).map (rawFinal p)).toFinset
  match t with
  | .inl (.copy _) => words
  | .inl (.workspace _) => words ∪ preRaw
  | .inr (.copy _) => words ∪ preRaw ∪ preWork
  | .inr (.workspace _) => words ∪ preRaw ∪ preWork ∪ finalRaw

private theorem allocated_prefix (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (t : Tick p I) (n : ℕ) :
    let s := nativeSegments p α ha h₀ e
    allocated p ((allocationSlice p s t).prior ++ (allocationBody p s t).take n) =
      BankAllocationClock.live (resident p (allocated p s.resources) t) (targetOrder p t) n := by
  have hn := no_births_between_allocations p α ha h₀ e
  dsimp only at hn ⊢
  obtain ⟨hf, hc, hp, hcouple, hinv, hfinal⟩ := hn
  have hpre := preCopy_births p α ha h₀ e (nativeSegments p α ha h₀ e).preCopyAlloc.length
  have hwork := preWork_births p α ha h₀ e (nativeSegments p α ha h₀ e).preWorkAlloc.length
  have hraw := finalCopy_births p α ha h₀ e
    (nativeSegments p α ha h₀ e).finalCopyAlloc.length
  have hpl : (nativeSegments p α ha h₀ e).preCopyAlloc.length =
      (PrivateRejectionFlags.visits I).length := List.length_map _
  have hfl : (nativeSegments p α ha h₀ e).finalCopyAlloc.length =
      (PairedReplacement.visits I).length := List.length_map _
  rw [List.take_length, hpl, List.take_length] at hpre
  rw [List.take_length, hfl, List.take_length] at hraw
  have hlen : (nativeSegments p α ha h₀ e).preWorkAlloc.length = (preOrder (I := I) p).length := by
    rw [preWork_steps, List.length_map]
    rfl
  rw [List.take_length, hlen, List.take_length] at hwork
  rcases t with (j | j) | (j | j)
  · simp only [allocationSlice, preCopySlice, allocationBody, allocated_append, hf,
      Finset.union_empty, preCopy_births, resident, targetOrder, BankAllocationClock.live,
      ← List.map_take]
  · simp only [allocationSlice, preWorkSlice, allocationBody, allocated_append, hf, hc,
      Finset.union_empty, preWork_births, resident, targetOrder, BankAllocationClock.live,
      ← List.map_take]
    rw [hpre]
  · simp only [allocationSlice, finalCopySlice, allocationBody, allocated_append, hf, hc, hp,
      hcouple, hinv, Finset.union_empty, finalCopy_births, resident, targetOrder,
      BankAllocationClock.live, ← List.map_take]
    rw [hpre,
      hwork]
  · simp only [allocationSlice, finalWorkSlice, allocationBody, allocated_append, hf, hc, hp,
      hcouple, hinv, hfinal, Finset.union_empty, finalWork_births, resident, targetOrder,
      BankAllocationClock.live, ← List.map_take]
    rw [hpre,
      hwork, hraw]

private theorem allocated_before (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (t : Tick p I) :
    allocated p (before p (occurrence p α ha h₀ e t)) =
      BankAllocationClock.live
        (resident p (allocated p (nativeSegments p α ha h₀ e).resources) t)
        (targetOrder p t) (index p t) := by
  unfold nativeSchedule
  rw [occurrence, Slice.before_at]
  exact allocated_prefix p α ha h₀ e t (index p t)

private theorem allocated_through (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (t : Tick p I) :
    allocated p (through p (occurrence p α ha h₀ e t)) =
      BankAllocationClock.live
        (resident p (allocated p (nativeSegments p α ha h₀ e).resources) t)
        (targetOrder p t) (index p t + 1) := by
  unfold nativeSchedule
  rw [occurrence, Slice.through_at]
  exact allocated_prefix p α ha h₀ e t (index p t + 1)

private theorem target_lt (t : Tick p I) : index p t < (targetOrder p t).length := by
  rcases t with (j | j) | (j | j)
  · simpa only [index, targetOrder, FactoryCopyAllocationClock.targets, List.length_map]
      using j.isLt
  · simpa only [index, targetOrder, preOrder, List.length_map] using j.isLt
  · simpa only [index, targetOrder, FactoryCopyAllocationClock.targets, List.length_map]
      using j.isLt
  · simpa only [index, targetOrder, finalOrder, List.length_map] using j.isLt

private theorem target_nodup (t : Tick p I) : (targetOrder p t).Nodup := by
  rcases t with (j | j) | (j | j)
  · exact PrivateRejectionFlags.visits_nodup.map (by
      rintro ⟨a, b⟩ ⟨c, d⟩ h
      simpa [rawPre] using h)
  · exact (FactoryWorkspaceClock.allocationOrder_nodup p).map (by
      rintro ⟨a, b⟩ ⟨c, d⟩ h
      simpa [workPre] using h)
  · exact (Finset.nodup_toList _).map (by
      rintro ⟨a, b⟩ ⟨c, d⟩ h
      simpa [rawFinal] using h)
  · exact (FactoryWorkspaceClock.allocationOrder_nodup p).map (by
      rintro ⟨a, b⟩ ⟨c, d⟩ h
      simpa [workFinal] using h)

private theorem born_and_ports (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (t : Tick p I) :
    let w := (targetOrder p t)[index p t]'(target_lt p t)
    birth p (operation p (occurrence p α ha h₀ e t)) = some w ∧
      ports p (operation p (occurrence p α ha h₀ e t)) = {w} := by
  rw [operation_occurrence]
  rcases t with (j | j) | (j | j) <;>
    simp [FactoryPrivateBankClock.initializer, FactoryInitialization.Initializer.step,
      birth, ports, targetOrder, index, preOrder, finalOrder, rawPre, workPre, rawFinal, workFinal]

private theorem not_resident (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (t : Tick p I) {w : Wire p I}
    (hw : w ∈ targetOrder p t) :
    w ∉ resident p (allocated p (nativeSegments p α ha h₀ e).resources) t := by
  let words := allocated p (nativeSegments p α ha h₀ e).resources
  change w ∉ resident p words t
  have hword : ∀ i j, Wire.preliminary (p := p) i j ∉ words := by
    intro i j h
    obtain ⟨b, k, he⟩ := resources_word_only p α ha h₀ e h
    cases he
  have hfinal : ∀ i j, Wire.paired (p := p) i j ∉ words := by
    intro i j h
    obtain ⟨b, k, he⟩ := resources_word_only p α ha h₀ e h
    cases he
  rcases t with (j | j) | (j | j)
  · obtain ⟨q, _, rfl⟩ := List.mem_map.mp hw
    exact hword _ _
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hw
    have hnon := FactoryWorkspaceClock.allocationOrder_noncopy p hq
    simp only [resident, workPre, Finset.mem_union, List.mem_toFinset]
    rintro (h | h)
    · exact hword _ _ h
    · obtain ⟨v, _, hv⟩ := List.mem_map.mp h
      have hs : (.raw (some v.2) : preLane (I := I) p) = q.2 := by
        simpa only [rawPre, Wire.preliminary.injEq] using (Wire.preliminary.inj hv).2
      rw [← hs] at hnon
      cases hnon
  · obtain ⟨q, _, rfl⟩ := List.mem_map.mp hw
    simp only [resident, rawFinal, Finset.mem_union, List.mem_toFinset]
    rintro ((h | h) | h)
    · exact hfinal _ _ h
    · obtain ⟨v, _, hv⟩ := List.mem_map.mp h
      cases hv
    · obtain ⟨v, _, hv⟩ := List.mem_map.mp h
      cases hv
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hw
    have hnon := FactoryWorkspaceClock.allocationOrder_noncopy p hq
    simp only [resident, workFinal, Finset.mem_union, List.mem_toFinset]
    rintro (((h | h) | h) | h)
    · exact hfinal _ _ h
    · obtain ⟨v, _, hv⟩ := List.mem_map.mp h
      cases hv
    · obtain ⟨v, _, hv⟩ := List.mem_map.mp h
      cases hv
    · obtain ⟨v, _, hv⟩ := List.mem_map.mp h
      have hs : (.raw (some v.2) : finalLane (I := I) p) = q.2 :=
        (Wire.paired.inj hv).2
      rw [← hs] at hnon
      cases hnon

private theorem retired_prefix (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (t : Tick p I) (n : ℕ) :
    let s := nativeSegments p α ha h₀ e
    retired p ((allocationSlice p s t).prior ++ (allocationBody p s t).take n) = ∅ := by
  classical
  let s := nativeSegments p α ha h₀ e
  have hr : retired p ((allocationSlice p s t).prior ++ allocationBody p s t) = ∅ := by
    rcases t with (j | j) | (j | j) <;>
      simp only [s, allocationSlice, preCopySlice, preWorkSlice, finalCopySlice, finalWorkSlice,
        allocationBody, nativeSegments, retired, List.filterMap_append, List.filterMap_flatMap,
        List.filterMap_map, Function.comp_def, apply_ite] <;> simp [retirement]
  ext w
  simp only [Finset.notMem_empty, iff_false]
  intro hm
  obtain ⟨g, hg, he⟩ := (mem_retired p).mp hm
  have hg' := List.mem_append.mp hg
  have hbad : w ∈ retired p ((allocationSlice p s t).prior ++ allocationBody p s t) :=
    (mem_retired p).mpr ⟨g, List.mem_append.mpr (hg'.imp id List.mem_of_mem_take), he⟩
  simp [hr] at hbad

/-- At every private allocation occurrence the sole native port is
the intended new site. It was never allocated in the prior prefix
and is live immediately after this visit. -/
theorem initializer_fresh_singleton (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (t : Tick p I) :
    let j := occurrence p α ha h₀ e t
    ∃ w, birth p (operation p j) = some w ∧ ports p (operation p j) = {w} ∧
      w ∉ allocated p (before p j) ∧ w ∈ live p (through p j) := by
  let w := (targetOrder p t)[index p t]'(target_lt p t)
  have hmem : w ∈ targetOrder p t := List.getElem_mem (target_lt p t)
  have ⟨hb, hp⟩ := born_and_ports p α ha h₀ e t
  have hret : retired p (through p (occurrence p α ha h₀ e t)) = ∅ := by
    unfold nativeSchedule
    rw [occurrence, Slice.through_at]
    exact retired_prefix p α ha h₀ e t (index p t + 1)
  refine ⟨w, hb, hp, ?_, ?_⟩
  · rw [allocated_before]
    simp only [BankAllocationClock.live, Finset.mem_union, List.mem_toFinset]
    rintro (h | h)
    · exact not_resident p α ha h₀ e t hmem h
    · obtain ⟨i, hi, he⟩ := List.mem_take_iff_getElem.mp h
      have hEq := (target_nodup p t).eq_of_getElem_eq (by omega) (target_lt p t) he
      omega
  · rw [live, hret, Finset.sdiff_empty, through_eq]
    exact (mem_allocated p).mpr ⟨_, List.mem_append_right _ (by simp), hb⟩

private theorem preCopy_birth_scope (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I)
    (t : Fin (FactoryCopyAllocationClock.targets (PrivateRejectionFlags.visits I)).length)
    (w : Wire p I)
    (hw : w ∈ allocated p (through p (occurrence p α ha h₀ e (.inl (.copy t))))) :
    (∃ b i, w = .word b i) ∨
      ∃ q ∈ (PrivateRejectionFlags.visits I).take (t.val + 1),
        w = .preliminary q.1 (.raw (some q.2)) := by
  rw [allocated_through] at hw
  simp only [BankAllocationClock.live, resident, targetOrder, index, ← List.map_take,
    Finset.mem_union, List.mem_toFinset] at hw
  rcases hw with h | h
  · exact .inl (resources_word_only p α ha h₀ e h)
  · obtain ⟨q, hq, he⟩ := List.mem_map.mp h
    exact .inr ⟨q, hq, he.symm⟩

/-- Beginning of the preliminary copy-target initializer list. -/
noncomputable def preCopyStart (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) : ℕ :=
  (preCopySlice p (nativeSegments p α ha h₀ e)).prior.length

/-- Every actual position in this native interval has a local
offset in the preliminary copy initializer list. -/
theorem preCopy_occurrence_exists (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (j : Occurrence p (nativeSchedule p α ha h₀ e))
    (lo : preCopyStart p α ha h₀ e ≤ j.val)
    (hi : j.val < preCopyStart p α ha h₀ e + (PrivateRejectionFlags.visits I).length) :
    ∃ t : Fin (FactoryCopyAllocationClock.targets (PrivateRejectionFlags.visits I)).length,
      occurrence p α ha h₀ e (.inl (.copy t)) = j := by
  refine ⟨⟨j.val - preCopyStart p α ha h₀ e, ?_⟩, ?_⟩
  · rw [FactoryCopyAllocationClock.targets, List.length_map]
    omega
  · apply Fin.ext
    change preCopyStart p α ha h₀ e + (j.val - preCopyStart p α ha h₀ e) = j.val
    omega

/-- Complete reverse lift for every live disjoint wait during raw
preliminary allocation, including a source, a partially resident
copy lane, or another already prepared resource word. -/
theorem preCopy_wait_complete (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I)
    (t : Fin (FactoryCopyAllocationClock.targets (PrivateRejectionFlags.visits I)).length)
    (w : Wire p I) (hw : IsWait p (occurrence p α ha h₀ e (.inl (.copy t))) w) :
    ∃ z : Wait p I ⊕ HeldWait p I,
      z.elim (Wait.tick p) (HeldWait.tick p) = .inl (.copy t) ∧ wire p z = w := by
  rcases preCopy_birth_scope p α ha h₀ e t w (Finset.mem_sdiff.mp hw.1).1 with
    ⟨b, i, rfl⟩ | ⟨⟨j, i⟩, hq, rfl⟩
  · fin_cases b
    · exact ⟨.inr (.preData (.copy t) .first i), rfl, rfl⟩
    · exact ⟨.inr (.preOther (.copy t) .second i), rfl, rfl⟩
    · exact ⟨.inr (.preData (.copy t) .third i), rfl, rfl⟩
    · have hLive : (none, i) ∈ BankAllocationClock.live FactoryCopyAllocationClock.sources
          (FactoryCopyAllocationClock.targets (PrivateRejectionFlags.visits I)) (t.val + 1) :=
        Finset.mem_union_left _ (by simp [FactoryCopyAllocationClock.sources])
      have hd : (none, i) ≠ (FactoryCopyAllocationClock.targets
          (PrivateRejectionFlags.visits I))[t.val] := by
        simp [FactoryCopyAllocationClock.targets]
      exact ⟨.inl (.preliminaryCopy ⟨t, (none, i), hLive, hd⟩), rfl, rfl⟩
    · exact ⟨.inr (.preOther (.copy t) .spare i), rfl, rfl⟩
  · have hLive : (some j, i) ∈ BankAllocationClock.live FactoryCopyAllocationClock.sources
        (FactoryCopyAllocationClock.targets (PrivateRejectionFlags.visits I)) (t.val + 1) := by
      apply Finset.mem_union_right
      apply List.mem_toFinset.mpr
      change (some j, i) ∈ ((PrivateRejectionFlags.visits I).map
        (fun q => (some q.1, q.2))).take (t.val + 1)
      rw [← List.map_take]
      exact List.mem_map.mpr ⟨(j, i), hq, rfl⟩
    have hd : (some j, i) ≠
        (FactoryCopyAllocationClock.targets (PrivateRejectionFlags.visits I))[t.val] := by
      intro he
      apply hw.2
      rw [operation_occurrence]
      have hh := congrArg (preCopyWire p) he
      simpa [FactoryCopyAllocationClock.targets, preCopyWire, FactoryPrivateBankClock.initializer,
        FactoryInitialization.Initializer.step, ports] using hh
    exact ⟨.inl (.preliminaryCopy ⟨t, (some j, i), hLive, hd⟩), rfl, rfl⟩

/-- A local allocation descriptor with the specified native tick and physical wire. -/
abbrev Describes (t : Tick p I) (w : Wire p I) : Prop :=
  ∃ z : Wait p I ⊕ HeldWait p I,
    z.elim (Wait.tick p) (HeldWait.tick p) = t ∧ wire p z = w

omit [DecidableEq I] in
private theorem raw_is_copied {A : Type} [Fintype A] (j : I) (a : A) :
    (j, .raw (some a)) ∈ FactoryWorkspaceClock.copiedSites (J := I) (A := A) p := by
  rw [FactoryWorkspaceClock.copiedSites, Finset.mem_filter]
  exact ⟨Finset.mem_univ _, rfl⟩

private theorem local_disjoint {A : Type} (order : List A) (site : A)
    (address : A → Wire p I) (t : Fin order.length)
    (g : Step I p) (hp : ports p g = {address order[t.val]})
    (hw : address site ∉ ports p g) : site ≠ order[t.val] := by
  rintro rfl
  exact hw (hp ▸ Finset.mem_singleton_self _)

private theorem preWork_bank_wait (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I)
    (t : Fin (preOrder (I := I) p).length) (s : I × preLane (I := I) p)
    (hl : s ∈ BankAllocationClock.live (FactoryWorkspaceClock.copiedSites p)
      (preOrder p) (t.val + 1))
    (hd : workPre p s ∉ ports p (operation p (occurrence p α ha h₀ e (.inl (.workspace t))))) :
    Describes p (.inl (.workspace t)) (workPre p s) := by
  have hp := (born_and_ports p α ha h₀ e (.inl (.workspace t))).2
  simp only [targetOrder, index, List.getElem_map] at hp
  exact ⟨.inl (.preliminaryWorkspace ⟨t, s, hl, local_disjoint p _ s _ t _ hp hd⟩), rfl, rfl⟩

/-- Reverse the preliminary workspace clock, including resident raw
copies, workspace sites allocated in the prefix, and held words. -/
theorem preWorkspace_wait_complete (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I)
    (t : Fin (FactoryWorkspaceClock.allocationOrder (J := I) (A := I) p).length)
    (w : Wire p I) (hw : IsWait p (occurrence p α ha h₀ e (.inl (.workspace t))) w) :
    Describes p (.inl (.workspace t)) w := by
  have hl := (Finset.mem_sdiff.mp hw.1).1
  rw [allocated_through] at hl
  simp only [BankAllocationClock.live, resident, targetOrder, index, ← List.map_take,
    Finset.mem_union, List.mem_toFinset] at hl
  rcases hl with (h | h) | h
  · obtain ⟨b, i, rfl⟩ := resources_word_only p α ha h₀ e h
    fin_cases b
    · exact ⟨.inr (.preData (.workspace t) .first i), rfl, rfl⟩
    · exact ⟨.inr (.preOther (.workspace t) .second i), rfl, rfl⟩
    · exact ⟨.inr (.preData (.workspace t) .third i), rfl, rfl⟩
    · exact ⟨.inr (.preFourth t i), rfl, rfl⟩
    · exact ⟨.inr (.preOther (.workspace t) .spare i), rfl, rfl⟩
  · obtain ⟨⟨j, a⟩, _, rfl⟩ := List.mem_map.mp h
    exact preWork_bank_wait p α ha h₀ e t (j, .raw (some a))
      (Finset.mem_union_left _ (raw_is_copied p j a)) hw.2
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h
    exact preWork_bank_wait p α ha h₀ e t s
      (Finset.mem_union_right _ (List.mem_toFinset.mpr hs)) hw.2

/-- Reverse the paired raw allocation clock for original sources,
resident copy labels, retained records, and held data words. -/
theorem finalCopy_wait_complete (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I)
    (t : Fin (FactoryCopyAllocationClock.targets (PairedReplacement.visits I)).length)
    (w : Wire p I) (hw : IsWait p (occurrence p α ha h₀ e (.inr (.copy t))) w) :
    Describes p (.inr (.copy t)) w := by
  have hl := (Finset.mem_sdiff.mp hw.1).1
  rw [allocated_through] at hl
  simp only [BankAllocationClock.live, resident, targetOrder, index, ← List.map_take,
    Finset.mem_union, List.mem_toFinset] at hl
  have source (a : Bool × I) : Describes p (.inr (.copy t)) (pairedSource p a) := by
    have hLive : (none, a) ∈ BankAllocationClock.live FactoryCopyAllocationClock.sources
        (FactoryCopyAllocationClock.targets (PairedReplacement.visits I)) (t.val + 1) :=
      Finset.mem_union_left _ (by simp [FactoryCopyAllocationClock.sources])
    have hd : (none, a) ≠
        (FactoryCopyAllocationClock.targets (PairedReplacement.visits I))[t.val] := by
      simp [FactoryCopyAllocationClock.targets]
    exact ⟨.inl (.finalCopy ⟨t, (none, a), hLive, hd⟩), rfl, rfl⟩
  rcases hl with ((h | h) | h) | h
  · obtain ⟨b, i, rfl⟩ := resources_word_only p α ha h₀ e h
    fin_cases b
    · exact ⟨.inr (.finalData (.copy t) false i), rfl, rfl⟩
    · exact source (false, i)
    · exact source (true, i)
    · exact ⟨.inr (.finalRecord (.copy t) (.fourth i)), rfl, rfl⟩
    · exact ⟨.inr (.finalData (.copy t) true i), rfl, rfl⟩
  · obtain ⟨⟨j, a⟩, _, rfl⟩ := List.mem_map.mp h
    exact ⟨.inr (.finalRecord (.copy t) (.preliminary j (.raw (some a)))), rfl, rfl⟩
  · obtain ⟨⟨j, s⟩, _, rfl⟩ := List.mem_map.mp h
    exact ⟨.inr (.finalRecord (.copy t) (.preliminary j s)), rfl, rfl⟩
  · obtain ⟨⟨j, a⟩, hs, rfl⟩ := List.mem_map.mp h
    have hLive : (some j, a) ∈ BankAllocationClock.live FactoryCopyAllocationClock.sources
        (FactoryCopyAllocationClock.targets (PairedReplacement.visits I)) (t.val + 1) := by
      apply Finset.mem_union_right
      apply List.mem_toFinset.mpr
      change (some j, a) ∈ ((PairedReplacement.visits I).map
        (fun q => (some q.1, q.2))).take (t.val + 1)
      rw [← List.map_take]
      exact List.mem_map.mpr ⟨(j, a), hs, rfl⟩
    have hp := (born_and_ports p α ha h₀ e (.inr (.copy t))).2
    simp only [targetOrder, index, List.getElem_map] at hp
    have hp' : ports p (operation p (occurrence p α ha h₀ e (.inr (.copy t)))) =
        {finalCopyWire p
          (FactoryCopyAllocationClock.targets (PairedReplacement.visits I))[t.val]} := by
      simpa only [FactoryCopyAllocationClock.targets, List.getElem_map, finalCopyWire, rawFinal]
        using hp
    exact ⟨.inl (.finalCopy ⟨t, (some j, a), hLive,
      local_disjoint p _ _ _ t _ hp' hw.2⟩), rfl, rfl⟩

private theorem finalWork_bank_wait (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I)
    (t : Fin (finalOrder (I := I) p).length) (s : I × finalLane (I := I) p)
    (hl : s ∈ BankAllocationClock.live (FactoryWorkspaceClock.copiedSites p)
      (finalOrder p) (t.val + 1))
    (hd : workFinal p s ∉ ports p (operation p (occurrence p α ha h₀ e (.inr (.workspace t))))) :
    Describes p (.inr (.workspace t)) (workFinal p s) := by
  have hp := (born_and_ports p α ha h₀ e (.inr (.workspace t))).2
  simp only [targetOrder, index, List.getElem_map] at hp
  exact ⟨.inl (.finalWorkspace ⟨t, s, hl, local_disjoint p _ s _ t _ hp hd⟩), rfl, rfl⟩

/-- Reverse the paired workspace clock. The original probes remain
distinct from the bank copy labels. -/
theorem finalWorkspace_wait_complete (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I)
    (t : Fin (FactoryWorkspaceClock.allocationOrder (J := I) (A := Bool × I) p).length)
    (w : Wire p I) (hw : IsWait p (occurrence p α ha h₀ e (.inr (.workspace t))) w) :
    Describes p (.inr (.workspace t)) w := by
  have hl := (Finset.mem_sdiff.mp hw.1).1
  rw [allocated_through] at hl
  simp only [BankAllocationClock.live, resident, targetOrder, index, ← List.map_take,
    Finset.mem_union, List.mem_toFinset] at hl
  rcases hl with (((h | h) | h) | h) | h
  · obtain ⟨b, i, rfl⟩ := resources_word_only p α ha h₀ e h
    fin_cases b
    · exact ⟨.inr (.finalData (.workspace t) false i), rfl, rfl⟩
    · exact ⟨.inr (.finalProbe t (false, i)), rfl, rfl⟩
    · exact ⟨.inr (.finalProbe t (true, i)), rfl, rfl⟩
    · exact ⟨.inr (.finalRecord (.workspace t) (.fourth i)), rfl, rfl⟩
    · exact ⟨.inr (.finalData (.workspace t) true i), rfl, rfl⟩
  · obtain ⟨⟨j, a⟩, _, rfl⟩ := List.mem_map.mp h
    exact ⟨.inr (.finalRecord (.workspace t) (.preliminary j (.raw (some a)))), rfl, rfl⟩
  · obtain ⟨⟨j, s⟩, _, rfl⟩ := List.mem_map.mp h
    exact ⟨.inr (.finalRecord (.workspace t) (.preliminary j s)), rfl, rfl⟩
  · obtain ⟨⟨j, a⟩, _, rfl⟩ := List.mem_map.mp h
    exact finalWork_bank_wait p α ha h₀ e t (j, .raw (some a))
      (Finset.mem_union_left _ (raw_is_copied p j a)) hw.2
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h
    exact finalWork_bank_wait p α ha h₀ e t s
      (Finset.mem_union_right _ (List.mem_toFinset.mpr hs)) hw.2

/-- Every global wait at a private allocation resolves to the exact
local phase, tick and physical wire. -/
theorem wait_complete (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (t : Tick p I) (w : Wire p I)
    (hw : IsWait p (occurrence p α ha h₀ e t) w) : Describes p t w := by
  rcases t with (j | j) | (j | j)
  · exact preCopy_wait_complete p α ha h₀ e j w hw
  · exact preWorkspace_wait_complete p α ha h₀ e j w hw
  · exact finalCopy_wait_complete p α ha h₀ e j w hw
  · exact finalWorkspace_wait_complete p α ha h₀ e j w hw

/-- Membership in one of the four private allocation intervals, using
only the native list boundaries and the global occurrence index. -/
def IsPrivateAllocation (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I)
    (j : Occurrence p (nativeSchedule p α ha h₀ e)) : Prop :=
  let s := nativeSegments p α ha h₀ e
  (preCopySlice p s).Contains p j ∨ (preWorkSlice p s).Contains p j ∨
    (finalCopySlice p s).Contains p j ∨ (finalWorkSlice p s).Contains p j

/-- Each occurrence in a private allocation interval has its original
local tick. This recovers the index without matching gate labels. -/
theorem occurrence_exists (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I)
    (j : Occurrence p (nativeSchedule p α ha h₀ e))
    (h : IsPrivateAllocation p α ha h₀ e j) :
    ∃ t : Tick p I, occurrence p α ha h₀ e t = j := by
  let s := nativeSegments p α ha h₀ e
  rcases h with hc | hw | hc | hw
  · have hl : s.preCopyAlloc.length =
        (FactoryCopyAllocationClock.targets (PrivateRejectionFlags.visits I)).length := by
      simp only [s, nativeSegments, FactoryCopyAllocationClock.targets, List.length_map]
    let t : Fin (FactoryCopyAllocationClock.targets (PrivateRejectionFlags.visits I)).length :=
      ⟨j.val - (preCopySlice p s).prior.length, by
        rw [← hl]
        exact Nat.sub_lt_left_of_lt_add hc.1 hc.2⟩
    refine ⟨.inl (.copy t), Fin.ext ?_⟩
    change (preCopySlice p s).prior.length + t.val = j.val
    exact Nat.add_sub_of_le hc.1
  · have hl : s.preWorkAlloc.length = (preOrder (I := I) p).length := by
      dsimp only [s]
      rw [preWork_steps, List.length_map]
      rfl
    let t : Fin (preOrder (I := I) p).length :=
      ⟨j.val - (preWorkSlice p s).prior.length, by
        rw [← hl]
        exact Nat.sub_lt_left_of_lt_add hw.1 hw.2⟩
    refine ⟨.inl (.workspace t), Fin.ext ?_⟩
    change (preWorkSlice p s).prior.length + t.val = j.val
    exact Nat.add_sub_of_le hw.1
  · have hl : s.finalCopyAlloc.length =
        (FactoryCopyAllocationClock.targets (PairedReplacement.visits I)).length := by
      simp only [s, nativeSegments, FactoryCopyAllocationClock.targets, List.length_map]
    let t : Fin (FactoryCopyAllocationClock.targets (PairedReplacement.visits I)).length :=
      ⟨j.val - (finalCopySlice p s).prior.length, by
        rw [← hl]
        exact Nat.sub_lt_left_of_lt_add hc.1 hc.2⟩
    refine ⟨.inr (.copy t), Fin.ext ?_⟩
    change (finalCopySlice p s).prior.length + t.val = j.val
    exact Nat.add_sub_of_le hc.1
  · have hl : s.finalWorkAlloc.length = (finalOrder (I := I) p).length := by
      dsimp only [s]
      rw [finalWork_steps, List.length_map]
      rfl
    let t : Fin (finalOrder (I := I) p).length :=
      ⟨j.val - (finalWorkSlice p s).prior.length, by
        rw [← hl]
        exact Nat.sub_lt_left_of_lt_add hw.1 hw.2⟩
    refine ⟨.inr (.workspace t), Fin.ext ?_⟩
    change (finalWorkSlice p s).prior.length + t.val = j.val
    exact Nat.add_sub_of_le hw.1

/-- Any position in a private allocation interval has exactly one
active port, and it is the newly allocated live site. -/
theorem private_occurrence_fresh_singleton (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I)
    (j : Occurrence p (nativeSchedule p α ha h₀ e))
    (h : IsPrivateAllocation p α ha h₀ e j) :
    ∃ w, birth p (operation p j) = some w ∧ ports p (operation p j) = {w} ∧
      w ∉ allocated p (before p j) ∧ w ∈ live p (through p j) := by
  obtain ⟨t, rfl⟩ := occurrence_exists p α ha h₀ e j h
  exact initializer_fresh_singleton p α ha h₀ e t

/-- The reverse lift at any global private allocation position
recovers the local descriptor with the same occurrence and wire. -/
theorem wait_at_occurrence (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I)
    (j : Occurrence p (nativeSchedule p α ha h₀ e)) (w : Wire p I)
    (h : IsPrivateAllocation p α ha h₀ e j) (hw : IsWait p j w) :
    ∃ z : Wait p I ⊕ HeldWait p I,
      occurrence p α ha h₀ e (z.elim (Wait.tick p) (HeldWait.tick p)) = j ∧ wire p z = w := by
  obtain ⟨t, ht⟩ := occurrence_exists p α ha h₀ e j h
  obtain ⟨z, hz, hwire⟩ := wait_complete p α ha h₀ e t w (ht.symm ▸ hw)
  exact ⟨z, by rw [hz, ht], hwire⟩

variable {R : Type} [Fintype R] [DecidableEq R]

/-- The position-indexed form of the private allocation certificate.
The report identities still use the exact physical allocation branches. -/
theorem coverage_at [Nonempty I] (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (z : Wait p I ⊕ HeldWait p I)
    (K : DitOp) :
    let t := z.elim (Wait.tick p) (HeldWait.tick p)
    ∃ v : Witness p α ha h₀ e,
      operation p (occurrence p α ha h₀ e t) =
        (FactoryPrivateBankClock.initializer (e := e) p t).step p ∧
      ∀ f : W, (match z with
        | .inl b => b.branch (R := R) p α ha h₀ e K f
        | .inr h => h.branch (R := R) p α ha h₀ e K f) = v.branch p K f := by
  obtain ⟨v, _, hv⟩ := FactoryPrivateBankClock.coverage (R := R) p z α ha h₀ e K
  exact ⟨v, operation_occurrence p α ha h₀ e _, hv⟩

/-- The allocated private copy and arithmetic segments. -/
inductive ProgramStage where
  | preCopy | prePredicate | finalCopy | finalPredicate
  deriving DecidableEq

def ProgramStage.body (s : NativeSegments p I) : ProgramStage → List (Step I p)
  | .preCopy => s.preCopy
  | .prePredicate => s.preArithmetic
  | .finalCopy => s.finalCopy
  | .finalPredicate => s.finalArithmetic

/-- The gate lists in their original global positions and with their
actual allocation prefixes. -/
def ProgramStage.slice (s : NativeSegments p I) (g : ProgramStage) :
    Slice p (s.steps p) (g.body p s) :=
  match g with
  | .preCopy =>
    ⟨s.resources ++ s.forward ++ s.preCopyAlloc,
      s.preWorkAlloc ++ s.preArithmetic ++ s.coupling ++ s.inverse ++ s.finalCopyAlloc ++
        s.finalCopy ++ s.finalWorkAlloc ++ s.finalArithmetic ++ s.scratch ++ s.swap ++
        s.delay ++ s.read,
      by simp only [NativeSegments.steps, ProgramStage.body, List.append_assoc]⟩
  | .prePredicate =>
    ⟨s.resources ++ s.forward ++ s.preCopyAlloc ++ s.preCopy ++ s.preWorkAlloc,
      s.coupling ++ s.inverse ++ s.finalCopyAlloc ++ s.finalCopy ++ s.finalWorkAlloc ++
        s.finalArithmetic ++ s.scratch ++ s.swap ++ s.delay ++ s.read,
      by simp only [NativeSegments.steps, ProgramStage.body, List.append_assoc]⟩
  | .finalCopy =>
    ⟨s.resources ++ s.forward ++ s.preCopyAlloc ++ s.preCopy ++ s.preWorkAlloc ++
        s.preArithmetic ++ s.coupling ++ s.inverse ++ s.finalCopyAlloc,
      s.finalWorkAlloc ++ s.finalArithmetic ++ s.scratch ++ s.swap ++ s.delay ++ s.read,
      by simp only [NativeSegments.steps, ProgramStage.body, List.append_assoc]⟩
  | .finalPredicate =>
    ⟨s.resources ++ s.forward ++ s.preCopyAlloc ++ s.preCopy ++ s.preWorkAlloc ++
        s.preArithmetic ++ s.coupling ++ s.inverse ++ s.finalCopyAlloc ++ s.finalCopy ++
        s.finalWorkAlloc,
      s.scratch ++ s.swap ++ s.delay ++ s.read,
      by simp only [NativeSegments.steps, ProgramStage.body, List.append_assoc]⟩

/-- The expected physical support of the live basis after completed
allocation. Raw copies keep the same address in the compiler. -/
def ProgramStage.Ready (g : ProgramStage) : Wire p I → Prop
  | .word .. => True
  | .preliminary _ site => g ≠ .preCopy ∨ Schedule.isCopySite site = true
  | .paired _ site => g = .finalPredicate ∨ g = .finalCopy ∧ Schedule.isCopySite site = true
  | .scratch _ => False

private theorem word_allocated (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (b : Fin 5) (i : I) :
    Wire.word (p := p) b i ∈ allocated p (nativeSegments p α ha h₀ e).resources := by
  classical
  let a : Step I p := if i ∈ Set.range e then .initializeSeed b i else .initializeResource b i
  refine (mem_allocated p).mpr ⟨a, ?_, ?_⟩
  · apply List.mem_flatMap.mpr
    refine ⟨b, Finset.mem_toList.mpr (Finset.mem_univ b), ?_⟩
    apply List.mem_append_left
    apply List.mem_append_left
    exact List.mem_map.mpr ⟨i, by simp [ElementaryReplacement.coordinates], rfl⟩
  · dsimp only [a]
    split <;> rfl

private theorem preRaw_mem (j : I) (s : preLane (I := I) p) :
    Wire.preliminary j s ∈ ((PrivateRejectionFlags.visits I).map (rawPre p)).toFinset ↔
      Schedule.isCopySite s = true := by
  simp only [List.mem_toFinset, List.mem_map, rawPre, Prod.exists]
  cases s with
  | raw o => cases o <;> simp [Schedule.isCopySite, PrivateRejectionFlags.visits]
  | data _ | product _ | factor | coefficient => simp [Schedule.isCopySite]

private theorem finalRaw_mem (j : I) (s : finalLane (I := I) p) :
    Wire.paired j s ∈ ((PairedReplacement.visits I).map (rawFinal p)).toFinset ↔
      Schedule.isCopySite s = true := by
  simp only [List.mem_toFinset, List.mem_map, rawFinal, Prod.exists]
  cases s with
  | raw o => cases o <;> simp [Schedule.isCopySite, PairedReplacement.visits]
  | data _ | product _ | factor | coefficient => simp [Schedule.isCopySite]

private theorem preWork_mem (j : I) (s : preLane (I := I) p) :
    Wire.preliminary j s ∈ ((preOrder (I := I) p).map (workPre p)).toFinset ↔
      Schedule.isCopySite s = false := by
  simp [List.mem_map, workPre, preOrder, FactoryWorkspaceClock.mem_allocationOrder]

private theorem finalWork_mem (j : I) (s : finalLane (I := I) p) :
    Wire.paired j s ∈ ((finalOrder (I := I) p).map (workFinal p)).toFinset ↔
      Schedule.isCopySite s = false := by
  simp [List.mem_map, workFinal, finalOrder, FactoryWorkspaceClock.mem_allocationOrder]

/-- All five words, and no private sites, are live after native
resource preparation. -/
theorem resources_live_iff (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (w : Wire p I) :
    w ∈ live p (nativeSegments p α ha h₀ e).resources ↔
      ∃ b i, w = Wire.word b i := by
  constructor
  · intro h
    exact resources_word_only p α ha h₀ e (Finset.mem_sdiff.mp h).1
  · rintro ⟨b, i, rfl⟩
    exact Finset.mem_sdiff.mpr
      ⟨word_allocated p α ha h₀ e b i, no_retirement_of_mem p (by intro _ h; cases h)⟩

/-- No birth occurs inside the copy or predicate program. The actual
global gate prefix carries exactly the completed allocation inventory. -/
theorem ProgramStage.allocated_prefix_iff (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (g : ProgramStage) (n : ℕ) (w : Wire p I) :
    let s := nativeSegments p α ha h₀ e
    w ∈ allocated p ((g.slice p s).prior ++ (g.body p s).take n) ↔ g.Ready p w := by
  let s := nativeSegments p α ha h₀ e
  have hsil := no_births_between_allocations p α ha h₀ e
  dsimp only at hsil
  change allocated p s.forward = ∅ ∧ allocated p s.preCopy = ∅ ∧ allocated p s.preArithmetic = ∅ ∧
    allocated p s.coupling = ∅ ∧ allocated p s.inverse = ∅ ∧ allocated p s.finalCopy = ∅ at hsil
  obtain ⟨hf, hc, hp, hcouple, hi, hfin⟩ := hsil
  have hpre := preCopy_births p α ha h₀ e s.preCopyAlloc.length
  have hwpre := preWork_births p α ha h₀ e s.preWorkAlloc.length
  have hraw := finalCopy_births p α ha h₀ e s.finalCopyAlloc.length
  have hwfin := finalWork_births p α ha h₀ e s.finalWorkAlloc.length
  have hl₁ : s.preCopyAlloc.length = (PrivateRejectionFlags.visits I).length := List.length_map _
  have hl₂ : s.preWorkAlloc.length = (preOrder (I := I) p).length := by
    dsimp only [s]
    rw [preWork_steps, List.length_map]
    rfl
  have hl₃ : s.finalCopyAlloc.length = (PairedReplacement.visits I).length := List.length_map _
  have hl₄ : s.finalWorkAlloc.length = (finalOrder (I := I) p).length := by
    dsimp only [s]
    rw [finalWork_steps, List.length_map]
    rfl
  rw [List.take_length, hl₁, List.take_length] at hpre
  rw [List.take_length, hl₂, List.take_length] at hwpre
  rw [List.take_length, hl₃, List.take_length] at hraw
  rw [List.take_length, hl₄, List.take_length] at hwfin
  have hempty (g : ProgramStage) : allocated p (g.body p s) = ∅ := by
    cases g
    · exact hc
    · exact hp
    · exact hfin
    · simp [ProgramStage.body, s, nativeSegments, allocated, birth, List.filterMap_flatMap,
        List.filterMap_map, Function.comp_def]
  have htake : allocated p ((g.body p s).take n) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro k hk
    obtain ⟨a, ha', h⟩ := (mem_allocated p).mp hk
    have hall := (mem_allocated p).mpr ⟨a, List.mem_of_mem_take ha', h⟩
    rw [hempty] at hall
    exact Finset.notMem_empty _ hall
  have hword (b : Fin 5) (i : I) : Wire.word (p := p) b i ∈ allocated p s.resources :=
    word_allocated p α ha h₀ e b i
  have hresource (w : Wire p I) : w ∈ allocated p s.resources ↔ ∃ b i, w = .word b i :=
    ⟨resources_word_only p α ha h₀ e, fun ⟨b, i, he⟩ => he ▸ hword b i⟩
  change w ∈ allocated p ((g.slice p s).prior ++ (g.body p s).take n) ↔ _
  rw [allocated_append, htake, Finset.union_empty]
  cases g <;>
    simp only [ProgramStage.slice, allocated_append, hf, hc, hp, hcouple, hi, hfin,
      hpre, hwpre, hraw, hwfin, Finset.union_empty] <;>
    cases w <;>
    simp only [Finset.mem_union, hresource, preRaw_mem, preWork_mem,
      finalRaw_mem, finalWork_mem] <;>
    simp [ProgramStage.Ready, List.mem_map, rawPre, rawFinal, workPre, workFinal]

theorem ProgramStage.retired_prefix (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (g : ProgramStage) (n : ℕ) :
    let s := nativeSegments p α ha h₀ e
    retired p ((g.slice p s).prior ++ (g.body p s).take n) = ∅ := by
  classical
  let s := nativeSegments p α ha h₀ e
  have hr : retired p ((g.slice p s).prior ++ g.body p s) = ∅ := by
    cases g <;>
      simp only [s, ProgramStage.slice, ProgramStage.body, nativeSegments, retired,
        List.filterMap_append, List.filterMap_flatMap, List.filterMap_map,
        Function.comp_def, apply_ite] <;> simp [retirement]
  ext w
  simp only [Finset.notMem_empty, iff_false]
  intro hm
  obtain ⟨a, ha', he⟩ := (mem_retired p).mp hm
  have ha'' := List.mem_append.mp ha'
  have hbad : w ∈ retired p ((g.slice p s).prior ++ g.body p s) :=
    (mem_retired p).mpr ⟨a, List.mem_append.mpr (ha''.imp id List.mem_of_mem_take), he⟩
  simp [hr] at hbad

/-- The same exact physical inventory is live on both sides of all
copy and predicate gates in these slices. -/
theorem ProgramStage.live_prefix_iff (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (g : ProgramStage) (n : ℕ) (w : Wire p I) :
    let s := nativeSegments p α ha h₀ e
    w ∈ live p ((g.slice p s).prior ++ (g.body p s).take n) ↔ g.Ready p w := by
  dsimp only
  rw [live, g.retired_prefix p α ha h₀ e, Finset.sdiff_empty]
  exact g.allocated_prefix_iff p α ha h₀ e n w

end FTQCLean.AharonovBenOr.FactoryPrivateWireCoverage
