/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.FactoryWireClock
import FTQCLean.FT.AharonovBenOr.FactoryPrivateBankClock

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

private def preCopySlice (s : NativeSegments p I) : Slice p (s.steps p) s.preCopyAlloc where
  prior := s.resources ++ s.forward
  suffix := s.preCopy ++ s.preWorkAlloc ++ s.preArithmetic ++ s.coupling ++ s.inverse ++
    s.finalCopyAlloc ++ s.finalCopy ++ s.finalWorkAlloc ++ s.finalArithmetic ++ s.scratch ++
    s.swap ++ s.delay ++ s.read
  split := by simp only [NativeSegments.steps, List.append_assoc]

private def preWorkSlice (s : NativeSegments p I) : Slice p (s.steps p) s.preWorkAlloc where
  prior := s.resources ++ s.forward ++ s.preCopyAlloc ++ s.preCopy
  suffix := s.preArithmetic ++ s.coupling ++ s.inverse ++ s.finalCopyAlloc ++ s.finalCopy ++
    s.finalWorkAlloc ++ s.finalArithmetic ++ s.scratch ++ s.swap ++ s.delay ++ s.read
  split := by simp only [NativeSegments.steps, List.append_assoc]

private def finalCopySlice (s : NativeSegments p I) : Slice p (s.steps p) s.finalCopyAlloc where
  prior := s.resources ++ s.forward ++ s.preCopyAlloc ++ s.preCopy ++ s.preWorkAlloc ++
    s.preArithmetic ++ s.coupling ++ s.inverse
  suffix := s.finalCopy ++ s.finalWorkAlloc ++ s.finalArithmetic ++ s.scratch ++ s.swap ++
    s.delay ++ s.read
  split := by simp only [NativeSegments.steps, List.append_assoc]

private def finalWorkSlice (s : NativeSegments p I) : Slice p (s.steps p) s.finalWorkAlloc where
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

/-- An initializer tick in either private bank determines an exact
occurrence in the shared native clock, including its list offset. -/
noncomputable def occurrence (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) :
    Tick p I → Occurrence p (nativeSchedule p α ha h₀ e)
  | .inl (.copy j) => (preCopySlice p (nativeSegments p α ha h₀ e)).at p ⟨j.val, by
      simpa only [nativeSegments, List.length_map, FactoryCopyAllocationClock.targets] using j.isLt⟩
  | .inl (.workspace j) =>
    (preWorkSlice p (nativeSegments p α ha h₀ e)).at p ⟨j.val, by
      rw [preWork_steps, List.length_map]
      exact j.isLt⟩
  | .inr (.copy j) => (finalCopySlice p (nativeSegments p α ha h₀ e)).at p ⟨j.val, by
      simpa only [nativeSegments, List.length_map, FactoryCopyAllocationClock.targets] using j.isLt⟩
  | .inr (.workspace j) =>
    (finalWorkSlice p (nativeSegments p α ha h₀ e)).at p ⟨j.val, by
      rw [finalWork_steps, List.length_map]
      exact j.isLt⟩

/-- The lifted position has the exact initializer on that lane/site. -/
theorem operation_occurrence (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (t : Tick p I) :
    operation p (occurrence p α ha h₀ e t) =
      (FactoryPrivateBankClock.initializer (e := e) p t).step p := by
  unfold nativeSchedule
  rcases t with (j | j) | (j | j)
  · rw [occurrence, Slice.operation_at]
    simp [operation, nativeSegments, FactoryPrivateBankClock.initializer,
      FactoryInitialization.Initializer.step]
  · rw [occurrence, Slice.operation_at]
    unfold operation
    rw [List.getElem_of_eq (preWork_steps p α ha h₀ e)]
    simp [FactoryPrivateBankClock.initializer, FactoryInitialization.Initializer.step]
  · rw [occurrence, Slice.operation_at]
    simp [operation, nativeSegments, FactoryPrivateBankClock.initializer,
      FactoryInitialization.Initializer.step]
  · rw [occurrence, Slice.operation_at]
    unfold operation
    rw [List.getElem_of_eq (finalWork_steps p α ha h₀ e)]
    simp [FactoryPrivateBankClock.initializer, FactoryInitialization.Initializer.step]

private def preCopyWire : RepeatedExtraction.Site I I → Wire p I
  | (none, i) => .word 3 i
  | (some j, i) => .preliminary j (.raw (some i))

private def finalCopyWire : RepeatedExtraction.Site (Bool × I) I → Wire p I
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

private theorem preCopy_birth_scope (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I)
    (t : Fin (FactoryCopyAllocationClock.targets (PrivateRejectionFlags.visits I)).length)
    (w : Wire p I)
    (hw : w ∈ allocated p (through p (occurrence p α ha h₀ e (.inl (.copy t))))) :
    (∃ b i, w = .word b i) ∨
      ∃ q ∈ (PrivateRejectionFlags.visits I).take (t.val + 1),
        w = .preliminary q.1 (.raw (some q.2)) := by
  classical
  unfold nativeSchedule at hw
  rw [occurrence, Slice.through_at] at hw
  obtain ⟨g, hg, hb⟩ := (mem_allocated p).mp hw
  rw [List.mem_append] at hg
  rcases hg with hg | hg
  · simp only [preCopySlice, nativeSegments, List.mem_append] at hg
    rcases hg with hg | hg
    · simp only [List.mem_flatMap, List.mem_append, List.mem_map] at hg
      obtain ⟨b, _, (⟨i, _, rfl⟩ | ⟨j, _, rfl⟩) | ⟨u, _, rfl⟩⟩ := hg
      · left
        refine ⟨b, i, ?_⟩
        split_ifs at hb <;> exact (Option.some.inj hb).symm
      · simp [birth] at hb
      · simp [birth] at hb
    · simp only [List.mem_flatMap, List.mem_map] at hg
      obtain ⟨k, _, i, _, rfl⟩ := hg
      cases k <;> simp [birth] at hb
  · simp only [through, nativeSegments, ← List.map_take, List.mem_map] at hg
    obtain ⟨q, hq, rfl⟩ := hg
    exact .inr ⟨q, hq, (Option.some.inj hb).symm⟩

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

end FTQCLean.AharonovBenOr.FactoryPrivateWireCoverage
