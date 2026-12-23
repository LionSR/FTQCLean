/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.PrivateWireCoverage
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.ScratchClock

/-!
# Native scratch allocation and selection waits
-/

open Matrix

namespace FTQCLean.AharonovBenOr.FactorySelectionCoverage

open PreparedFactory
open PreparedFactory.Schedule (Step NativeSegments nativeSegments nativeSchedule)
open FactoryWireClock
open FactoryPrivateWireCoverage (ProgramStage)
open ElementaryReplacement (coordinates)

variable {I : Type} [Fintype I] [DecidableEq I]
variable (p : ℕ) [Fact p.Prime]

local notation "W" => I → ZMod p
local notation "DitOp" => Matrix (ZMod p) (ZMod p) ℂ
abbrev ScratchTick (I : Type) [Fintype I] := Fin (coordinates I).length
noncomputable abbrev gates := ElementarySwap.addressedSteps p (coordinates I)
abbrev SelectionTick := Fin (gates (I := I) p).length

def scratchSlice (s : NativeSegments p I) : Slice p (s.steps p) s.scratch :=
  ⟨(ProgramStage.finalPredicate.slice p s).prior ++ s.finalArithmetic,
    s.swap ++ s.delay ++ s.read,
    by simp [ProgramStage.slice, NativeSegments.steps, List.append_assoc]⟩

def selectionSlice (s : NativeSegments p I) : Slice p (s.steps p) s.swap :=
  ⟨(scratchSlice p s).prior ++ s.scratch, s.delay ++ s.read,
    by simp [scratchSlice, ProgramStage.slice, NativeSegments.steps, List.append_assoc]⟩

def IsScratch (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (t : Occurrence p (nativeSchedule p α ha h₀ e)) : Prop :=
  (scratchSlice p (nativeSegments p α ha h₀ e)).Contains p t

def IsSelection (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (t : Occurrence p (nativeSchedule p α ha h₀ e)) : Prop :=
  (selectionSlice p (nativeSegments p α ha h₀ e)).Contains p t

noncomputable def scratchOccurrence (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (j : ScratchTick I) : Occurrence p (nativeSchedule p α ha h₀ e) :=
  (scratchSlice p _).at p ⟨j.val, by simpa only [nativeSegments, List.length_map] using j.isLt⟩

noncomputable def selectionOccurrence (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (j : SelectionTick (I := I) p) :
    Occurrence p (nativeSchedule p α ha h₀ e) :=
  (selectionSlice p _).at p ⟨j.val, by simpa only [nativeSegments, List.length_map] using j.isLt⟩

theorem scratchOccurrence_exists (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (t : Occurrence p (nativeSchedule p α ha h₀ e))
    (h : IsScratch p α ha h₀ e t) : ∃ j, scratchOccurrence p α ha h₀ e j = t := by
  obtain ⟨j, rfl⟩ := Slice.at_exists p _ t h
  exact ⟨⟨j.val, by simpa only [nativeSegments, List.length_map] using j.isLt⟩, rfl⟩

theorem selectionOccurrence_exists (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (t : Occurrence p (nativeSchedule p α ha h₀ e))
    (h : IsSelection p α ha h₀ e t) : ∃ j, selectionOccurrence p α ha h₀ e j = t := by
  obtain ⟨j, rfl⟩ := Slice.at_exists p _ t h
  exact ⟨⟨j.val, by simpa only [nativeSegments, List.length_map] using j.isLt⟩, rfl⟩

theorem scratch_operation (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (j : ScratchTick I) :
    operation p (scratchOccurrence p α ha h₀ e j) = .initializeSwapScratch (coordinates I)[j.val] :=
  (Slice.operation_at p _ _).trans (List.getElem_map ..)

theorem selection_operation (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (j : SelectionTick (I := I) p) :
    operation p (selectionOccurrence p α ha h₀ e j) = .swap (gates p)[j.val] :=
  (Slice.operation_at p _ _).trans (List.getElem_map ..)

private def Ready (n : ℕ) : Wire p I → Prop
  | .scratch i => i ∈ FactoryResourceClock.live n
  | _ => True

private theorem scratch_live_prefix (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (n : ℕ) (w : Wire p I) :
    let s := nativeSegments p α ha h₀ e
    w ∈ live p ((scratchSlice p s).prior ++ s.scratch.take n) ↔ Ready p n w := by
  let s := nativeSegments p α ha h₀ e
  let g := ProgramStage.finalPredicate
  have ha' : w ∈ allocated p (scratchSlice p s).prior ↔ g.Ready p w := by
    simpa only [s, g, scratchSlice, ProgramStage.body, List.take_length] using
      g.allocated_prefix_iff p α ha h₀ e (nativeSegments p α ha h₀ e).finalArithmetic.length w
  have hr : retired p (scratchSlice p s).prior = ∅ := by
    simpa only [s, g, scratchSlice, ProgramStage.body, List.take_length] using
      g.retired_prefix p α ha h₀ e (nativeSegments p α ha h₀ e).finalArithmetic.length
  have hl : s.scratch.take n = ((coordinates I).take n).map Step.initializeSwapScratch := by
    rw [List.map_take]
    rfl
  change w ∈ live p ((scratchSlice p s).prior ++ s.scratch.take n) ↔ _
  rw [live, allocated_append, retired_append, hl, hr]
  have hf : ∀ i : I, birth p (Step.initializeSwapScratch i) = some (.scratch i) := fun _ => rfl
  have hnew : allocated p (((coordinates I).take n).map Step.initializeSwapScratch) =
      (((coordinates I).take n).map Wire.scratch).toFinset := by
    rw [allocated, List.filterMap_map]
    exact congrArg List.toFinset (List.filterMap_eq_map_iff_forall_eq_some.mpr (fun i _ => hf i))
  have hret : retired p (((coordinates I).take n).map Step.initializeSwapScratch) = ∅ := by
    unfold retired
    rw [List.filterMap_map]
    simp [retirement]
  rw [hnew, hret, Finset.union_empty, Finset.sdiff_empty, Finset.mem_union, ha']
  cases w with
  | word _ _ | preliminary _ _ | paired _ _ => simp [g, ProgramStage.Ready, Ready]
  | scratch i =>
    simp only [ProgramStage.Ready, FactoryResourceClock.live, Ready, List.mem_toFinset,
      List.mem_map, Wire.scratch.injEq, exists_eq_right, false_or]

private theorem selection_live_prefix (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (n : ℕ) (w : Wire p I) :
    let s := nativeSegments p α ha h₀ e
    w ∈ live p ((selectionSlice p s).prior ++ s.swap.take n) := by
  let s := nativeSegments p α ha h₀ e
  have hm (g : Step I p) (hg : g ∈ s.swap) : ∃ k, g = Step.swap k := by
    obtain ⟨k, _, he⟩ := List.mem_map.mp hg
    exact ⟨k, he.symm⟩
  change w ∈ live p ((selectionSlice p s).prior ++ s.swap.take n)
  rw [live_append_quiet p _ _ _ (fun g hg => by obtain ⟨_, rfl⟩ := hm g hg; rfl)
    (fun g hg => by obtain ⟨_, rfl⟩ := hm g hg; rfl)]
  have hs := (scratch_live_prefix p α ha h₀ e s.scratch.length w).mpr
  simp only [s, List.take_length] at hs
  apply hs
  cases w with
  | word _ _ | preliminary _ _ | paired _ _ => trivial
  | scratch i =>
    change i ∈ FactoryResourceClock.live
      ((coordinates I).map (Step.initializeSwapScratch (p := p))).length
    rw [List.length_map, FactoryResourceClock.live, List.take_length]
    simp [ElementaryReplacement.coordinates]

def recordWire : FactorySelectionLifetime.Wire p I → Wire p I
  | .probe i => pairedSource p i
  | .workspace j s => .paired j s.val
  | .earlyRecord (.fourth i) => .word 3 i
  | .earlyRecord (.preliminary j s) => .preliminary j s

omit [DecidableEq I] in
private theorem wire_partition (w : Wire p I) :
    (∃ s, selectionPort p s = w) ∨ ∃ r, recordWire p r = w := by
  cases w with
  | word b i =>
    fin_cases b
    · exact .inl ⟨(i, some .data), rfl⟩
    · exact .inr ⟨.probe (false, i), rfl⟩
    · exact .inr ⟨.probe (true, i), rfl⟩
    · exact .inr ⟨.earlyRecord (.fourth i), rfl⟩
    · exact .inl ⟨(i, some .target), rfl⟩
  | preliminary j s => exact .inr ⟨.earlyRecord (.preliminary j s), rfl⟩
  | paired j s =>
    by_cases he : s = PrivateRejectionFlags.flagSite p
    · subst s
      exact .inl ⟨(j, some .reject), rfl⟩
    · exact .inr ⟨.workspace j ⟨s, he⟩, rfl⟩
  | scratch i => exact .inl ⟨(i, none), rfl⟩

def scratchTick : FactoryScratchClock.Wait p I → ScratchTick I
  | .selectionPort s => s.tick
  | .record j _ => j

def scratchWire : FactoryScratchClock.Wait p I → Wire p I
  | .selectionPort s => selectionPort p s.site
  | .record _ w => recordWire p w

theorem scratch_wait (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (t : Occurrence p (nativeSchedule p α ha h₀ e))
    (w : Wire p I) (ht : IsScratch p α ha h₀ e t) (hw : IsWait p t w) :
    ∃ z : FactoryScratchClock.Wait p I,
      scratchOccurrence p α ha h₀ e (scratchTick p z) = t ∧ scratchWire p z = w := by
  obtain ⟨j, rfl⟩ := scratchOccurrence_exists p α ha h₀ e t ht
  obtain ⟨hl, hd⟩ := hw
  unfold nativeSchedule at hl
  rw [scratchOccurrence, Slice.through_at, through] at hl
  have hs := (scratch_live_prefix p α ha h₀ e (j.val + 1) w).mp hl
  rw [scratch_operation, ports, Finset.mem_singleton] at hd
  rcases wire_partition p w with ⟨⟨i, s⟩, rfl⟩ | ⟨r, rfl⟩
  · have hp : FactoryScratchClock.Present j.val (i, s) := by
      cases s with
      | some _ => trivial
      | none =>
        exact ((FactoryScratchClock.admissible_iff j (i, none)).mp
          ⟨hs, fun he => hd (congrArg (selectionPort p) he)⟩)
    exact ⟨.selectionPort ⟨j, (i, s), hp⟩, rfl, rfl⟩
  · exact ⟨.record j r, rfl, rfl⟩

/-- Selection has an addressed swap idle or a disjoint retained
record at every live nonport. -/
inductive SelectionWait (I : Type) [Fintype I] [DecidableEq I] where
  | addressed (z : FactoryClockedIdle.SwapSlot p I)
  | record (j : SelectionTick (I := I) p) (w : FactorySelectionLifetime.Wire p I)

def SelectionWait.tick : SelectionWait p I → SelectionTick (I := I) p
  | .addressed z => z.tick
  | .record j _ => j

def SelectionWait.wire : SelectionWait p I → Wire p I
  | .addressed z => selectionPort p z.wire
  | .record _ w => recordWire p w

theorem selection_wait (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (t : Occurrence p (nativeSchedule p α ha h₀ e))
    (w : Wire p I) (ht : IsSelection p α ha h₀ e t) (hw : IsWait p t w) :
    ∃ z : SelectionWait p I, selectionOccurrence p α ha h₀ e (z.tick p) = t ∧ z.wire p = w := by
  obtain ⟨j, rfl⟩ := selectionOccurrence_exists p α ha h₀ e t ht
  have hd := hw.2
  rw [selection_operation, ports] at hd
  rcases wire_partition p w with ⟨s, rfl⟩ | ⟨r, rfl⟩
  · have hs : s ∈ AddressedIdle.idleSites Finset.univ (gates p)[j.val] := by
      simp only [AddressedIdle.idleSites, Finset.mem_sdiff, Finset.mem_univ, true_and]
      exact fun h => hd (Finset.mem_image.mpr ⟨s, h, rfl⟩)
    exact ⟨.addressed ⟨j, s, hs⟩, rfl, rfl⟩
  · exact ⟨.record j r, rfl, rfl⟩

theorem selection_ports_live (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (t : Occurrence p (nativeSchedule p α ha h₀ e))
    (ht : IsSelection p α ha h₀ e t) : ports p (operation p t) ⊆ live p (before p t) := by
  obtain ⟨j, rfl⟩ := selectionOccurrence_exists p α ha h₀ e t ht
  intro w _
  unfold nativeSchedule
  rw [selectionOccurrence, Slice.before_at, before]
  exact selection_live_prefix p α ha h₀ e j.val w

/-- Every allocated physical address remains live at the end of
selection, before any paired flag is measured. -/
theorem selection_end_live (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (w : Wire p I) :
    let s := nativeSegments p α ha h₀ e
    w ∈ live p ((selectionSlice p s).prior ++ s.swap) := by
  simpa only [List.take_length] using
    selection_live_prefix p α ha h₀ e (nativeSegments p α ha h₀ e).swap.length w

theorem scratch_ports_are_birth (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (t : Occurrence p (nativeSchedule p α ha h₀ e))
    (ht : IsScratch p α ha h₀ e t) (w : Wire p I) (hw : w ∈ ports p (operation p t)) :
    birth p (operation p t) = some w := by
  obtain ⟨j, rfl⟩ := scratchOccurrence_exists p α ha h₀ e t ht
  rw [scratch_operation, ports, Finset.mem_singleton] at hw
  rw [scratch_operation, hw]
  rfl

variable {R : Type} [Fintype R] [DecidableEq R]

local instance : Fintype (TailReference R I p) := inferInstance
local instance : Fintype (PairedReplacement.Live (TailReference R I p) I p) := inferInstance
local instance : Fintype (PairedReplacement.Bank I p) := inferInstance
local instance : Fintype (PairedReplacement.Output (TailReference R I p) I p) := inferInstance
local instance : Fintype (TailOutput R I p) := inferInstance

/-- The active and retained-record branches share the original
physical selection and the original flag readout. -/
noncomputable def SelectionWait.branch (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (z : SelectionWait p I)
    (K : DitOp) (f : W) : Matrix (TailOutput R I p) R ℂ :=
  match z with
  | .addressed s =>
    (FactoryTailChronology.IdleLocation.selection s).factoryBranch p α ha h₀ e K f
  | .record j s => FactorySelectionLifetime.factoryBranch p α ha h₀ e (.selection j) s K f

theorem SelectionWait.resolve [Nonempty I] (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (z : SelectionWait p I) (K : DitOp) :
    ∃ r : LocatedFault p α ha h₀ e ⊕ FactorySelectionLifetime.Wire p I, ∀ f : W,
      z.branch (R := R) p α ha h₀ e K f =
        match r with
        | .inl loc => loc.branch p f
        | .inr w => FactoryClockedIdle.heldOutputOp (R := R) p (w.op p K) *
            nativeFactoryBranch p R α ha h₀ e 0 f := by
  cases z with
  | addressed s =>
    obtain ⟨r, hr⟩ := (FactoryTailChronology.IdleLocation.selection s).factoryBranch_resolve
      (R := R) p α ha h₀ e K
    exact ⟨.inl (.finalTail (.swap r)), hr⟩
  | record j s =>
    exact ⟨.inr s,
      FactorySelectionLifetime.factoryBranch_terminal (R := R) p α ha h₀ e (.selection j) s K⟩

end FTQCLean.AharonovBenOr.FactorySelectionCoverage
