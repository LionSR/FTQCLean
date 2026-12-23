/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.CopyInitialization
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.ResourceInitialization
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.ScratchInitialization
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.WorkspaceInitialization

/-!
# Physical factory initializer index

Each initializer is routed to the existing fixed-record branch at its
proved physical replacement. The separate location reduction lemmas
give equality to the initialized native operations.
-/

open Matrix

namespace FTQCLean.AharonovBenOr.FactoryInitialization

open PreparedFactory

variable {I : Type} [Fintype I] [DecidableEq I]
variable (p : ℕ) [Fact p.Prime] {d : ℕ}

/-- Allocations in the factory chronology, distinguishing the two
copy banks, the two private workspaces, and the swap scratch. -/
inductive Initializer (e : Fin d ↪ I) where
  | seed (resource : SourceResource ⊕ ProbeResource) (j : Fin d)
  | nonseed (resource : SourceResource ⊕ ProbeResource) (s : I) (hs : s ∉ Set.range e)
  | preliminaryCopy (lane source : I)
  | preliminaryWorkspace (lane : I) (s : WorkspaceSite I p)
  | finalCopy (lane : I) (source : Bool × I)
  | finalWorkspace (lane : I) (s : WorkspaceSite (Bool × I) p)
  | scratch (i : I)

/-- Physical block number of one of the five resources. -/
def resourceBlock : SourceResource ⊕ ProbeResource → Fin 5
  | .inl .first => 0
  | .inl .second => 1
  | .inr .third => 2
  | .inr .fourth => 3
  | .inl .spare => 4

/-- Recover the resource of a physical block number. -/
def blockResource : Fin 5 → SourceResource ⊕ ProbeResource :=
  ![.inl .first, .inl .second, .inr .third, .inr .fourth, .inl .spare]

@[simp] theorem resourceBlock_blockResource (b : Fin 5) :
    resourceBlock (blockResource b) = b := by fin_cases b <;> rfl

/-- Hardware label of the initializer in the literal native list. -/
def Initializer.step {e : Fin d ↪ I} : Initializer p e → Schedule.Step I p
  | .seed b j => .initializeSeed (resourceBlock b) (e j)
  | .nonseed b s _ => .initializeResource (resourceBlock b) s
  | .preliminaryCopy lane source => .initializePreCopy lane source
  | .preliminaryWorkspace lane s => .initializePreWorkspace lane s.val
  | .finalCopy lane source => .initializeFinalCopy lane source
  | .finalWorkspace lane s => .initializeFinalWorkspace lane s.val
  | .scratch i => .initializeSwapScratch i

omit [DecidableEq I] in
private theorem workspace_not_copy (s : WorkspaceSite I p) : Schedule.isCopySite s.val = false := by
  rcases s with ⟨s, hs⟩
  cases s with
  | raw i =>
    cases i with
    | none => rfl
    | some i => exact (hs i rfl).elim
  | data _ | product _ | factor | coefficient => rfl

/-- Each physical initializer descriptor names an allocation in the
chronological list, with exactly the raw/workspace split used there. -/
theorem Initializer.step_mem (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (init : Initializer p e) :
    init.step p ∈ Schedule.nativeSchedule p α ha h₀ e := by
  classical
  have hc (i : I) : i ∈ ElementaryReplacement.coordinates I := by
    simp [ElementaryReplacement.coordinates]
  cases init with
  | seed b j =>
    unfold Schedule.nativeSchedule Schedule.NativeSegments.steps Schedule.nativeSegments
    repeat apply List.mem_append_left
    apply List.mem_flatMap.mpr
    refine ⟨resourceBlock b, by simp, ?_⟩
    repeat apply List.mem_append_left
    refine List.mem_map.mpr ⟨e j, hc _, ?_⟩
    simp [Initializer.step, show e j ∈ Set.range e from ⟨j, rfl⟩]
  | nonseed b s hs =>
    unfold Schedule.nativeSchedule Schedule.NativeSegments.steps Schedule.nativeSegments
    repeat apply List.mem_append_left
    apply List.mem_flatMap.mpr
    refine ⟨resourceBlock b, by simp, ?_⟩
    repeat apply List.mem_append_left
    refine List.mem_map.mpr ⟨s, hc _, ?_⟩
    simp [Initializer.step, hs]
  | preliminaryCopy lane source =>
    simp [Schedule.nativeSchedule, Schedule.NativeSegments.steps, Schedule.nativeSegments,
      Initializer.step, PrivateRejectionFlags.visits]
  | preliminaryWorkspace lane s =>
    have hw : Schedule.Step.initializePreWorkspace (p := p) lane s.val ∈
        (ElementaryReplacement.coordinates I).flatMap
          (fun i => ((Finset.univ : Finset (PrivateRejectionFlags.CompilerSite I p)).toList.filter
            (fun t => !Schedule.isCopySite t)).map (Schedule.Step.initializePreWorkspace i)) := by
      exact List.mem_flatMap.mpr ⟨lane, hc _, List.mem_map.mpr
        ⟨s.val, by simp [workspace_not_copy p s], rfl⟩⟩
    simp [Schedule.nativeSchedule, Schedule.NativeSegments.steps, Schedule.nativeSegments,
      Initializer.step, hw]
  | finalCopy lane source =>
    simp [Schedule.nativeSchedule, Schedule.NativeSegments.steps, Schedule.nativeSegments,
      Initializer.step, PairedReplacement.visits]
  | finalWorkspace lane s =>
    have hw : Schedule.Step.initializeFinalWorkspace (p := p) lane s.val ∈
        (ElementaryReplacement.coordinates I).flatMap
          (fun i => ((Finset.univ : Finset (PairedReplacement.LaneSite I p)).toList.filter
            (fun t => !Schedule.isCopySite t)).map (Schedule.Step.initializeFinalWorkspace i)) := by
      exact List.mem_flatMap.mpr ⟨lane, hc _, List.mem_map.mpr
        ⟨s.val, by simp [workspace_not_copy p s], rfl⟩⟩
    simp [Schedule.nativeSchedule, Schedule.NativeSegments.steps, Schedule.nativeSegments,
      Initializer.step, hw]
  | scratch i =>
    simp [Schedule.nativeSchedule, Schedule.NativeSegments.steps, Schedule.nativeSegments,
      Initializer.step, hc]

/-- Resolve the arbitrary fixed-environment local initialization ket
to its exact supported replacement at an existing physical location.
Nonseed resolution uses positive code degree. -/
noncomputable def Initializer.location (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hd : 1 ≤ d)
    (init : Initializer p e) (a : ZMod p → ℂ) : LocatedFault p α ha h₀ e :=
  match init with
  | .seed b j => seedInitializationLocation p α ha h₀ e b j a
  | .nonseed b s hs =>
    let w := nonseed_location p α ha h₀ e hd s hs a
    let loc := w.choose
    let K := w.choose_spec.choose
    match b with
    | .inl source => .sourcePreparation source loc K
    | .inr probe => .probePreparation probe loc K
  | .preliminaryCopy lane source =>
    .preliminaryCopy (preliminaryCopyInitialization p (lane, source) a)
  | .preliminaryWorkspace lane s => .preliminaryPredicate lane
      (preliminaryWorkspaceInitialization p (zeroLabelCode α h₀ d) s a)
  | .finalCopy lane source => .finalCopy (finalCopyInitialization p (lane, source) a)
  | .finalWorkspace lane s => .finalTail (.predicate lane
      (finalWorkspaceInitialization p (zeroLabelCode α h₀ d) (reedSolomon α (2 * d + 1)) s a))
  | .scratch i => .finalTail (.swap (swapScratchInitialization p i a))

end FTQCLean.AharonovBenOr.FactoryInitialization
