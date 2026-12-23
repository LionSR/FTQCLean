/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.RecoveryComplementaryWaitCoverage
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.RecoveryComplementaryProgramActive

/-!
# Active locations in the recompiled polynomial-code target factory

Each physical occurrence selects the type of its admissible single
replacement: an initializer column, a supported operator on the
active gate, the selected delay, or a flag operator just before the
original readout. The active fault model does not replace the
classical report by an independent arbitrary outcome.
-/

open Matrix ManyBody

namespace FTQCLean.AharonovBenOr.RecoveryComplementaryActiveCoverage

open PreparedFactory FactoryProbes FactoryOutputRecovery RecoveryFaultLocations
open FactoryWireClock
open ElementaryReplacement (coordinates)
open RecoveryComplementaryFactory (nativeSegments terminalPrefix)
open RecoveryComplementaryClock (EarlyOccurrence originalSlice recompiledSlice corrected)
open FactoryInitialization (Initializer)
open FactorySelectionCoverage (SelectionTick)
open RecoveryComplementaryBirth (Location)
open RecoveryComplementaryProgramWait (ComplementaryTick)

variable {I : Type} [Fintype I] [DecidableEq I]
variable (p : ℕ) [Fact p.Prime]
variable {k : ℕ}

local notation "W" => I → ZMod p
local notation "DitOp" => Matrix (ZMod p) (ZMod p) ℂ
local notation "SwapBasis" => ElementarySwap.Basis I p
local notation "Active" => FactoryNativeRecovery.ActiveLocation

/-- The later bank allocation tick determines the input column and its
physical wire without searching for an initializer by label. -/
noncomputable def bankBirth : FactoryTailChronology.AllocationTick p I → Location I p
  | .copy t =>
    let v := (PairedReplacement.visits I)[t.val]'(by
      simpa only [FactoryCopyAllocationClock.targets, List.length_map] using t.isLt)
    .finalCopy v.1 v.2
  | .workspace t =>
    let v := (FactoryWorkspaceClock.allocationOrder (J := I) (A := Bool × I) p)[t.val]
    .finalWorkspace v.1 ⟨v.2, by
      intro i hi
      have hv : v ∈ FactoryWorkspaceClock.allocationOrder (J := I) (A := Bool × I) p :=
        List.getElem_mem t.isLt
      have h := FactoryWorkspaceClock.allocationOrder_noncopy p hv
      rw [hi] at h
      exact Bool.noConfusion h⟩

private theorem bank_initializer (e : Fin k ↪ I) (t : FactoryTailChronology.AllocationTick p I) :
    (bankBirth p t).initializer (e := e) = FactoryPrivateBankClock.initializer p (.inr t) := by
  cases t <;> rfl

/-- Each paired birth position has an exact initializer, including the
non-copy address of a workspace allocation. -/
theorem allocation_birth (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin k ↪ I) (j : Occurrence p ((nativeSegments p α ha h₀ e).steps p))
    (hj : FactoryPrivateWireCoverage.IsFinalAllocation p (nativeSegments p α ha h₀ e) j) :
    ∃ q : Location I p, operation p j = (q.initializer (e := e)).step p := by
  let gs := (nativeSegments p α ha h₀ e).finalArithmetic
  obtain ⟨t, ht⟩ := FactoryPrivateWireCoverage.occurrenceWithFinalArithmetic_final_exists
    p α ha h₀ e gs j hj
  refine ⟨bankBirth p t, ?_⟩
  calc
    operation p j =
        operation p (FactoryPrivateWireCoverage.occurrenceWithFinalArithmetic
          p α ha h₀ e gs (.inr t)) := congrArg (operation p) ht.symm
    _ = operation p (FactoryPrivateWireCoverage.occurrence p α ha h₀ e (.inr t)) :=
      FactoryPrivateWireCoverage.occurrenceWithFinalArithmetic_operation p α ha h₀ e gs (.inr t)
    _ = _ := (FactoryPrivateWireCoverage.operation_occurrence p α ha h₀ e (.inr t)).trans
      (congrArg (Initializer.step p) (bank_initializer p e t).symm)

/-- At each scratch initializer the active wire is the original
allocated scratch site, not a later touching swap gate. -/
theorem scratch_operation (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin k ↪ I) (j : FactorySelectionCoverage.ScratchTick I) :
    operation p (RecoveryComplementarySelectionWait.occurrence p α ha h₀ e (.scratch j)) =
      ((Location.scratch (p := p) (coordinates I)[j.val]).initializer (e := e)).step p := by
  rw [RecoveryComplementarySelectionWait.operation_occurrence,
    RecoveryComplementarySelectionWait.oldOccurrence,
    FactorySelectionCoverage.scratch_operation]
  rfl

/-- The active step in the shared prefix has two compatible clock embeddings. -/
structure EarlyCut (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin k ↪ I) where
  tick : EarlyOccurrence p α ha h₀ e
  active : Active p α ha h₀ e
  original : active.occurrence p = (originalSlice p α ha h₀ e).at p tick

/-- A birth is identified by its exact corrected index and initializer. -/
structure BirthCut (xs : List (Schedule.Step I p)) (e : Fin k ↪ I) where
  tick : Occurrence p xs
  location : Location I p
  step : operation p tick = (location.initializer (e := e)).step p

/-- A witness keeps the exact corrected occurrence, as well as any
different original index used to evaluate a shared prefix fault. -/
inductive Cut (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin k ↪ I) where
  | early (s : EarlyCut p α ha h₀ e)
  | birth (s : BirthCut p ((nativeSegments p α ha h₀ e).steps p) e)
  | program (t : ComplementaryTick p α h₀ k)
  | selection (t : SelectionTick (I := I) p)
  | terminal (t : FactoryTerminalClock.Tick I)

/-- Master-clock position of the physical replacement. -/
noncomputable def Cut.occurrence {α : W} {ha : Function.Injective α} {h₀ : ∀ i, α i ≠ 0}
    {e : Fin k ↪ I} :
    Cut p α ha h₀ e → Occurrence p ((nativeSegments p α ha h₀ e).steps p)
  | .early s => (recompiledSlice p α ha h₀ e).at p s.tick
  | .birth s => s.tick
  | .program t => RecoveryComplementaryProgramWait.occurrence p α ha h₀ e t
  | .selection t => RecoveryComplementarySelectionWait.occurrence p α ha h₀ e (.selection t)
  | .terminal t => (terminalPrefix p α ha h₀ e).at p t

/-- Every factory operation has a cut; the choice is independent of
its replacement, input state and raw report. -/
theorem cut_at (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin k ↪ I) (j : Occurrence p ((nativeSegments p α ha h₀ e).steps p)) :
    ∃ c : Cut p α ha h₀ e, c.occurrence p = j := by
  rcases RecoveryComplementaryWaitCoverage.occurrence_partition p α ha h₀ e j with
    h | h | h | h | h
  · obtain ⟨q, rfl⟩ := (recompiledSlice p α ha h₀ e).at_exists p j h
    obtain ⟨x, hx⟩ := RecoveryComplementaryClock.active_at p α ha h₀ e q
    exact ⟨.early ⟨q, x, hx⟩, rfl⟩
  · obtain ⟨s, hs⟩ := allocation_birth p α ha h₀ e j h
    exact ⟨.birth ⟨j, s, hs⟩, rfl⟩
  · obtain ⟨t, rfl⟩ := RecoveryComplementaryProgramWait.occurrence_exists p α ha h₀ e j h
    exact ⟨.program t, rfl⟩
  · obtain ⟨t, rfl⟩ := RecoveryComplementarySelectionWait.occurrence_exists p α ha h₀ e j h
    cases t with
    | scratch t =>
      exact ⟨.birth ⟨_, .scratch (coordinates I)[t.val],
        scratch_operation p α ha h₀ e t⟩, rfl⟩
    | selection t => exact ⟨.selection t, rfl⟩
  · obtain ⟨t, rfl⟩ := (terminalPrefix p α ha h₀ e).at_surjective p j h
    exact ⟨.terminal t, rfl⟩

/-- Actual selection-gate ports, type-level to exclude unsupported operators. -/
noncomputable abbrev SwapReplacement (t : SelectionTick (I := I) p) :=
  { K : Matrix SwapBasis SwapBasis ℂ //
    K ∈ ManyBody.supportedOperators (fun _ : ElementarySwap.Site I => ZMod p)
      (FactorySelectionCoverage.gates (I := I) p)[t.val].ports }

/-- An elementary branch can carry a ket on a birth, or the matrix
allowed by its original active gate. -/
noncomputable def Cut.Replacement {α : W} {ha : Function.Injective α} {h₀ : ∀ i, α i ≠ 0}
    {e : Fin k ↪ I} : Cut p α ha h₀ e → Type
  | .early s => FactoryNativeRecovery.ActiveReplacement p s.active
  | .birth .. => ZMod p → ℂ
  | .program t => RecoveryComplementaryProgramActive.Replacement p t
  | .selection t => SwapReplacement p t
  | .terminal _ => DitOp

variable {R : Type} [Fintype R] [DecidableEq R]
local notation "Out" => TailOutput R I p
local notation "Ref" => TailReference R I p

local instance : Fintype Ref := inferInstance
local instance : DecidableEq Ref := inferInstance
local instance : Fintype Out := inferInstance
local instance : DecidableEq Out := FinalFactoryFault.finalDecEqWork p

private noncomputable abbrev Src (α : W) (h₀ : ∀ i, α i ≠ 0) (k : ℕ) : Set W :=
  zeroLabelCode α h₀ k

private noncomputable abbrev Dual (α : W) (k : ℕ) : Set W :=
  reedSolomon α (Fintype.card I - k)

/-- The unnormalized branch of one active replacement. When a flag
read is faulted the matrix precedes its original measurement projector;
a replacement of the classical readout rule is a different model. -/
noncomputable def Cut.branch [Nonempty I] (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin k ↪ I) (hpos : 1 ≤ k) (c : Cut p α ha h₀ e)
    (K : c.Replacement p) (f : W) : Matrix Out R ℂ :=
  match c, K with
  | .early s, M =>
    corrected (k := k) p α h₀ (FactoryNativeRecovery.Location.branch p hpos (.inl s.active) M) f
  | .birth s, a =>
    RecoveryComplementaryBirth.tailBranch p (Src p α h₀ k) (Dual p α k) s.location a f *
      (nativeBeforeTail p R α ha h₀ e 0).submatrix (tailLayout p).symm id
  | .program t, M => RecoveryComplementaryProgramActive.branch p α ha h₀ e t M f
  | .selection t, M =>
    FinalFactoryFault.branch p (Src p α h₀ k) (Dual p α k)
      (.swap (RecoveryComplementarySelectionWait.activeCut p t M.val M.property)) f *
        (nativeBeforeTail p R α ha h₀ e 0).submatrix (tailLayout p).symm id
  | .terminal t, M => RecoveryComplementaryFactory.terminalBranch p α ha h₀ e t M f

/-- The single active fault retains the selected target in its linear
one-site error space for every original raw record and live reference. -/
theorem Cut.support [Nonempty I] (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin k ↪ I) (hpos : 1 ≤ k) (hk : k < Fintype.card I)
    (c : Cut p α ha h₀ e) (K : c.Replacement p)
    (ψ : R → ℂ) (b : FactoryOutputRecord R I p) :
    SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup)
      (branchSlice p (Cut.branch p α ha h₀ e hpos c K) ψ b) := by
  cases c with
  | early s =>
    obtain ⟨g, he, hs⟩ := RecoveryComplementaryClock.active_dispatch (R := R) p α ha h₀ e
      hpos hk s.tick s.active s.original K
    change SelectedSupport p _
      (branchSlice p (corrected (k := k) p α h₀
        (FactoryNativeRecovery.Location.branch p hpos (.inl s.active) K)) ψ b)
    unfold corrected
    rw [funext he]
    exact hs ψ b
  | birth s => exact RecoveryComplementaryBirth.support p α ha h₀ e hk s.location K ψ b
  | program t => exact RecoveryComplementaryProgramActive.support p α ha h₀ e hk t K ψ b
  | selection t =>
    exact (RecoveryComplementarySelectionWait.selection_gate_support p α ha h₀ e hk
      t K.val K.property).2 ψ b
  | terminal t => exact RecoveryComplementaryFactory.terminal_support p α ha h₀ e hk t K ψ b

/-- Exhaustive physical operation statement in master-list coordinates. -/
theorem complete [Nonempty I] (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin k ↪ I) (hpos : 1 ≤ k) (hk : k < Fintype.card I)
    (j : Occurrence p ((nativeSegments p α ha h₀ e).steps p)) :
    ∃ c : Cut p α ha h₀ e, c.occurrence p = j ∧
      ∀ (K : c.Replacement p) (ψ : R → ℂ) (b : FactoryOutputRecord R I p),
        SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup)
          (branchSlice p (Cut.branch p α ha h₀ e hpos c K) ψ b) := by
  obtain ⟨c, hc⟩ := cut_at p α ha h₀ e j
  exact ⟨c, hc, Cut.support p α ha h₀ e hpos hk c⟩

/-- Active cuts for the original dit preparation, either within the
corrected factory or at the selected port of a subsequent Fourier tick. -/
abbrev DitCut (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin (2 * d) ↪ I) :=
  Cut p α ha h₀ e ⊕ RecoveryTargetHeldFourier.Tick I

/-- Only the later tick's selected port may carry the active matrix;
spectator waits are a separate fault, not combined with it. -/
noncomputable def ditReplacement {α : W} {ha : Function.Injective α} {h₀ : ∀ i, α i ≠ 0}
    {d : ℕ} {e : Fin (2 * d) ↪ I} : DitCut p α ha h₀ e → Type
  | .inl c => c.Replacement p
  | .inr _ => DitOp

/-- The active dit cut uses the same physical time domain as dit waits. -/
noncomputable def ditOccurrence {α : W} {ha : Function.Injective α} {h₀ : ∀ i, α i ≠ 0}
    {d : ℕ} {e : Fin (2 * d) ↪ I} :
    DitCut p α ha h₀ e → RecoveryComplementaryWaitCoverage.DitTick p α ha h₀ e
  | .inl c => .inl (c.occurrence p)
  | .inr j => .inr j

/-- Selected-output ket for one active location and the true recorded
output. An earlier fault is followed by the ideal rotation; a rotation
fault instead acts upon the clean compiled factory. -/
noncomputable def ditBranch [Nonempty I] {d : ℕ} (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin (2 * d) ↪ I) (hd : 1 ≤ d)
    (c : DitCut p α ha h₀ e) (K : ditReplacement p c)
    (ψ : R → ℂ) (b : FactoryOutputRecord R I p) : W → ℂ :=
  let w := polynomialFourierWeights p α ha h₀
  match c, K with
  | .inl c, M =>
    (weightedFourierCircuit p w).op *ᵥ branchSlice p (Cut.branch p α ha h₀ e (by omega) c M) ψ b
  | .inr j, M =>
    fourierReplacement .forward w (coordinates I)[j.val] M *ᵥ
      branchSlice p (RecoveryComplementaryFactory.cleanBranch p α ha h₀ e) ψ b

/-- Every active occurrence on the full dit preparation has one
clock witness and the same one-site support guarantee. -/
theorem dit_complete [Nonempty I] {d : ℕ} (hd : 1 ≤ d) (hm : Fintype.card I = 3 * d + 1)
    (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (e : Fin (2 * d) ↪ I)
    (j : RecoveryComplementaryWaitCoverage.DitTick p α ha h₀ e) :
    ∃ c : DitCut p α ha h₀ e, ditOccurrence p c = j ∧
      ∀ (K : ditReplacement p c) (ψ : R → ℂ) (b : FactoryOutputRecord R I p),
        SelectedSupport p (syndromeTarget (reedSolomon α (d + 1)).toAddSubgroup)
          (ditBranch p α ha h₀ e hd c K ψ b) := by
  cases j with
  | inl j =>
    obtain ⟨c, rfl⟩ := cut_at p α ha h₀ e j
    refine ⟨.inl c, rfl, fun K ψ b => ?_⟩
    exact RecoveryComplementaryFactory.dit_rotate_support p hm α ha h₀
      (Cut.support p α ha h₀ e (by omega) (by omega) c K ψ b)
  | inr j =>
    exact ⟨.inr j, rfl, fun K ψ b =>
      RecoveryComplementaryFactory.dit_rotation_fault_support p hm (e := e)
        (coordinates I)[j.val] K ψ b⟩

end FTQCLean.AharonovBenOr.RecoveryComplementaryActiveCoverage
