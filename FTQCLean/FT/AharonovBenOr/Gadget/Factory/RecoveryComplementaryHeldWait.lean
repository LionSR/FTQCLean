/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.RecoveryComplementaryAllocationWait
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.RecoveryComplementaryClock

/-!
# Held waits in the recompiled paired allocation

A source probe waiting before final copying finishes is not a spectator:
it may affect still-unwritten copies and is handled by the actual copy
cut. After copying, a wait on the original probe can be moved to that
same unread probe at output. Both the selected and spare data words
still feed elementary selection, and are handled by a physical swap cut.
-/

open Matrix

namespace FTQCLean.AharonovBenOr.RecoveryComplementaryHeldWait

open PreparedFactory FactoryProbes FactoryOutputRecovery RecoveryFaultLocations
open FactoryPrivateBankClock (HeldWait Wait)
open FactoryTailChronology (AllocationTick)
open FactoryWireClock
open RecoveryComplementaryFactory (cleanBranch cleanBranch_eq finalTail_support heldOutput_support)

variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
variable (p : ℕ) [Fact p.Prime] {k : ℕ}

local notation "W" => I → ZMod p
local notation "DitOp" => Matrix (ZMod p) (ZMod p) ℂ
local notation "TRef" => TailReference R I p
local notation "In" => TailInput R I p
local notation "Out" => TailOutput R I p

local instance : DecidableEq TRef := inferInstance
local instance : DecidableEq In := inferInstance
local instance : Fintype In := inferInstance
local instance : Fintype Out := inferInstance
local instance : DecidableEq Out := FinalFactoryFault.finalDecEqWork p

/-- Held wires present at one of the two original paired allocation
segments. The constructor remembers the allocation tick, not its
later normal-form representative. -/
inductive Held (I : Type) (p : ℕ) [Fintype I] [DecidableEq I] [Fact p.Prime] where
  | data (t : AllocationTick p I) (spare : Bool) (i : I)
  | record (t : AllocationTick p I) (s : FactoryInverseClock.RecordWire p I)
  | probe (t : Fin (FactoryWorkspaceClock.allocationOrder (J := I) (A := Bool × I) p).length)
      (i : Bool × I)

def Held.original : Held I p → HeldWait p I
  | .data t spare i => .finalData t spare i
  | .record t s => .finalRecord t s
  | .probe t i => .finalProbe t i

/-- The allocated and held cases exhaust the same set of physical
ports; early allocation and scratch have separate clocks. -/
abbrev Allocation (I : Type) (p : ℕ) [Fintype I] [DecidableEq I] [Fact p.Prime] :=
  (FactoryCopyAllocationClock.Final I ⊕ FactoryWorkspaceClock.Final p I) ⊕ Held I p

def Allocation.original : Allocation I p → Wait p I ⊕ HeldWait p I
  | .inl (.inl s) => .inl (.finalCopy s)
  | .inl (.inr s) => .inl (.finalWorkspace s)
  | .inr q => .inr (q.original p)

def Allocation.tick (q : Allocation I p) : FactoryPrivateBankClock.Tick p I :=
  (q.original p).elim (Wait.tick p) (HeldWait.tick p)

def Allocation.wire (q : Allocation I p) : Wire p I :=
  FactoryPrivateWireCoverage.wire p (q.original p)

noncomputable def heldBranch (C D : Set W) (q : Held I p) (K : DitOp) (f : W) :
    Matrix Out In ℂ :=
  match q with
  | .data t spare i => t.branch p C D (FactoryTailChronology.dataWaitOp p spare i K) f
  | .record t s => FactoryHeldRecordClock.finalRecordAllocation p C D t (s.op p K) f
  | .probe t i => FactoryHeldRecordClock.allocatedProbeBranch p C D t i K f

noncomputable def allocationBranch (C D : Set W) (q : Allocation I p) (K : DitOp) (f : W) :
    Matrix Out In ℂ :=
  match q with
  | .inl (.inl s) => RecoveryComplementaryAllocationWait.copyWait p C D s K f
  | .inl (.inr s) => RecoveryComplementaryAllocationWait.workspaceWait p C D s K f
  | .inr z => heldBranch p C D z K f

noncomputable def factoryBranch (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I) (q : Allocation I p) (K : DitOp) (f : W) :
    Matrix Out R ℂ :=
  allocationBranch p (zeroLabelCode α h₀ k) (reedSolomon α (Fintype.card I - k)) q K f *
    (nativeBeforeTail p R α ha h₀ e 0).submatrix (tailLayout p).symm id

/-- A held fault either remains on an unread record or reaches a
touching data/target selection operation. The same normal form holds
for every report and retains the actual fallback. -/
theorem held_support (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin k ↪ I) (hk : k < Fintype.card I) (q : Held I p)
    (K : DitOp) (ψ : R → ℂ) (b : FactoryOutputRecord R I p) :
    SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup)
      (branchSlice p (factoryBranch p α ha h₀ e (.inr q) K) ψ b) := by
  let C : Set W := zeroLabelCode α h₀ k
  let D : Set W := reedSolomon α (Fintype.card I - k)
  cases q with
  | data t spare i =>
    obtain ⟨r, hr⟩ := t.resolveData (R := TRef) p C D spare i K
    have h (f : W) : factoryBranch (R := R) p α ha h₀ e (.inr (.data t spare i)) K f =
        FinalFactoryFault.branch p C D (.swap r) f *
          (nativeBeforeTail p R α ha h₀ e 0).submatrix (tailLayout p).symm id := by
      exact congrArg (fun M => M *
        (nativeBeforeTail p R α ha h₀ e 0).submatrix (tailLayout p).symm id) (hr f)
    rw [funext h]
    exact finalTail_support p α ha h₀ e hk (.swap r) ψ b
  | record t s =>
    have h (f : W) : factoryBranch (R := R) p α ha h₀ e (.inr (.record t s)) K f =
        ElementaryReplacement.refOutOp p (s.op p K) * cleanBranch p α ha h₀ e f := by
      rw [factoryBranch, allocationBranch, heldBranch,
        FactoryHeldRecordClock.finalRecordAllocation_terminal, Matrix.mul_assoc,
        cleanBranch_eq]
      rfl
    rw [funext h]
    exact RecoveryComplementaryClock.refOut_clean_support p α ha h₀ e hk (s.op p K) ψ b
  | probe t i =>
    let E := (FactorySelectionLifetime.Wire.probe i).op (R := R) p K
    have h (f : W) : factoryBranch (R := R) p α ha h₀ e (.inr (.probe t i)) K f =
        FactoryClockedIdle.heldOutputOp p E * cleanBranch p α ha h₀ e f := by
      rw [factoryBranch, allocationBranch, heldBranch,
        FactoryHeldRecordClock.allocatedProbeBranch_terminal, Matrix.mul_assoc, cleanBranch_eq]
      rfl
    rw [funext h]
    exact heldOutput_support p α ha h₀ e hk E ψ b

theorem allocation_support [Nonempty I] (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I) (hk : k < Fintype.card I)
    (q : Allocation I p) (K : DitOp) (ψ : R → ℂ) (b : FactoryOutputRecord R I p) :
    SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup)
      (branchSlice p (factoryBranch p α ha h₀ e q K) ψ b) := by
  rcases q with (s | s) | q
  · exact RecoveryComplementaryAllocationWait.support p α ha h₀ e hk (.copy s) K ψ b
  · exact RecoveryComplementaryAllocationWait.support p α ha h₀ e hk (.workspace s) K ψ b
  · exact held_support p α ha h₀ e hk q K ψ b

/-- The paired allocation ticks retain their positions. Arithmetic
ticks after them use a different clock with its own local offsets. -/
noncomputable def occurrence (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin k ↪ I) (t : AllocationTick p I) :
    Occurrence p ((RecoveryComplementaryFactory.nativeSegments p α ha h₀ e).steps p) :=
  FactoryPrivateWireCoverage.occurrenceWithFinalArithmetic p α ha h₀ e
    (RecoveryComplementaryFactory.nativeSegments p α ha h₀ e).finalArithmetic (.inr t)

/-- Every wait at either actual paired allocation has its original
local position and physical wire. In particular a probe waiting
during raw allocation is classified as a source of a future copy,
whereas an original probe waiting during workspace allocation is
a retained spectator. -/
theorem allocation_at_tick [Nonempty I] (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I) (hk : k < Fintype.card I)
    (t : AllocationTick p I) (w : Wire p I) (hw : IsWait p (occurrence p α ha h₀ e t) w)
    (K : DitOp) :
    ∃ q : Allocation I p, q.tick p = .inr t ∧ q.wire p = w ∧
      ∀ (ψ : R → ℂ) (b : FactoryOutputRecord R I p),
        SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup)
        (branchSlice p (factoryBranch p α ha h₀ e q K) ψ b) := by
  have hw' : IsWait p (FactoryPrivateWireCoverage.occurrence p α ha h₀ e (.inr t)) w :=
    (FactoryPrivateWireCoverage.occurrenceWithFinalArithmetic_wait_iff
      p α ha h₀ e _ (.inr t) w).mp hw
  obtain ⟨z, hz, hwire⟩ := FactoryPrivateWireCoverage.wait_complete p α ha h₀ e (.inr t) w hw'
  have lift (q : Allocation I p) (h : q.original p = z) :
      ∃ q : Allocation I p, q.tick p = .inr t ∧ q.wire p = w ∧
        ∀ (ψ : R → ℂ) (b : FactoryOutputRecord R I p),
        SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup)
          (branchSlice p (factoryBranch p α ha h₀ e q K) ψ b) := by
    refine ⟨q, ?_, ?_, allocation_support p α ha h₀ e hk q K⟩
    · simpa only [Allocation.tick, h] using hz
    · simpa only [Allocation.wire, h] using hwire
  rcases z with z | z
  · cases z with
    | preliminaryCopy s => cases hz
    | preliminaryWorkspace s => cases hz
    | finalCopy s => exact lift (.inl (.inl s)) rfl
    | finalWorkspace s => exact lift (.inl (.inr s)) rfl
  · cases z with
    | preData s port i => cases hz
    | preOther s word i => cases hz
    | preFourth s i => cases hz
    | finalData s spare i => exact lift (.inr (.data s spare i)) rfl
    | finalRecord s w => exact lift (.inr (.record s w)) rfl
    | finalProbe s i => exact lift (.inr (.probe s i)) rfl

/-- Coverage of one actual wait in the recompiled master schedule,
with both its global position and its original live wire. -/
theorem allocation_at_occurrence [Nonempty I] (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I) (hk : k < Fintype.card I)
    (j : Occurrence p ((RecoveryComplementaryFactory.nativeSegments p α ha h₀ e).steps p))
    (h : FactoryPrivateWireCoverage.IsFinalAllocation p
      (RecoveryComplementaryFactory.nativeSegments p α ha h₀ e) j)
    (w : Wire p I) (hw : IsWait p j w) (K : DitOp) :
    ∃ (t : AllocationTick p I) (q : Allocation I p),
      occurrence p α ha h₀ e t = j ∧ q.tick p = .inr t ∧ q.wire p = w ∧
        ∀ (ψ : R → ℂ) (b : FactoryOutputRecord R I p),
          SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup)
            (branchSlice p (factoryBranch p α ha h₀ e q K) ψ b) := by
  obtain ⟨t, ht⟩ := FactoryPrivateWireCoverage.occurrenceWithFinalArithmetic_final_exists
    p α ha h₀ e _ j h
  have he : occurrence p α ha h₀ e t = j := ht
  obtain ⟨q, hq, hw', hs⟩ := allocation_at_tick (R := R) p α ha h₀ e hk t w (he.symm ▸ hw) K
  exact ⟨t, q, he, hq, hw', hs⟩

/-- The transport target is the already-live post-copy probe, not any
copy inferred from a report with erased coherence. -/
theorem compiler_probe_support (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I) (hk : k < Fintype.card I)
    (q : FactoryCompilerClock.Tick p (zeroLabelCode α h₀ k : Set W)
      (reedSolomon α (Fintype.card I - k) : Set W)) (i : Bool × I)
    (K : DitOp) (ψ : R → ℂ) (b : FactoryOutputRecord R I p) :
    SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup)
      (branchSlice p (fun f => FactoryHeldRecordClock.compilerProbeBranch
        p _ _ q i K f * (nativeBeforeTail p R α ha h₀ e 0).submatrix (tailLayout p).symm id)
        ψ b) := by
  let E := (FactorySelectionLifetime.Wire.probe i).op (R := R) p K
  have he (f : W) : FactoryHeldRecordClock.compilerProbeBranch p _ _ q i K f *
      (nativeBeforeTail p R α ha h₀ e 0).submatrix (tailLayout p).symm id =
      FactoryClockedIdle.heldOutputOp p E * cleanBranch p α ha h₀ e f := by
    rw [FactoryHeldRecordClock.compilerProbeBranch_terminal, Matrix.mul_assoc, cleanBranch_eq]
    rfl
  rw [funext he]
  exact heldOutput_support p α ha h₀ e hk E ψ b

end FTQCLean.AharonovBenOr.RecoveryComplementaryHeldWait
