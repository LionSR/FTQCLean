/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.RecoveryComplementaryClock

/-!
# Waits and births in the complementary factory

Allocation waits, held waits, births and program locations of the recompiled paired tail.
-/

open Matrix

section

open scoped Kronecker

/-!
## Active births in the complementary final verifier

The final copy bank, predicate workspace, and swap scratch use original
physical initializer labels. An arbitrary output column is not an idle
on a wire that was already allocated. Use the corrected predicate in
each suffix, including the fallback and unnormalized report projection.
-/

namespace FTQCLean.AharonovBenOr.RecoveryComplementaryBirth

open PreparedFactory FactoryProbes FactoryOutputRecovery RecoveryFaultLocations
open FactoryInitialization

variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]

variable (p : ℕ) [Fact p.Prime]

variable {k : ℕ}

local notation "W" => I → ZMod p
local notation "TRef" => TailReference R I p
local notation "Input" => PairedReplacement.Input TRef I p
local notation "Raw" => I → PairedReplacement.Probe I p

local instance : DecidableEq TRef := inferInstance
local instance : DecidableEq (PairedReplacement.Probe I p) := inferInstance
local instance : DecidableEq (PairedReplacement.Live TRef I p) := inferInstance
local instance : DecidableEq (PairedReplacement.Bank I p) := inferInstance
local instance : DecidableEq Input := inferInstance
local instance : DecidableEq (PairedReplacement.Output TRef I p) := inferInstance
local instance : DecidableEq (TailOutput R I p) := inferInstance
local instance : Fintype TRef := inferInstance
local instance : Fintype (PairedReplacement.Live TRef I p) := inferInstance
local instance : Fintype Input := inferInstance
local instance : Fintype (PairedReplacement.Bank I p) := inferInstance
local instance : Fintype (PairedReplacement.Output TRef I p) := inferInstance
local instance : Fintype (TailOutput R I p) := inferInstance

/-- Copy-bank attachment with a faulty fresh column followed by the
actual final copy list, on arbitrary entries of the joint input. -/
noncomputable def rawColumns (v : I × (Bool × I)) (a : ZMod p → ℂ) :
    Matrix (Input × Raw) Input ℂ :=
  Matrix.of fun y x => (1 : Matrix (PairedReplacement.Live TRef I p)
    (PairedReplacement.Live TRef I p) ℂ) y.1.1 x.1 *
    initializedCopyColumns p (PairedReplacement.visits I) v a (y.1.2, y.2) x.2

omit [Fintype R] in
theorem rawColumns_eq (v : I × (Bool × I)) (a : ZMod p → ℂ) :
    rawColumns (R := R) p v a =
      FinalFactoryFault.copyColumnsWithFault p (finalCopyInitialization p v a) := by
  ext y x
  exact finalCopyInitialization_withReference p v a y x

/-- Physical branch for a faulty final-copy initializer. -/
noncomputable def rawBranch (C D : Set W) (v : I × (Bool × I)) (a : ZMod p → ℂ)
    (f : W) : Matrix (TailOutput R I p) Input ℂ :=
  FinalFactoryFault.projectReport p f *
    (ElementaryReplacement.swapColumns p TRef *
      ((((1 : Matrix Input Input ℂ) ⊗ₖ PairedReplacement.predicateBank p C D) *
        Matrix.basisInclusion (PairedReplacement.allocateBank p)) * rawColumns p v a))

theorem rawBranch_eq (C D : Set W) (v : I × (Bool × I)) (a : ZMod p → ℂ) (f : W) :
    rawBranch (R := R) p C D v a f =
      FinalFactoryFault.copyBranch p C D (finalCopyInitialization p v a) f := by
  simp only [rawBranch, rawColumns_eq, FinalFactoryFault.copyBranch,
    FinalFactoryFault.prepareWithCopyFault]

/-- The bad column is applied only in its physical lane before the
complementary arithmetic. Other lanes keep their clean input. -/
noncomputable def workspaceProgram (C D : Set W) (lane : I)
    (s : WorkspaceSite (Bool × I) p) (a : ZMod p → ℂ) :
    Matrix (PairedReplacement.Bank I p) (PairedReplacement.Bank I p) ℂ :=
  let U := AddressedFaultSupport.eval
    ((PairedReplacement.laneSchedule p C D).map FeedbackGate.addressed)
  Matrix.piKronecker fun i : I => if i = lane then U * inputOp p s.val a else U

/-- The three final kinds of original active allocation. -/
inductive Location (I : Type) (p : ℕ) [Fintype I] [NeZero p] where
  | finalCopy (lane : I) (source : Bool × I)
  | finalWorkspace (lane : I) (site : WorkspaceSite (Bool × I) p)
  | scratch (i : I)

def Location.initializer {e : Fin k ↪ I} (q : Location I p) : Initializer p e :=
  match q with
  | .finalCopy lane source => .finalCopy lane source
  | .finalWorkspace lane site => .finalWorkspace lane site
  | .scratch i => .scratch i

omit [DecidableEq I] in
private theorem not_copySite (s : WorkspaceSite (Bool × I) p) :
    Schedule.isCopySite s.val = false := by
  rcases s with ⟨s, hs⟩
  cases s with
  | raw i =>
    cases i with
    | none => rfl
    | some j => exact (hs j rfl).elim
  | data _ | product _ | factor | coefficient => rfl

/-- Each birth label occurs at a concrete tick of the recompiled
schedule. This does not identify it with the first touching gate. -/
theorem Location.step_mem (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin k ↪ I) (q : Location I p) :
    (q.initializer (p := p) (e := e)).step p ∈
      (RecoveryComplementaryFactory.nativeSegments p α ha h₀ e).steps p := by
  classical
  have hc (i : I) : i ∈ ElementaryReplacement.coordinates I := by
    simp [ElementaryReplacement.coordinates]
  cases q with
  | finalCopy lane source =>
    simp [RecoveryComplementaryFactory.nativeSegments, Schedule.NativeSegments.steps,
      Schedule.nativeSegments, Location.initializer, Initializer.step, PairedReplacement.visits]
  | finalWorkspace lane site =>
    have hw : Schedule.Step.initializeFinalWorkspace (p := p) lane site.val ∈
        (ElementaryReplacement.coordinates I).flatMap
          (fun i => ((Finset.univ : Finset (PairedReplacement.LaneSite I p)).toList.filter
            (fun t => !Schedule.isCopySite t)).map (Schedule.Step.initializeFinalWorkspace i)) := by
      exact List.mem_flatMap.mpr ⟨lane, hc _, List.mem_map.mpr
        ⟨site.val, by simp [not_copySite p site], rfl⟩⟩
    simp [RecoveryComplementaryFactory.nativeSegments, Schedule.NativeSegments.steps,
      Schedule.nativeSegments, Location.initializer, Initializer.step, hw]
  | scratch i =>
    simp [RecoveryComplementaryFactory.nativeSegments, Schedule.NativeSegments.steps,
      Schedule.nativeSegments, Location.initializer, Initializer.step, hc]

/-- The wire created by a final initializer, before reassignment to
any effective operation used to analyze the fault. -/
def Location.wire (q : Location I p) : FactoryWireClock.Wire p I :=
  match q with
  | .finalCopy lane source => .paired lane (.raw (some source))
  | .finalWorkspace lane s => .paired lane s.val
  | .scratch i => .scratch i

theorem Location.birth (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin k ↪ I) (q : Location I p) :
    ∃ t : FactoryWireClock.Occurrence p
        ((RecoveryComplementaryFactory.nativeSegments p α ha h₀ e).steps p),
      FactoryWireClock.operation p t = (q.initializer (p := p) (e := e)).step p ∧
      FactoryWireClock.birth p (FactoryWireClock.operation p t) = some (q.wire (p := p)) := by
  obtain ⟨i, hi, hop⟩ := List.mem_iff_getElem.mp (q.step_mem p α ha h₀ e)
  let xs := (RecoveryComplementaryFactory.nativeSegments p α ha h₀ e).steps p
  let t : FactoryWireClock.Occurrence p xs := ⟨i, hi⟩
  have ht : FactoryWireClock.operation p t = (q.initializer (p := p) (e := e)).step p := hop
  refine ⟨t, ht, ?_⟩
  rw [ht]
  cases q <;> rfl

/-- The unnormalized physical branch of each final-stage birth. -/
noncomputable def tailBranch (C D : Set W) (q : Location I p)
    (a : ZMod p → ℂ) (f : W) : Matrix (TailOutput R I p) Input ℂ :=
  match q with
  | .finalCopy lane source => rawBranch p C D (lane, source) a f
  | .finalWorkspace lane s =>
    FinalFactoryFault.predicateBranchWithProgram p (workspaceProgram p C D lane s a) f
  | .scratch i => FinalFactoryFault.swapBranchWithProgram p C D
      (AddressedFaultSupport.eval
        (ElementarySwap.addressedSteps p (ElementaryReplacement.coordinates I)) *
        inputOp p (i, none) a) f

theorem workspaceBranch_eq (C D : Set W) (lane : I) (s : WorkspaceSite (Bool × I) p)
    (a : ZMod p → ℂ) (f : W) :
    tailBranch (R := R) p C D (.finalWorkspace lane s) a f =
      FinalFactoryFault.branch p C D
        (.predicate lane (finalWorkspaceInitialization p C D s a)) f := by
  rw [tailBranch, FinalFactoryFault.branch_predicate_eq_program]
  exact congrArg (fun B => FinalFactoryFault.predicateBranchWithProgram (R := TRef) p B f)
    (finalWorkspaceInitialization_bank p C D lane s a)

theorem scratchBranch_eq (C D : Set W) (i : I) (a : ZMod p → ℂ) (f : W) :
    tailBranch (R := R) p C D (.scratch i) a f =
      FinalFactoryFault.branch p C D (.swap (swapScratchInitialization p i a)) f :=
  swapScratchInitialization_eq p C D i a f

/-- At complementary source degree k, all three last allocation
families have a one-site residual bound with an ideal head. -/
theorem support (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin k ↪ I) (hk : k < Fintype.card I) (q : Location I p)
    (a : ZMod p → ℂ) (ψ : R → ℂ) (t : FactoryOutputRecord R I p) :
    SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup)
      (branchSlice p (fun f =>
        tailBranch p (zeroLabelCode α h₀ k) (reedSolomon α (Fintype.card I - k)) q a f *
          (nativeBeforeTail p R α ha h₀ e 0).submatrix (tailLayout p).symm id) ψ t) := by
  cases q with
  | finalCopy lane source =>
    simp_rw [tailBranch, rawBranch_eq]
    exact RecoveryComplementaryFactory.finalCopy_support p α ha h₀ e hk
      (finalCopyInitialization p (lane, source) a) ψ t
  | finalWorkspace lane s =>
    simp_rw [workspaceBranch_eq]
    exact RecoveryComplementaryFactory.finalTail_support p α ha h₀ e hk
      (.predicate lane (finalWorkspaceInitialization p _ _ s a)) ψ t
  | scratch i =>
    simp_rw [scratchBranch_eq]
    exact RecoveryComplementaryFactory.finalTail_support p α ha h₀ e hk
      (.swap (swapScratchInitialization p i a)) ψ t

/-- Ideal target rotation transports the actual initializer fault to
the dit-half target. This does not allow a second fault in that
appended rotation. -/
theorem dit_support {d : ℕ} (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (hm : Fintype.card I = 3 * d + 1) (e : Fin (2 * d) ↪ I)
    (q : Location I p) (a : ZMod p → ℂ) (ψ : R → ℂ) (t : FactoryOutputRecord R I p) :
    SelectedSupport p (syndromeTarget (reedSolomon α (d + 1)).toAddSubgroup)
      ((weightedFourierCircuit p (polynomialFourierWeights p α ha h₀)).op *ᵥ
        (branchSlice p (fun f =>
          tailBranch p (zeroLabelCode α h₀ (2 * d)) (reedSolomon α (Fintype.card I - 2 * d))
            q a f * (nativeBeforeTail p R α ha h₀ e 0).submatrix (tailLayout p).symm id) ψ t)) := by
  apply RecoveryComplementaryFactory.dit_rotate_support p hm α ha h₀
  exact support p α ha h₀ e (by omega) q a ψ t

end FTQCLean.AharonovBenOr.RecoveryComplementaryBirth

/-!
## Complementary suffix for native final allocation waits

The physical visit and scratch orders are unchanged by recompiling the
paired predicate. Reuse their copy and workspace matrix columns but
use the complementary code in the remaining gates and flag projection.
The wait location is the original allocated site at its own tick,
not the effective gate used to establish the support bound.
-/

namespace FTQCLean.AharonovBenOr.RecoveryComplementaryAllocationWait

open PreparedFactory FactoryProbes FactoryOutputRecovery RecoveryFaultLocations

variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]

variable (p : ℕ) [Fact p.Prime]

variable {k : ℕ}

local notation "W" => I → ZMod p
local notation "TRef" => TailReference R I p
local notation "Input" => PairedReplacement.Input TRef I p
local notation "Raw" => I → PairedReplacement.Probe I p

local instance : DecidableEq TRef := inferInstance
local instance : DecidableEq (PairedReplacement.Probe I p) := inferInstance
local instance : DecidableEq (PairedReplacement.Live TRef I p) := inferInstance
local instance : DecidableEq (PairedReplacement.Bank I p) := inferInstance
local instance : DecidableEq Input := inferInstance
local instance : DecidableEq (PairedReplacement.Output TRef I p) := inferInstance
local instance : DecidableEq (TailOutput R I p) := inferInstance
local instance : Fintype TRef := inferInstance
local instance : Fintype (PairedReplacement.Live TRef I p) := inferInstance
local instance : Fintype Input := inferInstance
local instance : Fintype (PairedReplacement.Bank I p) := inferInstance
local instance : Fintype (PairedReplacement.Output TRef I p) := inferInstance
local instance : Fintype (TailOutput R I p) := inferInstance

local notation "DitOp" => Matrix (ZMod p) (ZMod p) ℂ

/-- A wait in the existing live source/raw partial basis of the final
copy allocation. The lowered columns are extended by untouched wires. -/
noncomputable def copyWaitColumns (s : FactoryCopyAllocationClock.Final I) (K : DitOp) :
    Matrix (Input × Raw) Input ℂ :=
  Matrix.of fun y x => (1 : Matrix (PairedReplacement.Live TRef I p)
    (PairedReplacement.Live TRef I p) ℂ) y.1.1 x.1 *
    FactoryCopyAllocationClock.Slot.columns p s K (y.1.2, y.2) x.2

/-- Final copy allocation with the complementary lane circuit. -/
noncomputable def copyWait (C D : Set W) (s : FactoryCopyAllocationClock.Final I)
    (K : DitOp) (f : W) : Matrix (TailOutput R I p) Input ℂ :=
  FinalFactoryFault.projectReport p f *
    (ElementaryReplacement.swapColumns p TRef *
      ((((1 : Matrix Input Input ℂ) ⊗ₖ PairedReplacement.predicateBank p C D) *
        Matrix.basisInclusion (PairedReplacement.allocateBank p)) * copyWaitColumns p s K))

theorem copyWait_resolve (C D : Set W) (s : FactoryCopyAllocationClock.Final I) (K : DitOp) :
    ∃ r : FinalFactoryFault.CopyCut (I := I) p, ∀ f,
      copyWait (R := R) p C D s K f = FinalFactoryFault.copyBranch p C D r f := by
  obtain ⟨t, _, ht⟩ := FactoryCopyAllocationClock.Slot.resolve (I := Bool × I) (J := I)
    (visits := PairedReplacement.visits I) p (fun _ => by simp [PairedReplacement.visits]) s K
  let r : FinalFactoryFault.CopyCut (I := I) p :=
    ⟨t.before, t.gate, t.after, t.cut, t.op, t.supported⟩
  have hs : s.columns p K = RepeatedExtraction.faultColumns r.before r.after r.replacement := ht
  have he : copyWaitColumns (R := R) p s K = FinalFactoryFault.copyColumnsWithFault p r := by
    ext y x
    change (1 : Matrix (PairedReplacement.Live TRef I p) (PairedReplacement.Live TRef I p) ℂ)
      y.1.1 x.1 * s.columns p K (y.1.2, y.2) x.2 = _
    rw [hs]
    rfl
  exact ⟨r, fun f => by
    simp only [copyWait, he, FinalFactoryFault.copyBranch, FinalFactoryFault.prepareWithCopyFault]⟩

/-- Final workspace allocation with all raw reports retained and the
complementary lane schedule applied to the physical columns. -/
noncomputable def workspaceWait (C D : Set W) (s : FactoryWorkspaceClock.Final p I)
    (K : DitOp) (f : W) : Matrix (TailOutput R I p) Input ℂ :=
  FinalFactoryFault.predicateBranchWithColumns p
    (FactoryWorkspaceClock.finalColumns p s C D K * PairedReplacement.copyColumns p TRef) f

theorem workspaceWait_resolve [Nonempty I] (C D : Set W) (s : FactoryWorkspaceClock.Final p I)
    (K : DitOp) :
    ∃ r : FinalFactoryFault.PredicateCut p C D, ∀ f,
      workspaceWait (R := R) p C D s K f =
        FinalFactoryFault.branch p C D (.predicate s.site.1 r) f := by
  obtain ⟨r, hr⟩ := FactoryWorkspaceClock.finalColumns_resolve (R := R) p s C D K
  refine ⟨r, fun f => ?_⟩
  rw [workspaceWait, hr, FinalFactoryFault.predicateBranchWithColumns_bank,
    FinalFactoryFault.branch_predicate_eq_program]

/-- The selected-support bound at one live copy, workspace, or scratch
allocation wait. It does not assert that all held spectator ports have
yet been dispatched to these three physical descriptors. -/
inductive Location (I : Type) (p : ℕ) [Fintype I] [DecidableEq I] [Fact p.Prime] where
  | copy (s : FactoryCopyAllocationClock.Final I)
  | workspace (s : FactoryWorkspaceClock.Final p I)
  | scratch (s : FactoryScratchClock.Slot I)

noncomputable def tailBranch (C D : Set W) (q : Location I p) (K : DitOp) (f : W) :
    Matrix (TailOutput R I p) Input ℂ :=
  match q with
  | .copy s => copyWait p C D s K f
  | .workspace s => workspaceWait p C D s K f
  | .scratch s => s.branch p C D K f

theorem support [Nonempty I] (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin k ↪ I) (hk : k < Fintype.card I) (q : Location I p)
    (K : DitOp) (ψ : R → ℂ) (t : FactoryOutputRecord R I p) :
    SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup)
      (branchSlice p (fun f =>
        tailBranch p (zeroLabelCode α h₀ k) (reedSolomon α (Fintype.card I - k)) q K f *
          (nativeBeforeTail p R α ha h₀ e 0).submatrix (tailLayout p).symm id) ψ t) := by
  cases q with
  | copy s =>
    obtain ⟨r, hr⟩ := copyWait_resolve (R := R) p (zeroLabelCode α h₀ k)
      (reedSolomon α (Fintype.card I - k)) s K
    simp_rw [tailBranch, hr]
    exact RecoveryComplementaryFactory.finalCopy_support p α ha h₀ e hk r ψ t
  | workspace s =>
    obtain ⟨r, hr⟩ := workspaceWait_resolve (R := R) p (zeroLabelCode α h₀ k)
      (reedSolomon α (Fintype.card I - k)) s K
    simp_rw [tailBranch, hr]
    exact RecoveryComplementaryFactory.finalTail_support p α ha h₀ e hk (.predicate s.site.1 r) ψ t
  | scratch s =>
    obtain ⟨r, _, hr⟩ := FactoryScratchClock.Slot.resolve (R := R) p s (zeroLabelCode α h₀ k)
      (reedSolomon α (Fintype.card I - k)) K
    simp_rw [tailBranch, hr]
    exact RecoveryComplementaryFactory.finalTail_support p α ha h₀ e hk (.swap r) ψ t

end FTQCLean.AharonovBenOr.RecoveryComplementaryAllocationWait

end

/-!
## Held waits in the recompiled paired allocation

A source probe waiting before final copying finishes is not a spectator:
it may affect still-unwritten copies and is handled by the actual copy
cut. After copying, a wait on the original probe can be moved to that
same unread probe at output. Both the selected and spare data words
still feed elementary selection, and are handled by a physical swap cut.
-/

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

/-!
## Original wait positions in the complementary paired gate programs

Unlike the raw and workspace allocation positions, arithmetic offsets
must be computed against the new complementary schedule. The physical
inventory through each gate is the same fully allocated inventory,
because those two gate programs neither allocate nor measure a port.
-/

section

open scoped Kronecker

namespace FTQCLean.AharonovBenOr.RecoveryComplementaryProgramWait

open PreparedFactory FactoryProbes FactoryOutputRecovery RecoveryFaultLocations
open FactoryWireClock
open FactoryPrivateWireCoverage (ProgramStage)
open FactoryPrivateGateCoverage (Tick Wait)
open FactoryHeldRecordClock (FinalTick)
open RecoveryComplementaryFactory (cleanBranch cleanBranch_eq finalTail_support)
open FactoryTailChronology (HoldCut IdleLocation CompilerIdle)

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

private noncomputable abbrev Src (α : W) (h₀ : ∀ i, α i ≠ 0) (k : ℕ) : Set W :=
  zeroLabelCode α h₀ k

private noncomputable abbrev Dual (α : W) (k : ℕ) : Set W :=
  reedSolomon α (Fintype.card I - k)

abbrev ComplementaryTick (α : W) (h₀ : ∀ i, α i ≠ 0) (k : ℕ) :=
  FinalTick p (Src p α h₀ k) (Dual p α k)

def stage {C D : Set W} (t : FinalTick p C D) : ProgramStage := Tick.stage p (.inr t)

/-- The corrected gate position is computed from its actual lane and
local index; it does not depend on equality of operation labels. -/
noncomputable def occurrence (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I) (t : ComplementaryTick p α h₀ k) :
    Occurrence p ((RecoveryComplementaryFactory.nativeSegments p α ha h₀ e).steps p) := by
  let s := RecoveryComplementaryFactory.nativeSegments p α ha h₀ e
  apply (stage p t |>.slice p s).at p
  refine ⟨Tick.index p (.inr t), ?_⟩
  rcases t with j | j
  · simpa only [s, stage, Tick.stage, Tick.index, ProgramStage.body,
      RecoveryComplementaryFactory.nativeSegments, Schedule.nativeSegments, List.length_map]
      using j.isLt
  · rw [show (stage p (.compiler j) |>.body p s) = s.finalArithmetic from rfl,
      ← RecoveryComplementaryFactory.finalArithmetic_labels p α ha h₀ e, List.length_map]
    exact AddressedLaneClock.Tick.position_lt _ ⟨j.lane, j.gate⟩

/-- The active label at the literal recompiled copy or lane index. -/
theorem operation_occurrence (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I) (t : ComplementaryTick p α h₀ k) :
    operation p (occurrence p α ha h₀ e t) = Tick.label p (.inr t) := by
  rw [occurrence, Slice.operation_at]
  rcases t with j | j
  · simp [operation, stage, Tick.index, Tick.stage, Tick.label, ProgramStage.body,
      RecoveryComplementaryFactory.nativeSegments, Schedule.nativeSegments]
  · simp only [operation, stage, Tick.index, Tick.stage, Tick.label, ProgramStage.body]
    rw [List.getElem_of_eq (RecoveryComplementaryFactory.finalArithmetic_labels p α ha h₀ e).symm,
      List.getElem_map]
    exact congrArg (fun x => Schedule.Step.finalPredicate (p := p) x.1 x.2)
      (AddressedLaneClock.Tick.getElem_position _ ⟨j.lane, j.gate⟩)

/-- The gate program contains neither births nor retirements. -/
private theorem quiet_map {A : Type} (ls : List A) (tag : A → Schedule.Step I p)
    (h : ∀ a, birth p (tag a) = none ∧ retirement p (tag a) = none) :
    (∀ a ∈ ls.map tag, birth p a = none) ∧ (∀ a ∈ ls.map tag, retirement p a = none) := by
  constructor
  · intro a ha
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp ha
    exact (h q).1
  · intro a ha
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp ha
    exact (h q).2

private theorem program_quiet (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I) (t : ComplementaryTick p α h₀ k) :
    let B := (stage p t).body p (RecoveryComplementaryFactory.nativeSegments p α ha h₀ e)
    (∀ a ∈ B, birth p a = none) ∧ (∀ a ∈ B, retirement p a = none) := by
  rcases t with j | j
  · change (∀ a ∈ (PairedReplacement.visits I).map
        (fun q => Schedule.Step.finalCopy (p := p) q.1 q.2), birth p a = none) ∧
      (∀ a ∈ (PairedReplacement.visits I).map
        (fun q => Schedule.Step.finalCopy (p := p) q.1 q.2), retirement p a = none)
    exact quiet_map p _ _ fun _ => ⟨rfl, rfl⟩
  · dsimp only [stage, Tick.stage, ProgramStage.body]
    rw [← RecoveryComplementaryFactory.finalArithmetic_labels p α ha h₀ e]
    exact quiet_map p _ _ fun _ => ⟨rfl, rfl⟩

private theorem prior_unchanged (g : ProgramStage) (s : Schedule.NativeSegments p I)
    (gs : List (Schedule.Step I p)) :
    (g.slice p { s with finalArithmetic := gs }).prior = (g.slice p s).prior := by
  cases g <;> rfl

private theorem ready_of_wait (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I) (t : ComplementaryTick p α h₀ k)
    (w : Wire p I) (hw : IsWait p (occurrence p α ha h₀ e t) w) :
    (stage p t).Ready p w := by
  let g := stage p t
  let orig := Schedule.nativeSegments p α ha h₀ e
  let s := RecoveryComplementaryFactory.nativeSegments p α ha h₀ e
  let A := (g.slice p s).prior
  let B := g.body p s
  let n := Tick.index p (.inr t) + 1
  have he : through p (occurrence p α ha h₀ e t) = A ++ B.take n := by
    rw [occurrence, Slice.through_at]
    rfl
  have hp : A = (g.slice p orig).prior := prior_unchanged p g orig s.finalArithmetic
  obtain ⟨hb, hr⟩ := program_quiet p α ha h₀ e t
  have hl := hw.1
  rw [he, live_append_quiet p A B n hb hr, hp] at hl
  have hv := g.live_prefix_iff p α ha h₀ e 0 w
  simp only [List.take_zero, List.append_nil] at hv
  exact hv.mp hl

/-- Classify the exact wait by the clock of the recompiled program.
Repeated gate labels do not identify their positions. -/
theorem wait_at_tick (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I) (t : ComplementaryTick p α h₀ k)
    (w : Wire p I) (hw : IsWait p (occurrence p α ha h₀ e t) w) :
    ∃ z : Wait p (Src p α h₀ k) (Dual p α k), z.tick p = .inr t ∧ z.wire p = w := by
  apply FactoryPrivateGateCoverage.finalWait_of_inventory p t w
  · exact ready_of_wait p α ha h₀ e t w hw
  · rw [← operation_occurrence p α ha h₀ e t]
    exact hw.2

inductive ProgramWait (C D : Set W) where
  | copy (s : FactoryClockedIdle.FinalSlot p I)
  | compiler (s : FactoryCompilerClock.Slot p C D)
  | data (t : FinalTick p C D) (spare : Bool) (i : I)
  | record (t : FinalTick p C D) (s : FactoryInverseClock.RecordWire p I)
  | probe (t : FactoryCompilerClock.Tick p C D) (i : Bool × I)

def ProgramWait.original {C D : Set W} : ProgramWait p C D → Wait p C D
  | .copy s => .finalCopy s
  | .compiler s => .finalCompiler s
  | .data t b i => .finalData t b i
  | .record t s => .finalRecord t s
  | .probe t i => .finalProbe t i

theorem ProgramWait.exists_of_final {C D : Set W} (z : Wait p C D) (t : FinalTick p C D)
    (h : z.tick p = .inr t) : ∃ q : ProgramWait p C D, q.original p = z := by
  cases z with
  | preCopy s => cases h
  | preCompiler s => cases h
  | preData t s i => cases h
  | preOther t s i => cases h
  | preFourth t i => cases h
  | finalCopy s => exact ⟨.copy s, rfl⟩
  | finalCompiler s => exact ⟨.compiler s, rfl⟩
  | finalData t b i => exact ⟨.data t b i, rfl⟩
  | finalRecord t s => exact ⟨.record t s, rfl⟩
  | finalProbe t i => exact ⟨.probe t i, rfl⟩

noncomputable def tailBranch (C D : Set W) (q : ProgramWait p C D) (K : DitOp) (f : W) :
    Matrix Out In ℂ :=
  match q with
  | .copy s =>
    FinalFactoryFault.predicateBranchWithColumns p
      ((((1 : Matrix In In ℂ) ⊗ₖ PairedReplacement.predicateBank p C D) *
        Matrix.basisInclusion (PairedReplacement.allocateBank p)) *
          FactoryPrivateGateCoverage.finalCopyColumns p s K) f
  | .compiler s => (CompilerIdle.bank s).branch p C D K f
  | .data (.copy n) spare i =>
    (IdleLocation.waiting (.raw ⟨n.val + 1, by omega⟩) spare i).branch p C D K f
  | .data (.compiler t) spare i => (CompilerIdle.data t spare i).branch p C D K f
  | .record t s => t.branch p (s.op p K) f
  | .probe t i => FactoryHeldRecordClock.compilerProbeBranch p C D t i K f

noncomputable def factoryBranch (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I)
    (q : ProgramWait p (Src p α h₀ k) (Dual p α k)) (K : DitOp) (f : W) :
    Matrix Out R ℂ :=
  tailBranch p _ _ q K f * (nativeBeforeTail p R α ha h₀ e 0).submatrix (tailLayout p).symm id

theorem support [Nonempty I] (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I) (hk : k < Fintype.card I)
    (q : ProgramWait p (Src p α h₀ k) (Dual p α k)) (K : DitOp) (ψ : R → ℂ)
    (b : FactoryOutputRecord R I p) :
    SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup)
      (branchSlice p (factoryBranch p α ha h₀ e q K) ψ b) := by
  cases q with
  | copy s =>
    obtain ⟨cut, hc⟩ := FactoryClockedIdle.finalCopy_withReference (R := TRef) p s K
    have he : FactoryPrivateGateCoverage.finalCopyColumns (R := R) p s K =
        FinalFactoryFault.copyColumnsWithFault p cut := Matrix.ext hc
    have hm (f : W) :
        tailBranch (R := R) p (Src p α h₀ k) (Dual p α k) (.copy s) K f =
          FinalFactoryFault.copyBranch p (Src p α h₀ k) (Dual p α k) cut f := by
      rw [tailBranch, he, FinalFactoryFault.copyBranch, FinalFactoryFault.prepareWithCopyFault]
      rfl
    have h (f : W) : factoryBranch (R := R) p α ha h₀ e (.copy s) K f =
        FinalFactoryFault.copyBranch p (Src p α h₀ k) (Dual p α k) cut f *
          (nativeBeforeTail p R α ha h₀ e 0).submatrix (tailLayout p).symm id :=
      congrArg (fun M => M * (nativeBeforeTail p R α ha h₀ e 0).submatrix (tailLayout p).symm id)
        (hm f)
    rw [funext h]
    exact RecoveryComplementaryFactory.finalCopy_support p α ha h₀ e hk cut ψ b
  | compiler s =>
    change SelectedSupport p _
      (branchSlice (R := R) p (fun f => FinalFactoryFault.predicateBranchWithProgram p
        (s.run p (Src p α h₀ k) (Dual p α k) K) f *
          (nativeBeforeTail p R α ha h₀ e 0).submatrix (tailLayout p).symm id) ψ b)
    exact RecoveryComplementaryFactory.finalCompiler_wait_support p α ha h₀ e hk s K ψ b
  | data t spare i =>
    rcases t with j | j
    · let n : HoldCut (I := I) := .raw ⟨j.val + 1, by omega⟩
      obtain ⟨cut, hc⟩ := (IdleLocation.waiting n spare i).resolve (R := TRef) p
        (Src p α h₀ k) (Dual p α k) K
      have he (f : W) : factoryBranch (R := R) p α ha h₀ e (.data (.copy j) spare i) K f =
          FinalFactoryFault.branch p (Src p α h₀ k) (Dual p α k) (.swap cut) f *
            (nativeBeforeTail p R α ha h₀ e 0).submatrix (tailLayout p).symm id :=
        congrArg (fun M => M * (nativeBeforeTail p R α ha h₀ e 0).submatrix (tailLayout p).symm id)
          (hc f)
      rw [funext he]
      exact finalTail_support p α ha h₀ e hk (.swap cut) ψ b
    · obtain ⟨cut, hc⟩ := (CompilerIdle.data j spare i).resolve (R := TRef) p
        (Src p α h₀ k) (Dual p α k) K
      have he (f : W) : factoryBranch (R := R) p α ha h₀ e (.data (.compiler j) spare i) K f =
          FinalFactoryFault.branch p (Src p α h₀ k) (Dual p α k) cut f *
            (nativeBeforeTail p R α ha h₀ e 0).submatrix (tailLayout p).symm id :=
        congrArg (fun M => M * (nativeBeforeTail p R α ha h₀ e 0).submatrix (tailLayout p).symm id)
          (hc f)
      rw [funext he]
      exact finalTail_support p α ha h₀ e hk cut ψ b
  | record t s =>
    have he (f : W) : factoryBranch (R := R) p α ha h₀ e (.record t s) K f =
        ElementaryReplacement.refOutOp p (s.op p K) * cleanBranch p α ha h₀ e f := by
      rw [factoryBranch, tailBranch, FinalTick.branch_transport, Matrix.mul_assoc, cleanBranch_eq]
      rfl
    rw [funext he]
    exact RecoveryComplementaryClock.refOut_clean_support p α ha h₀ e hk (s.op p K) ψ b
  | probe t i =>
    exact RecoveryComplementaryHeldWait.compiler_probe_support p α ha h₀ e hk t i K ψ b

/-- A fixed-record certificate for every idle at the actual final
copy or complementary predicate tick and its identified physical wire. -/
theorem support_at_tick [Nonempty I] (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I) (hk : k < Fintype.card I)
    (t : ComplementaryTick p α h₀ k) (w : Wire p I)
    (hw : IsWait p (occurrence p α ha h₀ e t) w) (K : DitOp) :
    ∃ q : ProgramWait p (Src p α h₀ k) (Dual p α k),
      (q.original p).tick p = .inr t ∧ (q.original p).wire p = w ∧
        ∀ (ψ : R → ℂ) (b : FactoryOutputRecord R I p),
          SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup)
          (branchSlice p (factoryBranch p α ha h₀ e q K) ψ b) := by
  obtain ⟨z, hz, hw'⟩ := wait_at_tick p α ha h₀ e t w hw
  obtain ⟨q, hq⟩ := ProgramWait.exists_of_final p z t hz
  exact ⟨q, by rwa [hq], by rwa [hq], support p α ha h₀ e hk q K⟩

/-- Membership in the two final program intervals is defined solely
by the positions in the recompiled master list. -/
def IsProgram (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin k ↪ I)
    (j : Occurrence p ((RecoveryComplementaryFactory.nativeSegments p α ha h₀ e).steps p)) :
    Prop :=
  let s := RecoveryComplementaryFactory.nativeSegments p α ha h₀ e
  ((ProgramStage.finalCopy.slice p s).Contains p j) ∨
    ((ProgramStage.finalPredicate.slice p s).Contains p j)

/-- Invert the interval embedding of the final-copy or complementary
arithmetic position without comparing potentially repeated labels. -/
theorem occurrence_exists (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin k ↪ I)
    (j : Occurrence p ((RecoveryComplementaryFactory.nativeSegments p α ha h₀ e).steps p))
    (h : IsProgram p α ha h₀ e j) : ∃ t, occurrence p α ha h₀ e t = j := by
  let s := RecoveryComplementaryFactory.nativeSegments p α ha h₀ e
  rcases h with h | h
  · obtain ⟨n, hn⟩ := (ProgramStage.finalCopy.slice p s).at_exists p j h
    have hn' : n.val < (PairedReplacement.visits I).length := by
      simpa only [s, ProgramStage.body, RecoveryComplementaryFactory.nativeSegments,
        Schedule.nativeSegments, List.length_map] using n.isLt
    refine ⟨.copy ⟨n.val, hn'⟩, ?_⟩
    rw [← hn]
    exact Fin.ext rfl
  · obtain ⟨n, hn⟩ := (ProgramStage.finalPredicate.slice p s).at_exists p j h
    have hn' : n.val < (AddressedLaneClock.schedule (I := I)
        (PairedReplacement.laneSchedule p (Src p α h₀ k) (Dual p α k))).length := by
      simpa only [s, ProgramStage.body, ← RecoveryComplementaryFactory.finalArithmetic_labels,
        List.length_map] using n.isLt
    obtain ⟨t, ht⟩ := AddressedLaneClock.exists_tick_at _ ⟨n.val, hn'⟩
    refine ⟨.compiler ⟨t.lane, t.gate⟩, ?_⟩
    rw [← hn]
    apply Fin.ext
    change (ProgramStage.finalPredicate.slice p s).prior.length +
        t.position (PairedReplacement.laneSchedule p (Src p α h₀ k) (Dual p α k)) =
      (ProgramStage.finalPredicate.slice p s).prior.length + n.val
    exact congrArg (_ + ·) ht

/-- The selected word bound at a literal master-program occurrence,
with the witness still naming that occurrence and its original wire. -/
theorem support_at_occurrence [Nonempty I] (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I) (hk : k < Fintype.card I)
    (j : Occurrence p ((RecoveryComplementaryFactory.nativeSegments p α ha h₀ e).steps p))
    (h : IsProgram p α ha h₀ e j) (w : Wire p I) (hw : IsWait p j w)
    (K : DitOp) :
    ∃ (t : ComplementaryTick p α h₀ k) (q : ProgramWait p (Src p α h₀ k) (Dual p α k)),
      occurrence p α ha h₀ e t = j ∧
        (q.original p).tick p = .inr t ∧ (q.original p).wire p = w ∧
        ∀ (ψ : R → ℂ) (b : FactoryOutputRecord R I p),
          SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup)
          (branchSlice p (factoryBranch p α ha h₀ e q K) ψ b) := by
  obtain ⟨t, rfl⟩ := occurrence_exists p α ha h₀ e j h
  obtain ⟨q, hq, hw', hs⟩ := support_at_tick (R := R) p α ha h₀ e hk t w hw K
  exact ⟨t, q, rfl, hq, hw', hs⟩

end FTQCLean.AharonovBenOr.RecoveryComplementaryProgramWait

end

/-!
## Active replacements in the complementary paired programs

The two gate programs use different port types. A copy SUM can
affect the original probe and one resident copy; a compiled predicate
gate acts on one lane. In both cases the cut is reconstructed from
the actual position and carries its port support into the branch theorem.
-/

namespace FTQCLean.AharonovBenOr.RecoveryComplementaryProgramActive

open PreparedFactory FactoryProbes FactoryOutputRecovery RecoveryFaultLocations FactoryWireClock
open RecoveryComplementaryProgramWait (ComplementaryTick occurrence IsProgram)
open FactoryPrivateGateCoverage (Tick)
open FactoryHeldRecordClock (FinalTick)

variable {I : Type} [Fintype I] [DecidableEq I]

variable (p : ℕ) [Fact p.Prime]

variable {R : Type} [Fintype R] [DecidableEq R]

variable {k : ℕ}

local notation "W" => I → ZMod p
local notation "Out" => TailOutput R I p
local notation "Cpy" => RepeatedExtraction.Basis (Bool × I) I p
local notation "Lane" => PairedReplacement.Lane I p
local notation "CopySite" => RepeatedExtraction.Site (Bool × I) I

/-- The two addressed ports of one physical probe copy SUM. -/
noncomputable def copyPorts (j : Fin (PairedReplacement.visits I).length) :
    Finset CopySite :=
  (RepeatedExtraction.extractionGate (p := p) (PairedReplacement.visits I)[j.val]).addressed.ports

private noncomputable abbrev Src (α : W) (h₀ : ∀ i, α i ≠ 0) (k : ℕ) : Set W :=
  zeroLabelCode α h₀ k

private noncomputable abbrev Dual (α : W) (k : ℕ) : Set W :=
  reedSolomon α (Fintype.card I - k)

private theorem split_at {A : Type} (xs : List A) (t : Fin xs.length) :
    xs = xs.take t.val ++ xs[t.val] :: xs.drop (t.val + 1) := by
  have h := List.take_append_drop (t.val + 1) xs
  rw [List.take_succ_eq_append_getElem t.isLt, List.append_assoc] at h
  exact h.symm

/-- The replacement is on the source and resident ports of this
precise occurrence of the copy SUM. -/
noncomputable def copyCut (j : Fin (PairedReplacement.visits I).length) (K : Matrix Cpy Cpy ℂ)
    (hK : K ∈ ManyBody.supportedOperators (fun _ : CopySite => ZMod p) (copyPorts p j)) :
    FinalFactoryFault.CopyCut (I := I) p :=
  let xs := PairedReplacement.visits I
  ⟨xs.take j.val, xs[j.val], xs.drop (j.val + 1), split_at xs j, K, hK⟩

/-- The cut is within the lane at the compiler's actual local index;
no search for the first occurrence of a repeated gate is involved. -/
noncomputable def predicateCut {C D : Set W} (j : FactoryCompilerClock.Tick p C D)
    (K : Matrix Lane Lane ℂ)
    (hK : K ∈ ManyBody.supportedOperators (fun _ : PairedReplacement.LaneSite I p => ZMod p)
      (j.activeGate p C D).addressed.ports) : FinalFactoryFault.PredicateCut p C D :=
  let xs := PairedReplacement.laneSchedule p C D
  ⟨xs.take j.gate.val, j.activeGate p C D, xs.drop (j.gate.val + 1),
    split_at xs j.gate, K, hK⟩

/-- Supported replacement inputs depend on the actual active program
gate and therefore cannot put a copy operator on a predicate lane. -/
def Replacement {C D : Set W} : FinalTick p C D → Type
  | .copy j => { K : Matrix Cpy Cpy ℂ //
      K ∈ ManyBody.supportedOperators (fun _ : CopySite => ZMod p) (copyPorts p j) }
  | .compiler j => { K : Matrix Lane Lane ℂ //
      K ∈ ManyBody.supportedOperators (fun _ : PairedReplacement.LaneSite I p => ZMod p)
        (j.activeGate p C D).addressed.ports }

local notation "TRef" => TailReference R I p

local instance : DecidableEq TRef := inferInstance
local instance : Fintype TRef := inferInstance
local instance : Fintype Out := inferInstance
local instance : DecidableEq Out := FinalFactoryFault.finalDecEqWork p

/-- Raw output operator with exactly the chosen gate replaced. The
unaffected parts of the factory are not replaced by projected data
states; the clean native head and full recorded tail remain. -/
noncomputable def branch (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin k ↪ I) (t : ComplementaryTick p α h₀ k) (K : Replacement p t) (f : W) :
    Matrix Out R ℂ :=
  match t, K with
  | .copy j, K =>
    FinalFactoryFault.copyBranch p (Src p α h₀ k) (Dual p α k)
      (copyCut p j K.val K.property) f *
      (nativeBeforeTail p R α ha h₀ e 0).submatrix (tailLayout p).symm id
  | .compiler j, K =>
    FinalFactoryFault.branch p (Src p α h₀ k) (Dual p α k)
      (.predicate (j.activeLane p _ _) (predicateCut p j K.val K.property)) f *
      (nativeBeforeTail p R α ha h₀ e 0).submatrix (tailLayout p).symm id

/-- Either type of replacement satisfies the same selected-word
bound on every fixed raw report and all retained registers. -/
theorem support (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin k ↪ I) (hk : k < Fintype.card I)
    (t : ComplementaryTick p α h₀ k) (K : Replacement p t)
    (ψ : R → ℂ) (b : FactoryOutputRecord R I p) :
    SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup)
      (branchSlice p (branch p α ha h₀ e t K) ψ b) := by
  cases t with
  | copy j =>
    exact RecoveryComplementaryFactory.finalCopy_support p α ha h₀ e hk
      (copyCut p j K.val K.property) ψ b
  | compiler j =>
    exact RecoveryComplementaryFactory.finalTail_support p α ha h₀ e hk
      (.predicate (j.activeLane p _ _) (predicateCut p j K.val K.property)) ψ b

/-- Recover the type of replacement from a master-list occurrence;
once recovered, every supported matrix at that occurrence is covered. -/
theorem support_at_occurrence (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin k ↪ I) (hk : k < Fintype.card I)
    (j : Occurrence p ((RecoveryComplementaryFactory.nativeSegments p α ha h₀ e).steps p))
    (hj : IsProgram p α ha h₀ e j) :
    ∃ t : ComplementaryTick p α h₀ k, occurrence p α ha h₀ e t = j ∧
      operation p j = Tick.label p (.inr t) ∧
      ∀ (K : Replacement p t) (ψ : R → ℂ) (b : FactoryOutputRecord R I p),
        SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup)
          (branchSlice p (branch p α ha h₀ e t K) ψ b) := by
  obtain ⟨t, rfl⟩ := RecoveryComplementaryProgramWait.occurrence_exists p α ha h₀ e j hj
  exact ⟨t, rfl, RecoveryComplementaryProgramWait.operation_occurrence p α ha h₀ e t,
    support p α ha h₀ e hk t⟩

end FTQCLean.AharonovBenOr.RecoveryComplementaryProgramActive
