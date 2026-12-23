/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.RecoveryComplementaryBirth
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.CopyAllocationClock
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.WorkspaceClock
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.ScratchClock

/-!
# Complementary suffix for native final allocation waits

The physical visit and scratch orders are unchanged by recompiling the
paired predicate. Reuse their copy and workspace matrix columns but
use the complementary code in the remaining gates and flag projection.
The wait location is the original allocated site at its own tick,
not the effective gate used to establish the support bound.
-/

open Matrix
open scoped Kronecker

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
