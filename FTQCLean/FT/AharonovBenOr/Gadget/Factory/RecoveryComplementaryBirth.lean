/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.RecoveryComplementaryFactory
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.Initialization

/-!
# Active births in the complementary final verifier

The final copy bank, predicate workspace, and swap scratch use original
physical initializer labels. An arbitrary output column is not an idle
on a wire that was already allocated. Use the corrected predicate in
each suffix, including the fallback and unnormalized report projection.
-/

open Matrix
open scoped Kronecker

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
