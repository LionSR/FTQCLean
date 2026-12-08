/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.BankAllocationClock
import FTQCLean.FT.AharonovBenOr.FactoryWorkspaceInitialization
import FTQCLean.FT.AharonovBenOr.FactoryPreliminaryChronology

/-!
# Individual workspace allocation in the two private compiler banks

The actual copy outputs occupy the raw source-labelled sites of
all lanes before workspace allocation. Each initializer adds one
noncopy site in the native lane-major order. Projection of the live
prefix to a lane gives the exact partial configuration for an idle
there, even when another lane is currently being initialized.
-/

open Matrix
open scoped Kronecker

namespace FTQCLean.AharonovBenOr.FactoryWorkspaceClock

open AddressedFaultSupport (eval)
open FactoryInitialization (FirstTouch WorkspaceSite workspace_blank)
open PreparedFactory
open ElementaryReplacement (coordinates)

variable {A J I R : Type} [Fintype A] [DecidableEq A] [Fintype J] [DecidableEq J]
variable (p : ℕ) [Fact p.Prime]

local notation "LaneSite" => PrivateRejectionFlags.CompilerSite A p
local notation "Lane" => LaneSite → ZMod p
local notation "RawWord" => A → ZMod p

/-- The copy outputs are initially resident, including in lanes whose
compiler work has not begun to allocate. -/
noncomputable def copiedSites : Finset (J × LaneSite) :=
  Finset.univ.filter (fun s => Schedule.isCopySite s.2)

/-- The exact native compiler initializer order, before any arithmetic. -/
noncomputable def allocationOrder : List (J × LaneSite) :=
  (coordinates J).flatMap fun j =>
    ((Finset.univ : Finset LaneSite).toList.filter (fun s => !Schedule.isCopySite s)).map (j, ·)

abbrev Slot (J A : Type) [Fintype J] [DecidableEq J] [Fintype A] [DecidableEq A] :=
  BankAllocationClock.Slot (copiedSites (J := J) (A := A) p) (allocationOrder p)

/-- Projection of the actual global live prefix to the specified lane. -/
noncomputable def Slot.laneLive (s : Slot p J A) (j : J) : Finset LaneSite :=
  Finset.univ.filter fun t => (j, t) ∈ BankAllocationClock.live (copiedSites p)
    (allocationOrder p) (s.tick.val + 1)

/-- Insert the already populated raw word into its source-labelled
sites and initialize the other sites in zero. -/
def laneInput : RawWord ↪ Lane where
  toFun := PrivateRejectionFlags.cleanLane p
  inj' := by
    intro x y h
    funext i
    exact congrFun h (.raw (some i))

private theorem lane_zero_off (s : Slot p J A) (j : J) (x : RawWord) (t : LaneSite)
    (h : t ∉ s.laneLive p j) : laneInput p x t = 0 := by
  have ht : ∀ a : A, t ≠ .raw (some a) := by
    intro a he
    apply h
    simp only [Slot.laneLive, Finset.mem_filter, Finset.mem_univ, true_and]
    apply Finset.mem_union_left
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [he]; rfl⟩
  exact workspace_blank p (⟨t, ht⟩ : WorkspaceSite A p) x

/-- The bank map at an individual workspace initializer, up to and
including the lane arithmetic. The affected lane uses a rectangular
prefix and suffix from its actual partial basis. The other lanes'
blank initializers compose to their ordinary allocation. -/
noncomputable def Slot.bankColumns (s : Slot p J A) (gs : List (FeedbackGate LaneSite p))
    (K : Matrix (ZMod p) (ZMod p) ℂ) : Matrix (J → Lane) (J → RawWord) ℂ :=
  let M := eval (gs.map FeedbackGate.addressed)
  Matrix.piKronecker fun j => if j = s.site.1 then
    BankAllocationClock.columns (s.laneLive p s.site.1) (laneInput p)
      (lane_zero_off p s s.site.1) ⟨s.site.2, by simp [Slot.laneLive, s.present]⟩ K M
    else M * Matrix.basisInclusion (laneInput p)

/-- The partial lane operator reaches the exact first touching
arithmetic gate. The bank entry compares arbitrary dirty raw inputs
and returns every physical lane including dirty output work. -/
theorem Slot.bank_resolve (s : Slot p J A) (gs : List (FeedbackGate LaneSite p))
    (hgs : ∃ g ∈ gs, s.site.2 ∈ g.addressed.ports) (K : Matrix (ZMod p) (ZMod p) ℂ) :
    ∃ r : AddressedIdle.Replacement FeedbackGate.addressed gs,
      (s.site.2 ∈ r.gate.addressed.ports ∧ ∀ g ∈ r.before, s.site.2 ∉ g.addressed.ports) ∧
      ∀ (y : J → Lane) (x : J → RawWord),
      s.bankColumns p gs K y x = (Matrix.piKronecker fun j => if j = s.site.1 then r.run
        else eval (gs.map FeedbackGate.addressed)) y (fun j => laneInput p (x j)) := by
  let E := ManyBody.placeAt (X := fun _ : LaneSite => ZMod p) s.site.2 K
  have hs : E ∈ ManyBody.supportedOperators (fun _ : LaneSite => ZMod p) {s.site.2} :=
    ManyBody.placeAt_mem_supportedOperators _ _
  obtain ⟨t⟩ := FirstTouch.exists_of_mem p FeedbackGate.addressed gs s.site.2 hgs
  have hr := t.eval_prepend E hs
  let r : AddressedIdle.Replacement FeedbackGate.addressed gs :=
    ⟨t.before, t.gate, t.after, t.cut, t.gate.addressed.op * E,
      mul_mem t.gate.addressed.supported (ManyBody.supportedOperators_mono
        (Finset.singleton_subset_iff.mpr t.touches) hs)⟩
  refine ⟨r, ⟨t.touches, t.untouched⟩, fun y x => ?_⟩
  simp only [Slot.bankColumns, Matrix.piKronecker_apply]
  apply Finset.prod_congr rfl
  intro j _
  by_cases he : j = s.site.1
  · subst j
    simp only [ite_true]
    rw [BankAllocationClock.columns_apply, hr]
    rfl
  · simp only [he, ite_false, Matrix.mul_basisInclusion_apply]

abbrev Preliminary (I : Type) [Fintype I] [DecidableEq I] := Slot p I I
abbrev Final (I : Type) [Fintype I] [DecidableEq I] := Slot p I (Bool × I)

variable [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]

local notation "W" => I → ZMod p
local notation "Held" => PrivateRejectionFlags.LiveData (Spectators R I p) I p
local notation "Copied" => Head R I p × PrivateRejectionFlags.Raw I p
local notation "TRef" => TailReference R I p
local notation "FinalRaw" => I → PairedReplacement.Probe I p
local notation "Input" => TailInput R I p
local notation "Output" => PairedReplacement.Output TRef I p

local instance : DecidableEq (Spectators R I p) := inferInstance
local instance : DecidableEq Held := inferInstance
local instance : DecidableEq (Head R I p) := inferInstance
local instance : DecidableEq Copied := inferInstance
local instance : Fintype (Spectators R I p) := inferInstance
local instance : Fintype Held := inferInstance
local instance : Fintype (Head R I p) := inferInstance
local instance : Fintype Copied := inferInstance
local instance : Fintype (PreBank I p) := inferInstance
local instance : Fintype (WithPreBank R I p) := inferInstance
local instance : DecidableEq (PreBank I p) := inferInstance
local instance : DecidableEq (WithPreBank R I p) := inferInstance
local instance : DecidableEq TRef := inferInstance
local instance : DecidableEq (PairedReplacement.Probe I p) := inferInstance
local instance : DecidableEq (PairedReplacement.Live TRef I p) := inferInstance
local instance : DecidableEq (PairedReplacement.Bank I p) := inferInstance
local instance : DecidableEq Input := inferInstance
local instance : DecidableEq Output := inferInstance
local instance : DecidableEq (TailOutput R I p) := inferInstance
local instance : Fintype TRef := inferInstance
local instance : Fintype (PairedReplacement.Live TRef I p) := inferInstance
local instance : Fintype (PairedReplacement.Bank I p) := inferInstance
local instance : Fintype Input := inferInstance
local instance : Fintype Output := inferInstance
local instance : Fintype (TailOutput R I p) := inferInstance

/-- Actual preliminary workspace columns before weighted coupling. -/
noncomputable def preliminaryColumns (s : Preliminary p I) (C : Set W)
    (K : Matrix (ZMod p) (ZMod p) ℂ) : Matrix (WithPreBank R I p) Copied ℂ :=
  (1 : Matrix (Head R I p) (Head R I p) ℂ) ⊗ₖ
    s.bankColumns p (PrivateRejectionFlags.laneSchedule p C) K

/-- The preliminary compiler with dirty input raw lanes agrees with its
original allocation followed by one supported arithmetic replacement. -/
theorem preliminaryColumns_resolve [Nonempty I] (s : Preliminary p I) (C : Set W)
    (K : Matrix (ZMod p) (ZMod p) ℂ) :
    ∃ r : PredicateLocation p C, preliminaryColumns (R := R) p s C K =
      FactoryPreliminaryChronology.compileAfterCopy p
        (onePredicateLane p C s.site.1
          (predicateLocationMatrix p r.before r.after r.replacement)) := by
  obtain ⟨t, _, ht⟩ := Slot.bank_resolve (A := I) (J := I) p s
    (PrivateRejectionFlags.laneSchedule p C)
    (FeedbackCircuit.tableSchedule_touches (PrivateRejectionFlags.predicateOffset p C) _) K
  let r : PredicateLocation p C := ⟨t.before, t.gate, t.after, t.cut, t.op, t.supported⟩
  refine ⟨r, ?_⟩
  ext y x
  rw [preliminaryColumns, FactoryPreliminaryChronology.compileAfterCopy,
    Matrix.mul_basisInclusion_apply, Matrix.kronecker_apply, Matrix.kronecker_apply]
  exact congrArg (fun z => (1 : Matrix (Head R I p) (Head R I p) ℂ) y.1 x.1 * z) (ht y.2 x.2)

/-- Final paired-workspace columns before the original scratch and selection. -/
noncomputable def finalColumns (s : Final p I) (C D : Set W) (K : Matrix (ZMod p) (ZMod p) ℂ) :
    Matrix Output (Input × FinalRaw) ℂ :=
  (1 : Matrix Input Input ℂ) ⊗ₖ s.bankColumns p (PairedReplacement.laneSchedule p C D) K

/-- The paired predicate, including arbitrary raw inputs, shares the
same exact one-location resolution as the preliminary compiler. -/
theorem finalColumns_resolve [Nonempty I] (s : Final p I) (C D : Set W)
    (K : Matrix (ZMod p) (ZMod p) ℂ) :
    ∃ r : FinalFactoryFault.PredicateCut p C D, finalColumns (R := R) p s C D K =
      ((1 : Matrix Input Input ℂ) ⊗ₖ FinalFactoryFault.predicateWithFault p C D s.site.1 r) *
        Matrix.basisInclusion (PairedReplacement.allocateBank p) := by
  obtain ⟨t, _, ht⟩ := Slot.bank_resolve (A := Bool × I) (J := I) p s
    (PairedReplacement.laneSchedule p C D)
    (FeedbackCircuit.tableSchedule_touches (PairedReplacement.predicateOffset p C D) _) K
  let r : FinalFactoryFault.PredicateCut p C D :=
    ⟨t.before, t.gate, t.after, t.cut, t.op, t.supported⟩
  refine ⟨r, ?_⟩
  ext y x
  rw [finalColumns, Matrix.mul_basisInclusion_apply, Matrix.kronecker_apply, Matrix.kronecker_apply]
  exact congrArg (fun z => (1 : Matrix Input Input ℂ) y.1 x.1 * z) (ht y.2 x.2)

/-- Full preliminary branch with a wait during one workspace initializer. -/
noncomputable def preliminaryBranch (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (s : Preliminary p I)
    (K : Matrix (ZMod p) (ZMod p) ℂ) (f : W) : Matrix (TailOutput R I p) R ℂ :=
  FactoryPreliminaryChronology.finish p α ha h₀ e
    (preliminaryColumns p s (zeroLabelCode α h₀ d) K * PrivateRejectionFlags.copyColumns p Held) f

/-- One native lane replacement represents the wait for all paired
reports, with the actual preliminary bank kept for coherent control. -/
theorem preliminaryBranch_resolve [Nonempty I] (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (s : Preliminary p I)
    (K : Matrix (ZMod p) (ZMod p) ℂ) :
    ∃ r : PredicateLocation p (zeroLabelCode α h₀ d : Set W), ∀ f : W,
      preliminaryBranch (R := R) p α ha h₀ e s K f =
      (LocatedFault.preliminaryPredicate (α := α) (ha := ha) (h₀ := h₀) (e := e) s.site.1 r).branch
        p f := by
  obtain ⟨r, hr⟩ := preliminaryColumns_resolve (R := R) p s (zeroLabelCode α h₀ d) K
  exact ⟨r, fun f => congrArg (fun B => FactoryPreliminaryChronology.finish p α ha h₀ e
    (B * PrivateRejectionFlags.copyColumns p Held) f) hr⟩

/-- Full final branch, with the original private predicate output,
scratch allocation, elementary selection, and flag readout. -/
noncomputable def finalBranch (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (s : Final p I)
    (K : Matrix (ZMod p) (ZMod p) ℂ) (f : W) : Matrix (TailOutput R I p) R ℂ :=
  let C := (zeroLabelCode α h₀ d : Set W)
  let D := (reedSolomon α (2 * d + 1) : Set W)
  FinalFactoryFault.predicateBranchWithColumns p
    (finalColumns p s C D K * PairedReplacement.copyColumns p TRef) f *
    (nativeBeforeTail p R α ha h₀ e 0).submatrix (tailLayout p).symm id

/-- A single gate replacement accounts for the same physical output
branch for every report without cleaning any generated lane. -/
theorem finalBranch_resolve [Nonempty I] (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (s : Final p I)
    (K : Matrix (ZMod p) (ZMod p) ℂ) :
    ∃ r : FinalFactoryFault.PredicateCut p (zeroLabelCode α h₀ d : Set W)
        (reedSolomon α (2 * d + 1) : Set W), ∀ f : W,
      finalBranch (R := R) p α ha h₀ e s K f =
        FinalFactoryFault.factoryBranch p α ha h₀ e (.predicate s.site.1 r) f := by
  obtain ⟨r, hr⟩ := finalColumns_resolve (R := R) p s (zeroLabelCode α h₀ d)
    (reedSolomon α (2 * d + 1)) K
  refine ⟨r, fun f => ?_⟩
  dsimp only [finalBranch, FinalFactoryFault.factoryBranch]
  rw [hr, FinalFactoryFault.predicateBranchWithColumns_bank,
    FinalFactoryFault.branch_predicate_eq_program]

end FTQCLean.AharonovBenOr.FactoryWorkspaceClock
