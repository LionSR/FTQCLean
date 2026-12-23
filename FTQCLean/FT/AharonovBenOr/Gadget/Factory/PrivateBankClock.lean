/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.CopyAllocationClock
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.HeldRecordClock

/-!
# Recorded branches of the two private-bank allocation clocks

The two physical banks each have separate copy-target and compiler
workspace initializer lists. A location on either list admits its
own partial basis and one actual later gate replacement.
-/

open Matrix

namespace FTQCLean.AharonovBenOr.FactoryPrivateBankClock

open PreparedFactory

variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
variable (p : ℕ) [Fact p.Prime]

local notation "W" => I → ZMod p
local notation "DitOp" => Matrix (ZMod p) (ZMod p) ℂ

/-- Individual initialization waits in the two distinct physical banks. -/
inductive Wait (I : Type) [Fintype I] [DecidableEq I] where
  | preliminaryCopy (slot : FactoryCopyAllocationClock.Preliminary I)
  | preliminaryWorkspace (slot : FactoryWorkspaceClock.Preliminary p I)
  | finalCopy (slot : FactoryCopyAllocationClock.Final I)
  | finalWorkspace (slot : FactoryWorkspaceClock.Final p I)

/-- The whole native circuit with one local idle replacement at the
physical initializer tick. Both reports and live reference are kept. -/
noncomputable def Wait.branch (j : Wait p I) (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (K : DitOp) (f : W) :
    Matrix (TailOutput R I p) R ℂ :=
  match j with
  | .preliminaryCopy s => FactoryCopyAllocationClock.preliminaryBranch p α ha h₀ e s K f
  | .preliminaryWorkspace s => FactoryWorkspaceClock.preliminaryBranch p α ha h₀ e s K f
  | .finalCopy s => FactoryCopyAllocationClock.finalBranch p α ha h₀ e s K f
  | .finalWorkspace s => FactoryWorkspaceClock.finalBranch p α ha h₀ e s K f

/-- Every declared wait resolves to an original native gate, with one
witness valid for all unnormalized report branches. -/
theorem Wait.resolve [Nonempty I] (j : Wait p I) (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (K : DitOp) :
    ∃ r : LocatedFault p α ha h₀ e, ∀ f : W, j.branch (R := R) p α ha h₀ e K f = r.branch p f := by
  cases j with
  | preliminaryCopy s =>
    obtain ⟨r, hr⟩ := FactoryCopyAllocationClock.preliminaryBranch_resolve (R := R) p α ha h₀ e s K
    exact ⟨.preliminaryCopy r, hr⟩
  | preliminaryWorkspace s =>
    obtain ⟨r, hr⟩ := FactoryWorkspaceClock.preliminaryBranch_resolve (R := R) p α ha h₀ e s K
    exact ⟨.preliminaryPredicate s.site.1 r, hr⟩
  | finalCopy s =>
    obtain ⟨r, hr⟩ := FactoryCopyAllocationClock.finalBranch_resolve (R := R) p α ha h₀ e s K
    exact ⟨.finalCopy r, hr⟩
  | finalWorkspace s =>
    obtain ⟨r, hr⟩ := FactoryWorkspaceClock.finalBranch_resolve (R := R) p α ha h₀ e s K
    exact ⟨.finalTail (.predicate s.site.1 r), hr⟩

/-- The two preliminary allocation clocks use the actual raw visit
list and native workspace initializer order. -/
inductive PreliminaryTick (I : Type) [Fintype I] [DecidableEq I] where
  | copy (t : Fin (FactoryCopyAllocationClock.targets (PrivateRejectionFlags.visits I)).length)
  | workspace (t : Fin (FactoryWorkspaceClock.allocationOrder (J := I) (A := I) p).length)

def PreliminaryTick.cut {C : Set W} : PreliminaryTick p I → FactoryFrontierClock.HeldCut p C
  | .copy t => .copyAllocation t
  | .workspace t => .workspaceAllocation t

abbrev Tick (I : Type) [Fintype I] [DecidableEq I] :=
  PreliminaryTick p I ⊕ FactoryTailChronology.AllocationTick p I

def Wait.tick : Wait p I → Tick p I
  | .preliminaryCopy s => .inl (.copy s.tick)
  | .preliminaryWorkspace s => .inl (.workspace s.tick)
  | .finalCopy s => .inr (.copy s.tick)
  | .finalWorkspace s => .inr (.workspace s.tick)

open FactoryInitialization (Initializer)

omit [DecidableEq I] in
/-- Each workspace tick addresses a genuine noncopy site. -/
private theorem workspace_site {A : Type} [Fintype A]
    (t : Fin (FactoryWorkspaceClock.allocationOrder (J := I) (A := A) p).length) :
    ∀ a : A, (FactoryWorkspaceClock.allocationOrder (J := I) (A := A) p)[t.val].2 ≠
      .raw (some a) := by
  let v := (FactoryWorkspaceClock.allocationOrder (J := I) (A := A) p)[t.val]
  have hm : v ∈ FactoryWorkspaceClock.allocationOrder p := List.getElem_mem t.isLt
  unfold FactoryWorkspaceClock.allocationOrder at hm
  rw [List.mem_flatMap] at hm
  obtain ⟨lane, _, hm⟩ := hm
  obtain ⟨site, hs, h⟩ := List.mem_map.mp hm
  intro a he
  change v.2 = .raw (some a) at he
  have hh := congrArg Prod.snd h
  change site = v.2 at hh
  rw [he] at hh
  subst site
  simp [Schedule.isCopySite] at hs

/-- Use the actual occurrence to identify the private initializer,
including its copied-source label or workspace site. -/
noncomputable def initializer {d : ℕ} {e : Fin d ↪ I} :
    Tick p I → Initializer p e
  | .inl (.copy t) =>
    let v := (PrivateRejectionFlags.visits I)[t.val]'(by
      simpa [FactoryCopyAllocationClock.targets] using t.isLt)
    .preliminaryCopy v.1 v.2
  | .inl (.workspace t) =>
    let v := (FactoryWorkspaceClock.allocationOrder (J := I) (A := I) p)[t.val]
    .preliminaryWorkspace v.1 ⟨v.2, workspace_site p t⟩
  | .inr (.copy t) =>
    let v := (PairedReplacement.visits I)[t.val]'(by
      simpa [FactoryCopyAllocationClock.targets] using t.isLt)
    .finalCopy v.1 v.2
  | .inr (.workspace t) =>
    let v := (FactoryWorkspaceClock.allocationOrder (J := I) (A := Bool × I) p)[t.val]
    .finalWorkspace v.1 ⟨v.2, workspace_site p t⟩

/-- Both bank kinds and both phases use actual initializer steps of
the native schedule, even when an outer held register takes the fault. -/
theorem initializer_step_mem (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I)
    (t : Tick p I) :
    (initializer (e := e) p t).step p ∈ Schedule.nativeSchedule p α ha h₀ e :=
  (initializer p t).step_mem p α ha h₀ e

/-- The physically held sites outside each bank's own live-site index.
The fourth word only joins this index after the preliminary copy;
the two paired probe words only join after the final copy. -/
inductive HeldWait (I : Type) [Fintype I] [DecidableEq I] where
  | preData (t : PreliminaryTick p I) (port : FactoryFrontierClock.DataPort) (i : I)
  | preOther (t : PreliminaryTick p I) (word : FactoryEarlyLifetimes.Word) (i : I)
  | preFourth (t : Fin (FactoryWorkspaceClock.allocationOrder (J := I) (A := I) p).length) (i : I)
  | finalData (t : FactoryTailChronology.AllocationTick p I) (spare : Bool) (i : I)
  | finalRecord (t : FactoryTailChronology.AllocationTick p I)
      (wire : FactoryInverseClock.RecordWire p I)
  | finalProbe (t : Fin (FactoryWorkspaceClock.allocationOrder (J := I) (A := Bool × I) p).length)
      (i : Bool × I)

def HeldWait.tick : HeldWait p I → Tick p I
  | .preData t _ _ | .preOther t _ _ => .inl t
  | .preFourth t _ => .inl (.workspace t)
  | .finalData t _ _ | .finalRecord t _ => .inr t
  | .finalProbe t _ => .inr (.workspace t)

local notation "TRef" => TailReference R I p
local instance : DecidableEq TRef := inferInstance
local instance : Fintype (TailInput R I p) := inferInstance
local instance : Fintype (TailOutput R I p) := inferInstance

/-- Run the full factory at a held allocation wait, with each phase using
the physical partial-bank map at that tick. -/
noncomputable def HeldWait.branch (z : HeldWait p I) (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (K : DitOp) (f : W) :
    Matrix (TailOutput R I p) R ℂ :=
  match z with
  | .preData t port i => (t.cut p).branch p α ha h₀ e port i K f
  | .preOther t w i =>
    (FactoryEarlyLifetimes.Slot.preliminary (t.cut p) w).branch p α ha h₀ e i K f
  | .preFourth t i => FactoryHeldRecordClock.preliminaryAllocationBranch p α ha h₀ e t i K f
  | .finalData t spare i =>
    t.branch p (zeroLabelCode α h₀ d) (reedSolomon α (2 * d + 1))
      (FactoryTailChronology.dataWaitOp p spare i K) f *
      (nativeBeforeTail p R α ha h₀ e 0).submatrix (tailLayout p).symm id
  | .finalRecord t s => FactoryHeldRecordClock.finalAllocationBranch p α ha h₀ e t s K f
  | .finalProbe t i => FactoryHeldRecordClock.pairedProbeAllocationBranch p α ha h₀ e t i K f

/-- A held wait resolves either to a gate in the native circuit or
to the identical dit operator on a retained output register. -/
inductive Witness (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) where
  | gate (c : LocatedFault p α ha h₀ e)
  | earlyRecord (s : FactoryInverseClock.RecordWire p I)
  | pairedProbe (i : Bool × I)

noncomputable def Witness.branch [Nonempty I] {α : W} {ha : Function.Injective α}
    {h₀ : ∀ i, α i ≠ 0} {d : ℕ} {e : Fin d ↪ I}
    (v : Witness p α ha h₀ e) (K : DitOp) (f : W) : Matrix (TailOutput R I p) R ℂ :=
  match v with
  | .gate c => c.branch p f
  | .earlyRecord s => ElementaryReplacement.refOutOp (R := TRef) (I := I) p (s.op p K) *
      nativeFactoryBranch p R α ha h₀ e 0 f
  | .pairedProbe i =>
    FactoryClockedIdle.heldOutputOp p ((FactorySelectionLifetime.Wire.probe i).op p K) *
      nativeFactoryBranch p R α ha h₀ e 0 f

/-- The exact witness covers all report branches and retains every
output register together with the arbitrary reference. -/
theorem HeldWait.resolve [Nonempty I] (z : HeldWait p I) (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (K : DitOp) :
    ∃ v : Witness p α ha h₀ e, ∀ f : W,
      z.branch (R := R) p α ha h₀ e K f = v.branch p K f := by
  cases z with
  | preData t port i =>
    obtain ⟨c, hc⟩ := (FactoryFrontierClock.Idle.held (t.cut p) i port).resolve
      (R := R) p α ha h₀ e K
    exact ⟨.gate c, hc⟩
  | preOther t w i =>
    obtain ⟨c, hc⟩ := (FactoryEarlyLifetimes.Slot.preliminary (t.cut p) w).resolve
      (R := R) p α ha h₀ e i K
    exact ⟨.gate c, hc⟩
  | preFourth t i =>
    exact ⟨.earlyRecord (.fourth i), fun f =>
      FactoryHeldRecordClock.preliminaryAllocationBranch_terminal p α ha h₀ e t i K f⟩
  | finalData t spare i =>
    obtain ⟨c, hc⟩ := t.resolveData (R := TRef) p (zeroLabelCode α h₀ d)
      (reedSolomon α (2 * d + 1)) spare i K
    refine ⟨.gate (.finalTail (.swap c)), fun f => ?_⟩
    dsimp only [HeldWait.branch, Witness.branch]
    rw [hc]
    rfl
  | finalRecord t s =>
    exact ⟨.earlyRecord s, fun f =>
      FactoryHeldRecordClock.finalAllocationBranch_terminal p α ha h₀ e t s K f⟩
  | finalProbe t i =>
    exact ⟨.pairedProbe i, fun f =>
      FactoryHeldRecordClock.pairedProbeAllocationBranch_terminal p α ha h₀ e t i K f⟩

/-- An allocation idle is either on a resident in-bank site or on a
held wire from the remainder of the physical live register. -/
private theorem resolve [Nonempty I] (z : Wait p I ⊕ HeldWait p I) (α : W)
    (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (K : DitOp) :
    ∃ v : Witness p α ha h₀ e, ∀ f : W,
      (match z with
        | .inl b => b.branch (R := R) p α ha h₀ e K f
        | .inr h => h.branch (R := R) p α ha h₀ e K f) = v.branch p K f := by
  cases z with
  | inl b =>
    obtain ⟨r, hr⟩ := b.resolve (R := R) p α ha h₀ e K
    exact ⟨.gate r, hr⟩
  | inr h => exact h.resolve p α ha h₀ e K

/-- Each declared bank or held idle belongs to a native initializer
occurrence and its exact witness covers all final reports. -/
theorem coverage [Nonempty I] (z : Wait p I ⊕ HeldWait p I) (α : W)
    (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (K : DitOp) :
    ∃ v : Witness p α ha h₀ e,
      ((initializer (e := e) p (z.elim (Wait.tick p) (HeldWait.tick p))).step p ∈
        Schedule.nativeSchedule p α ha h₀ e) ∧
      ∀ f : W, (match z with
        | .inl b => b.branch (R := R) p α ha h₀ e K f
        | .inr h => h.branch (R := R) p α ha h₀ e K f) = v.branch p K f := by
  obtain ⟨v, hv⟩ := resolve (R := R) p z α ha h₀ e K
  exact ⟨v, initializer_step_mem p α ha h₀ e _, hv⟩

end FTQCLean.AharonovBenOr.FactoryPrivateBankClock
