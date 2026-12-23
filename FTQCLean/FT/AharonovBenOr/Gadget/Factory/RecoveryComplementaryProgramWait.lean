/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.RecoveryComplementaryHeldWait

/-!
# Original wait positions in the complementary paired gate programs

Unlike the raw and workspace allocation positions, arithmetic offsets
must be computed against the new complementary schedule. The physical
inventory through each gate is the same fully allocated inventory,
because those two gate programs neither allocate nor measure a port.
-/

open Matrix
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
