/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.RecoveryComplementaryEarly

/-!
# Original occurrence IDs in the complementary factory

The original and complementary schedules share the complete prefix
through the inverse Fourier layer. Port sets and live-wire sets agree
at every shared occurrence, including during partial allocation.
-/

open Matrix ManyBody

namespace FTQCLean.AharonovBenOr.RecoveryComplementaryClock

open PreparedFactory FactoryProbes FactoryOutputRecovery
open PreparedFactory.Schedule (Step NativeSegments)
open FactoryWireClock
open ElementaryReplacement (coordinates)

variable {I : Type} [Fintype I] [DecidableEq I]
variable (p : ℕ) [Fact p.Prime]

local notation "W" => I → ZMod p
local notation "DitOp" => Matrix (ZMod p) (ZMod p) ℂ

/-- The entire native prefix before allocating any final paired copies. -/
def earlySteps (s : NativeSegments p I) : List (Step I p) :=
  s.resources ++ s.forward ++ s.preCopyAlloc ++ s.preCopy ++ s.preWorkAlloc ++
    s.preArithmetic ++ s.coupling ++ s.inverse

private def laterSteps (s : NativeSegments p I) : List (Step I p) :=
  s.finalCopyAlloc ++ s.finalCopy ++ s.finalWorkAlloc ++ s.finalArithmetic ++ s.scratch ++
    s.swap ++ s.delay ++ s.read

private theorem steps_eq (s : NativeSegments p I) :
    s.steps p = earlySteps p s ++ laterSteps p s := by
  simp only [NativeSegments.steps, earlySteps, laterSteps, List.append_assoc]

variable {k : ℕ}

/-- Positions of the shared native prefix, independently of its fault status. -/
abbrev EarlyOccurrence (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I) :=
  Occurrence p (earlySteps p (Schedule.nativeSegments p α ha h₀ e))

/-- The original and recompiled schedules have byte-for-byte the same
gate labels in the early prefix. -/
theorem earlySteps_eq (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I) :
    earlySteps p (RecoveryComplementaryFactory.nativeSegments p α ha h₀ e) =
      earlySteps p (Schedule.nativeSegments p α ha h₀ e) := by
  simp only [earlySteps, RecoveryComplementaryFactory.nativeSegments]

noncomputable def originalSlice (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I) :
    Slice p (Schedule.nativeSchedule p α ha h₀ e)
      (earlySteps p (Schedule.nativeSegments p α ha h₀ e)) := by
  refine ⟨[], laterSteps p (Schedule.nativeSegments p α ha h₀ e), ?_⟩
  simpa only [List.nil_append, Schedule.nativeSchedule] using
    steps_eq p (Schedule.nativeSegments p α ha h₀ e)

noncomputable def recompiledSlice (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I) :
    Slice p ((RecoveryComplementaryFactory.nativeSegments p α ha h₀ e).steps p)
      (earlySteps p (Schedule.nativeSegments p α ha h₀ e)) :=
  ⟨[], laterSteps p _, (steps_eq p _).trans (by rw [List.nil_append, earlySteps_eq])⟩

/-- The same original occurrence maps to the same physical index,
operation, and list of preceding operations through the gate. -/
theorem shared_occurrence (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I) (q : EarlyOccurrence p α ha h₀ e) :
    let a := (originalSlice p α ha h₀ e).at p q
    let b := (recompiledSlice p α ha h₀ e).at p q
    a.val = b.val ∧ operation p a = operation p b ∧ through p a = through p b := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simp only [Slice.at, originalSlice, recompiledSlice, List.length_nil]
  · rw [Slice.operation_at, Slice.operation_at]
  · rw [Slice.through_at, Slice.through_at]
    simp only [originalSlice, recompiledSlice]

section

attribute [local irreducible] FactoryWireClock.operation FactoryWireClock.ports
  FactoryWireClock.live FactoryWireClock.before Schedule.nativeSchedule

/-- Each nonbirth port of an actual corrected prefix operation is
already live before that occurrence. -/
theorem early_ports_live_or_birth (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I) (q : EarlyOccurrence p α ha h₀ e)
    (w : Wire p I) (hw : w ∈ ports p (operation p ((recompiledSlice p α ha h₀ e).at p q))) :
    w ∈ live p (before p ((recompiledSlice p α ha h₀ e).at p q)) ∨
      birth p (operation p ((recompiledSlice p α ha h₀ e).at p q)) = some w := by
  obtain ⟨_, hop, _⟩ := shared_occurrence p α ha h₀ e q
  have hw' : w ∈ ports p (operation p ((originalSlice p α ha h₀ e).at p q)) := by
    rw [hop]
    exact hw
  have hbefore : before p ((originalSlice p α ha h₀ e).at p q) =
      before p ((recompiledSlice p α ha h₀ e).at p q) := by
    rw [Slice.before_at, Slice.before_at]
    simp only [originalSlice, recompiledSlice]
  have hp := FactoryWireCoverage.native_ports_live_or_birth p α ha h₀ e
    ((originalSlice p α ha h₀ e).at p q) w hw'
  rw [hop, hbefore] at hp
  exact hp

end

/-- Original occurrence IDs and live wires survive the recompile. -/
theorem shared_wait_iff (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I) (q : EarlyOccurrence p α ha h₀ e)
    (w : Wire p I) :
    IsWait p ((recompiledSlice p α ha h₀ e).at p q) w ↔
      IsWait p ((originalSlice p α ha h₀ e).at p q) w := by
  obtain ⟨_, h₁, h₂⟩ := shared_occurrence p α ha h₀ e q
  unfold IsWait
  rw [h₁, h₂]

/-- The chronological prefix ends at the original inverse Fourier
layer. The assertion depends only on the physical operation label. -/
def earlyLabel (g : Step I p) : Bool :=
  match phase p g with
  | .preparation | .forward | .preliminaryAllocation | .preliminaryCopy |
    .preliminaryArithmetic | .coupling | .inverse => true
  | _ => false

private theorem earlySteps_labels (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I) :
    (earlySteps p (Schedule.nativeSegments p α ha h₀ e)).all (earlyLabel p) = true := by
  classical
  unfold earlySteps Schedule.nativeSegments
  simp only [List.all_append, List.all_flatMap, List.all_map, Function.comp_def,
    List.all_eq_true, Bool.and_eq_true]
  simp only [earlyLabel, phase, implies_true, and_true]
  intro b _ i _
  by_cases hi : i ∈ Set.range e
  · rw [ite_eq_left hi]
  · rw [ite_eq_right hi]

theorem early_operation_label (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I) (q : EarlyOccurrence p α ha h₀ e) :
    earlyLabel p (operation p ((originalSlice p α ha h₀ e).at p q)) = true := by
  rw [Slice.operation_at]
  exact List.all_eq_true.mp (earlySteps_labels p α ha h₀ e) _ (List.getElem_mem q.isLt)

/-- Every actual early active step has its original physical location
descriptor, with all of the active ports and their original payload type. -/
theorem active_at (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I) (q : EarlyOccurrence p α ha h₀ e) :
    ∃ x : FactoryNativeRecovery.ActiveLocation p α ha h₀ e,
      x.occurrence p = (originalSlice p α ha h₀ e).at p q :=
  FactoryNativeRecovery.active_at p _

/-- Every actual quantum wait in the corrected early prefix retains
its original occurrence number and wire in the native clock. -/
theorem wait_at (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I) (q : EarlyOccurrence p α ha h₀ e)
    (w : Wire p I) (hw : IsWait p ((recompiledSlice p α ha h₀ e).at p q) w) :
    ∃ z : FactoryWireCoverage.NativeWait p α ha h₀ e,
      z.occurrence p = (originalSlice p α ha h₀ e).at p q ∧ z.wire p = w := by
  exact FactoryNativeRecovery.wait_at p _ w ((shared_wait_iff p α ha h₀ e q w).mp hw)

open RecoveryComplementaryEarly (Fault ofOriginal)
open FactoryGateIndex (GateReplacement)
open FactoryInitialization (Initializer blockResource)
open FactoryNativeRecovery (ActiveLocation ActiveReplacement Location)

variable {R : Type} [Fintype R] [DecidableEq R]
local notation "Work" => TailOutput R I p

private theorem earlyGate_resolves (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I) (g : FactoryGateIndex.Tick p α ha h₀ e)
    (h : earlyLabel p (g.step p) = true) (K : GateReplacement p g) :
    ∃ f : Fault p α ha h₀ e, ofOriginal p α ha h₀ e (g.fault p K) = some f := by
  cases g with
  | seed b _ | fill b _ =>
    simp only [FactoryGateIndex.Tick.fault, FactoryGateIndex.inResource]
    cases blockResource (coordinates (Fin 5))[b.val] <;> exact ⟨_, rfl⟩
  | forward j => exact ⟨_, rfl⟩
  | coupling j => exact ⟨_, rfl⟩
  | inverse j => exact ⟨_, rfl⟩
  | selection j => simp [earlyLabel, FactoryGateIndex.Tick.step, phase] at h
  | privateProgram t =>
    rcases t with (t | t) | (t | t)
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · simp [earlyLabel, FactoryGateIndex.Tick.step, FactoryPrivateGateCoverage.Tick.label,
        phase] at h
    · simp [earlyLabel, FactoryGateIndex.Tick.step, FactoryPrivateGateCoverage.Tick.label,
        phase] at h

private theorem earlyAllocation_resolves (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I) (hk : 1 ≤ k)
    (g : Initializer p e) (h : earlyLabel p (g.step p) = true) (a : ZMod p → ℂ) :
    ∃ f : Fault p α ha h₀ e,
      ofOriginal p α ha h₀ e (g.location p α ha h₀ e hk a) = some f := by
  cases g with
  | seed b j => cases b <;> exact ⟨_, rfl⟩
  | nonseed b i hi => cases b <;> exact ⟨_, rfl⟩
  | preliminaryCopy j i => exact ⟨_, rfl⟩
  | preliminaryWorkspace j i => exact ⟨_, rfl⟩
  | finalCopy j i | finalWorkspace j i => simp [earlyLabel, Initializer.step, phase] at h
  | scratch i => simp [earlyLabel, Initializer.step, phase] at h

/-- Dispatch an early active fault by its original occurrence, with an
arbitrary native matrix or fresh local ket at that occurrence. The new
branch is exactly the old physical prefix followed by the complementary
hardware, including its changed report projection and swap. -/
theorem active_dispatch [Nonempty I] (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I) (hpos : 1 ≤ k) (hk : k < Fintype.card I)
    (q : EarlyOccurrence p α ha h₀ e) (x : ActiveLocation p α ha h₀ e)
    (hx : x.occurrence p = (originalSlice p α ha h₀ e).at p q) (K : ActiveReplacement p x) :
    ∃ g : Fault p α ha h₀ e, (∀ f : W,
      RecoveryComplementaryEarly.recompile p (zeroLabelCode α h₀ k) (reedSolomon α (2 * k + 1))
        (reedSolomon α (Fintype.card I - k))
        (Location.branch (R := R) p hpos (.inl x) K) f =
      Fault.branch (R := R) p α ha h₀ e g f) ∧
      ∀ (ψ : R → ℂ) (t : FactoryOutputRecord R I p),
        SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup)
          (branchSlice p (Fault.branch p α ha h₀ e g) ψ t) := by
  have h := early_operation_label p α ha h₀ e q
  rw [← hx] at h
  have lift (v : LocatedFault p α ha h₀ e) (g : Fault p α ha h₀ e)
      (hv : ofOriginal p α ha h₀ e v = some g) :
      (∀ f : W, RecoveryComplementaryEarly.recompile p (zeroLabelCode α h₀ k)
        (reedSolomon α (2 * k + 1)) (reedSolomon α (Fintype.card I - k))
        (v.branch (R := R) p) f = Fault.branch p α ha h₀ e g f) ∧
        ∀ (ψ : R → ℂ) (t : FactoryOutputRecord R I p),
          SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup)
            (branchSlice p (Fault.branch p α ha h₀ e g) ψ t) :=
    ⟨RecoveryComplementaryEarly.ofOriginal_recompile p α ha h₀ e v g hv,
      Fault.support p α ha h₀ e hk g⟩
  rcases x with tick | init | terminal
  · rw [ActiveLocation.occurrence, tick.operation_occurrence] at h
    obtain ⟨g, hg⟩ := earlyGate_resolves p α ha h₀ e tick h K
    exact ⟨g, lift (tick.fault p K) g hg⟩
  · rw [ActiveLocation.occurrence, init.property] at h
    obtain ⟨g, hg⟩ := earlyAllocation_resolves p α ha h₀ e hpos init.val.2 h K
    exact ⟨g, lift (init.val.2.location p α ha h₀ e hpos K) g hg⟩
  · rw [ActiveLocation.occurrence, FactoryWireCoverage.terminalOccurrence_operation] at h
    cases terminal <;> simp [earlyLabel, FactoryTerminalClock.Tick.step, phase] at h

local notation "TRef" => TailReference R I p
local instance : Fintype TRef := inferInstance
local instance : DecidableEq TRef := inferInstance
local instance : Fintype (PairedReplacement.Live TRef I p) := inferInstance
local instance : Fintype (PairedReplacement.Bank I p) := inferInstance
local instance : Fintype (PairedReplacement.Output TRef I p) := inferInstance
local instance : Fintype Work := inferInstance
local instance : DecidableEq Work := FinalFactoryFault.finalDecEqWork p

/-- Evaluate an original early branch in the newly compiled paired
suffix. Both parameters refer to the same data and workspace layout. -/
noncomputable abbrev corrected (α : W) (h₀ : ∀ i, α i ≠ 0) (A : W → Matrix Work R ℂ) :=
  RecoveryComplementaryEarly.recompile p (zeroLabelCode α h₀ k)
    (reedSolomon α (2 * k + 1)) (reedSolomon α (Fintype.card I - k)) A

private theorem located_wait [Nonempty I] (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I) (hk : k < Fintype.card I)
    (A : W → Matrix Work R ℂ) (old : LocatedFault p α ha h₀ e)
    (g : Fault p α ha h₀ e) (hm : ∀ f, A f = old.branch p f)
    (hg : ofOriginal p α ha h₀ e old = some g)
    (ψ : R → ℂ) (t : FactoryOutputRecord R I p) :
    SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup)
      (branchSlice p (corrected (k := k) p α h₀ A) ψ t) := by
  unfold corrected
  rw [funext hm, funext (RecoveryComplementaryEarly.ofOriginal_recompile p α ha h₀ e old g hg)]
  exact Fault.support p α ha h₀ e hk g ψ t

/-- An arbitrary operation on the retained early record preserves the clean selected ray. -/
theorem refOut_clean_support (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I) (hk : k < Fintype.card I)
    (E : Matrix TRef TRef ℂ) (ψ : R → ℂ) (t : FactoryOutputRecord R I p) :
    SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup)
      (branchSlice p (fun f => ElementaryReplacement.refOutOp p E *
        RecoveryComplementaryFactory.cleanBranch (R := R) p α ha h₀ e f) ψ t) := by
  let S := syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup
  let B := RecoveryComplementaryFactory.cleanBranch (R := R) p α ha h₀ e
  choose c hc using fun s : TRef =>
    RecoveryComplementaryFactory.clean_selectedScalar p α ha h₀ e hk ψ { t with reference := s }
  have he : branchSlice p (fun f => ElementaryReplacement.refOutOp p E * B f) ψ t =
      (∑ s, E t.reference s * c s) • S := by
    funext x
    rw [branchSlice, ← Matrix.mulVec_mulVec, ElementaryReplacement.refOutOp_mulVec]
    change (∑ s : TRef, E t.reference s * (B t.report *ᵥ ψ)
      (selectedOutputRow p s t.other t.probes t.bank t.scratch x)) = _
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro s _
    have hs : (B t.report *ᵥ ψ)
        (selectedOutputRow p s t.other t.probes t.bank t.scratch x) = (c s • S) x :=
      congrFun (hc s) x
    rw [hs]
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [he]
  exact SelectedSupport.clean p S _

private theorem record_wait (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I) (hk : k < Fintype.card I)
    (A : W → Matrix Work R ℂ) (E : Matrix TRef TRef ℂ)
    (h : ∀ f, A f = ElementaryReplacement.refOutOp p E *
      nativeFactoryBranch p R α ha h₀ e 0 f) (ψ : R → ℂ) (t : FactoryOutputRecord R I p) :
    SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup)
      (branchSlice p (corrected (k := k) p α h₀ A) ψ t) := by
  let cut : FactoryInverseClock.Cut I := ⟨0, by omega⟩
  have h' (f : W) : A f = FactoryInverseClock.recordBranch p α ha h₀ e cut E f :=
    (h f).trans (FactoryInverseClock.recordBranch_terminal (R := R) p α ha h₀ e cut E f).symm
  have he (f : W) : corrected (k := k) p α h₀ A f =
      ElementaryReplacement.refOutOp p E *
        RecoveryComplementaryFactory.cleanBranch (R := R) p α ha h₀ e f := by
    have h'' := funext (FactoryInverseClock.recordBranch_eq_withPredicate (R := R)
      p α ha h₀ e cut E)
    unfold corrected
    rw [funext h', h'']
    unfold FactoryInverseClock.recordBranchWithPredicate
    rw [RecoveryComplementaryEarly.recompile_elementaryTail,
      RecoveryComplementaryFactory.cleanBranch_eq]
    exact FactoryInverseClock.recordBranchWithPredicate_terminal (R := R) p α ha h₀ e cut E _ f
  rw [funext he]
  exact refOut_clean_support p α ha h₀ e hk E ψ t

private theorem inverseProbe_wait [Nonempty I] (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I) (hk : k < Fintype.card I)
    (cut : FactoryInverseClock.Cut I) (q : Bool × I) (K : DitOp)
    (ψ : R → ℂ) (t : FactoryOutputRecord R I p) :
    SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup)
      (branchSlice p (corrected (k := k) p α h₀
        (FactoryInverseClock.probeBranch p α ha h₀ e cut q K)) ψ t) := by
  let D : Set W := reedSolomon α (Fintype.card I - k)
  obtain ⟨c, hc⟩ := FactoryInverseClock.probeBranchWithPredicate_resolve (R := R)
    p α ha h₀ e cut q K D
  have he (f : W) : corrected (k := k) p α h₀
      (FactoryInverseClock.probeBranch (R := R) p α ha h₀ e cut q K) f =
      FinalFactoryFault.copyBranch p (zeroLabelCode α h₀ k) D c f *
        (nativeBeforeTail p R α ha h₀ e 0).submatrix (tailLayout p).symm id := by
    have h := funext (FactoryInverseClock.probeBranch_eq_withPredicate (R := R)
      p α ha h₀ e cut q K)
    unfold corrected
    rw [h]
    unfold FactoryInverseClock.probeBranchWithPredicate
    rw [RecoveryComplementaryEarly.recompile_elementaryTail]
    exact hc f
  rw [funext he]
  exact RecoveryComplementaryFactory.finalCopy_support p α ha h₀ e hk c ψ t

private theorem inverseSpare_wait [Nonempty I] (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I) (hk : k < Fintype.card I)
    (cut : FactoryInverseClock.Cut I) (i : I) (K : DitOp)
    (ψ : R → ℂ) (t : FactoryOutputRecord R I p) :
    SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup)
      (branchSlice p (corrected (k := k) p α h₀
        (FactoryInverseClock.spareBranch p α ha h₀ e cut i K)) ψ t) := by
  let D : Set W := reedSolomon α (Fintype.card I - k)
  obtain ⟨c, hc⟩ := FactoryInverseClock.spareBranchWithPredicate_resolve (R := R)
    p α ha h₀ e cut i K D
  have he (f : W) : corrected (k := k) p α h₀
      (FactoryInverseClock.spareBranch (R := R) p α ha h₀ e cut i K) f =
      FinalFactoryFault.branch p (zeroLabelCode α h₀ k) D (.swap c) f *
        (nativeBeforeTail p R α ha h₀ e 0).submatrix (tailLayout p).symm id := by
    have h := funext (FactoryInverseClock.spareBranch_eq_withPredicate (R := R)
      p α ha h₀ e cut i K)
    unfold corrected
    rw [h]
    unfold FactoryInverseClock.spareBranchWithPredicate
    rw [RecoveryComplementaryEarly.recompile_elementaryTail]
    exact hc f
  rw [funext he]
  exact RecoveryComplementaryFactory.finalTail_support p α ha h₀ e hk (.swap c) ψ t

private theorem long_held_wait [Nonempty I] (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I) (hk : k < Fintype.card I)
    (z : FactoryEarlyLifetimes.Slot p (zeroLabelCode α h₀ k : Set W))
    (i : I) (K : DitOp) (ψ : R → ℂ) (t : FactoryOutputRecord R I p) :
    SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup)
      (branchSlice p (corrected (k := k) p α h₀ (z.branch p α ha h₀ e i K)) ψ t) := by
  cases hw : z.wire p with
  | second =>
    have he (f : W) : z.branch (R := R) p α ha h₀ e i K f =
        FactoryInverseClock.probeBranch p α ha h₀ e ⟨0, by omega⟩ (false, i) K f := by
      simpa only [hw] using z.branch_eq (R := R) p α ha h₀ e i K f
    rw [funext he]
    exact inverseProbe_wait p α ha h₀ e hk _ _ K ψ t
  | spare =>
    have he (f : W) : z.branch (R := R) p α ha h₀ e i K f =
        FactoryInverseClock.spareBranch p α ha h₀ e ⟨0, by omega⟩ i K f := by
      simpa only [hw] using z.branch_eq (R := R) p α ha h₀ e i K f
    rw [funext he]
    exact inverseSpare_wait p α ha h₀ e hk _ i K ψ t

private theorem resource_wait_support [Nonempty I] (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I) (hpos : 1 ≤ k) (hk : k < Fintype.card I)
    (z : FactoryResourceCoverage.Wait p α ha h₀ e) (K : DitOp) (ψ : R → ℂ)
    (t : FactoryOutputRecord R I p) :
    SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup)
      (branchSlice p (corrected (k := k) p α h₀ (z.branch p α ha h₀ e K)) ψ t) := by
  obtain ⟨b, l, F, h⟩ := FactoryResourceClock.Slot.resolveWithResource (R := R)
    p α ha h₀ e hpos z K
  have hg : ∃ g, ofOriginal p α ha h₀ e (FactoryResourceClock.atBlock p α ha h₀ e b l F) =
      some g := by
    fin_cases b <;> exact ⟨_, rfl⟩
  obtain ⟨g, hg⟩ := hg
  exact located_wait p α ha h₀ e hk _ _ g h hg ψ t

private theorem forward_wait_support [Nonempty I] (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I) (hk : k < Fintype.card I)
    (z : FactoryHeadCouplingCoverage.ForwardWait I) (K : DitOp) (ψ : R → ℂ)
    (t : FactoryOutputRecord R I p) :
    SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup)
      (branchSlice p (corrected (k := k) p α h₀ (z.branch p α ha h₀ e K)) ψ t) := by
  cases z with
  | addressed s =>
    obtain ⟨g, h⟩ := s.resolve (R := R) p α ha h₀ e K
    exact located_wait p α ha h₀ e hk _ (.initialGate s.lane g) (.forward s.lane g) h rfl ψ t
  | spare j i =>
    exact long_held_wait p α ha h₀ e hk (.headSpare j) i K ψ t

private theorem preliminary_wait_support [Nonempty I] (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I) (hk : k < Fintype.card I)
    (z : FactoryPreliminaryChronology.Idle p (zeroLabelCode α h₀ k : Set W))
    (K : DitOp) (ψ : R → ℂ) (t : FactoryOutputRecord R I p) :
    SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup)
      (branchSlice p (corrected (k := k) p α h₀ (z.factoryBranch p α ha h₀ e K)) ψ t) := by
  obtain ⟨g, hg⟩ := z.resolve_columns (R := R) p (zeroLabelCode α h₀ k : Set W) K
  cases g with
  | copy g =>
    exact located_wait p α ha h₀ e hk _ (.preliminaryCopy g) (.preliminaryCopy g)
      (fun f => congrArg (fun B => FactoryPreliminaryChronology.finish p α ha h₀ e B f) hg)
      rfl ψ t
  | compiler i g =>
    exact located_wait p α ha h₀ e hk _ (.preliminaryPredicate i g) (.preliminaryPredicate i g)
      (fun f => congrArg (fun B => FactoryPreliminaryChronology.finish p α ha h₀ e B f) hg)
      rfl ψ t

private theorem coupling_cut_support [Nonempty I] (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I) (hk : k < Fintype.card I)
    (cut : FactoryFrontierClock.CouplingCut p I) (K : DitOp) (ψ : R → ℂ)
    (t : FactoryOutputRecord R I p) :
    SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup)
      (branchSlice p (corrected (k := k) p α h₀ (cut.branch p α ha h₀ e K)) ψ t) := by
  obtain ⟨g, hg⟩ := cut.resolve (R := R) p K
  exact located_wait p α ha h₀ e hk _ (.lateGate (.couplingGate (cut.lane p) g))
    (.late (.couplingGate (cut.lane p) g))
    (fun f => by rw [FactoryFrontierClock.CouplingCut.branch, hg]; rfl) rfl ψ t

private theorem coupling_entry_support [Nonempty I] (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I) (hk : k < Fintype.card I)
    (cut : FactoryFrontierClock.HeldCut p (zeroLabelCode α h₀ k : Set W))
    (z : FactoryFrontierClock.DataPort) (i : I) (K : DitOp) (ψ : R → ℂ)
    (t : FactoryOutputRecord R I p) :
    SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup)
      (branchSlice p (corrected (k := k) p α h₀ (cut.branch p α ha h₀ e z i K)) ψ t) := by
  rw [funext (cut.branch_eq_entry (R := R) p α ha h₀ e z i K)]
  exact coupling_cut_support p α ha h₀ e hk (.entry i z) K ψ t

private theorem preliminary_allocation_wait_support [Nonempty I] (α : W)
    (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I) (hk : k < Fintype.card I)
    (z : FactoryPrivateBankClock.Wait p I ⊕ FactoryPrivateBankClock.HeldWait p I)
    (h : earlyLabel p (operation p (FactoryPrivateWireCoverage.occurrence p α ha h₀ e
      (z.elim (FactoryPrivateBankClock.Wait.tick p) (FactoryPrivateBankClock.HeldWait.tick p)))) =
      true) (K : DitOp) (ψ : R → ℂ) (t : FactoryOutputRecord R I p) :
    SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup)
      (branchSlice p (corrected (k := k) p α h₀
        ((FactoryWireCoverage.NativeWait.privateAllocation z :
          FactoryWireCoverage.NativeWait p α ha h₀ e).branch p K)) ψ t) := by
  rw [FactoryPrivateWireCoverage.operation_occurrence] at h
  rcases z with z | z
  · cases z with
    | preliminaryCopy s =>
      obtain ⟨g, hg⟩ := FactoryCopyAllocationClock.preliminaryBranch_resolve (R := R)
        p α ha h₀ e s K
      exact located_wait p α ha h₀ e hk _ (.preliminaryCopy g) (.preliminaryCopy g) hg rfl ψ t
    | preliminaryWorkspace s =>
      obtain ⟨g, hg⟩ := FactoryWorkspaceClock.preliminaryBranch_resolve (R := R)
        p α ha h₀ e s K
      exact located_wait p α ha h₀ e hk _ (.preliminaryPredicate s.site.1 g)
        (.preliminaryPredicate s.site.1 g) hg rfl ψ t
    | finalCopy s | finalWorkspace s =>
      simp [earlyLabel, phase, FactoryPrivateBankClock.Wait.tick,
        FactoryPrivateBankClock.initializer, Initializer.step] at h
  · cases z with
    | preData u z i => exact coupling_entry_support p α ha h₀ e hk (u.cut p) z i K ψ t
    | preOther u z i => exact long_held_wait p α ha h₀ e hk (.preliminary (u.cut p) z) i K ψ t
    | preFourth u i =>
      exact record_wait p α ha h₀ e hk _ ((FactoryInverseClock.RecordWire.fourth i).op (R := R) p K)
        (FactoryHeldRecordClock.preliminaryAllocationBranch_terminal (R := R) p α ha h₀ e u i K) ψ t
    | finalData u _ _ | finalRecord u _ =>
      cases u <;> simp [earlyLabel, phase, FactoryPrivateBankClock.HeldWait.tick,
        FactoryPrivateBankClock.initializer, Initializer.step] at h
    | finalProbe u i =>
      simp [earlyLabel, phase, FactoryPrivateBankClock.HeldWait.tick,
        FactoryPrivateBankClock.initializer, Initializer.step] at h

private theorem preliminary_program_wait_support [Nonempty I] (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I) (hk : k < Fintype.card I)
    (z : FactoryPrivateGateCoverage.Wait p (zeroLabelCode α h₀ k : Set W)
      (reedSolomon α (2 * k + 1) : Set W))
    (h : earlyLabel p (operation p (FactoryPrivateGateCoverage.occurrence p α ha h₀ e
      (z.tick p))) = true) (K : DitOp) (ψ : R → ℂ) (t : FactoryOutputRecord R I p) :
    SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup)
      (branchSlice p (corrected (k := k) p α h₀ (z.branch p α ha h₀ e K)) ψ t) := by
  rw [FactoryPrivateGateCoverage.operation_occurrence] at h
  cases z with
  | preCopy s => exact preliminary_wait_support p α ha h₀ e hk (.copy s) K ψ t
  | preCompiler s => exact preliminary_wait_support p α ha h₀ e hk (.compiler s) K ψ t
  | preData u z i => exact coupling_entry_support p α ha h₀ e hk (u.heldCut p) z i K ψ t
  | preOther u z i => exact long_held_wait p α ha h₀ e hk (.preliminary (u.heldCut p) z) i K ψ t
  | preFourth u i =>
    exact record_wait p α ha h₀ e hk _ ((FactoryInverseClock.RecordWire.fourth i).op (R := R) p K)
      (FactoryHeldRecordClock.preliminaryBranch_terminal (R := R) p α ha h₀ e u i K) ψ t
  | finalCopy s | finalCompiler s | finalProbe s _ =>
    simp [earlyLabel, phase, FactoryPrivateGateCoverage.Wait.tick,
      FactoryPrivateGateCoverage.Tick.label] at h
  | finalData u _ _ | finalRecord u _ =>
    cases u <;> simp [earlyLabel, phase, FactoryPrivateGateCoverage.Wait.tick,
      FactoryPrivateGateCoverage.Tick.label] at h

private theorem inverse_wait_support [Nonempty I] (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I) (hk : k < Fintype.card I)
    (z : FactoryInverseClock.Idle p I) (K : DitOp) (ψ : R → ℂ)
    (t : FactoryOutputRecord R I p) :
    SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup)
      (branchSlice p (corrected (k := k) p α h₀ (z.branch p α ha h₀ e K)) ψ t) := by
  cases z with
  | first s =>
    let g : LateGateFault I p := .inverseRotation s.coordinate
      (FactoryInverseClock.replacement p (polynomialFourierWeights p α ha h₀)
        s.cut s.coordinate K)
    exact located_wait p α ha h₀ e hk _ (.lateGate g) (.late g)
      (fun f => by
        change s.branch (R := R) p α ha h₀ e K f = (LocatedFault.lateGate g).branch p f
        rw [FactoryInverseClock.FirstSlot.branch, FactoryInverseClock.firstWait_eq]
        rfl) rfl ψ t
  | probe u q => exact inverseProbe_wait p α ha h₀ e hk u q K ψ t
  | spare u i => exact inverseSpare_wait p α ha h₀ e hk u i K ψ t
  | record u w =>
    exact record_wait p α ha h₀ e hk _ (w.op p K)
      (FactoryInverseClock.recordBranch_terminal (R := R) p α ha h₀ e u (w.op p K)) ψ t

/-- A fixed clock witness works for every Kraus label at this wait.
Selecting a new witness after seeing the local matrix is unnecessary. -/
theorem wait_witness_support [Nonempty I] (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I) (hpos : 1 ≤ k) (hk : k < Fintype.card I)
    (q : EarlyOccurrence p α ha h₀ e) (z : FactoryWireCoverage.NativeWait p α ha h₀ e)
    (hz : z.occurrence p = (originalSlice p α ha h₀ e).at p q) (K : DitOp)
    (ψ : R → ℂ) (t : FactoryOutputRecord R I p) :
    SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup)
      (branchSlice p (corrected (k := k) p α h₀ (z.branch p K)) ψ t) := by
  have h := early_operation_label p α ha h₀ e q
  rw [← hz] at h
  cases z with
  | resource s => exact resource_wait_support p α ha h₀ e hpos hk s K ψ t
  | forward s => exact forward_wait_support p α ha h₀ e hk s K ψ t
  | privateAllocation s => exact preliminary_allocation_wait_support p α ha h₀ e hk s h K ψ t
  | privateProgram s => exact preliminary_program_wait_support p α ha h₀ e hk s h K ψ t
  | coupling s =>
    cases s with
    | addressed u => exact coupling_cut_support p α ha h₀ e hk (.idle u) K ψ t
    | held u z i => exact long_held_wait p α ha h₀ e hk (.coupling u z) i K ψ t
    | record u z =>
      exact record_wait p α ha h₀ e hk _ ((z.record p).op p K)
        (FactoryCouplingRecordClock.branch_terminal (R := R) p α ha h₀ e u z K) ψ t
  | inverse _ s _ => exact inverse_wait_support p α ha h₀ e hk s K ψ t
  | scratch s =>
    rw [FactoryWireCoverage.NativeWait.occurrence, FactorySelectionCoverage.scratch_operation] at h
    simp [earlyLabel, phase] at h
  | selection s =>
    rw [FactoryWireCoverage.NativeWait.occurrence,
      FactorySelectionCoverage.selection_operation] at h
    simp [earlyLabel, phase] at h
  | terminal s =>
    change earlyLabel p (operation p
      (FactoryWireCoverage.terminalOccurrence p α ha h₀ e (s.tick p))) = true at h
    rw [FactoryWireCoverage.terminalOccurrence_operation] at h
    have hfalse (v : FactoryTerminalClock.Tick I) : earlyLabel p (v.step p) = false := by
      cases v <;> rfl
    rw [hfalse] at h
    contradiction

/-- Dispatch a live wait through the inverse stage, at its original
native occurrence and wire. The support theorem uses the same local
matrix on the specified fixed unnormalized branch. -/
theorem wait_dispatch [Nonempty I] (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I) (hpos : 1 ≤ k) (hk : k < Fintype.card I)
    (q : EarlyOccurrence p α ha h₀ e) (w : Wire p I)
    (hw : IsWait p ((recompiledSlice p α ha h₀ e).at p q) w) (K : DitOp) :
    ∃ z : FactoryWireCoverage.NativeWait p α ha h₀ e,
      z.occurrence p = (originalSlice p α ha h₀ e).at p q ∧ z.wire p = w ∧
        ∀ (ψ : R → ℂ) (t : FactoryOutputRecord R I p),
          SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup)
            (branchSlice p (corrected (k := k) p α h₀ (z.branch p K)) ψ t) := by
  obtain ⟨z, hz, hwire⟩ := wait_at p α ha h₀ e q w hw
  exact ⟨z, hz, hwire, wait_witness_support p α ha h₀ e hpos hk q z hz K⟩

/-- One early active fault followed by the ideal appended Fourier
supplies the dit-half target at the actual complementary parameters. -/
theorem dit_active_support [Nonempty I] {d : ℕ} (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin (2 * d) ↪ I) (hd : 1 ≤ d)
    (hm : Fintype.card I = 3 * d + 1) (q : EarlyOccurrence p α ha h₀ e)
    (x : ActiveLocation p α ha h₀ e) (hx : x.occurrence p = (originalSlice p α ha h₀ e).at p q)
    (K : ActiveReplacement p x) (ψ : R → ℂ) (t : FactoryOutputRecord R I p) :
    SelectedSupport p (syndromeTarget (reedSolomon α (d + 1)).toAddSubgroup)
      ((weightedFourierCircuit p (polynomialFourierWeights p α ha h₀)).op *ᵥ
        branchSlice p (corrected (k := 2 * d) p α h₀
          (Location.branch p (by omega) (.inl x) K)) ψ t) := by
  obtain ⟨g, he, hs⟩ := active_dispatch (R := R) p α ha h₀ e (by omega) (by omega) q x hx K
  unfold corrected
  rw [funext he]
  exact RecoveryComplementaryFactory.dit_rotate_support p hm α ha h₀ (hs ψ t)

/-- One early quantum wait followed by the ideal appended Fourier
supplies the dit-half target, preserving its original fault ID. -/
theorem dit_wait_support [Nonempty I] {d : ℕ} (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin (2 * d) ↪ I) (hd : 1 ≤ d)
    (hm : Fintype.card I = 3 * d + 1) (q : EarlyOccurrence p α ha h₀ e) (w : Wire p I)
    (hw : IsWait p ((recompiledSlice p α ha h₀ e).at p q) w) (K : DitOp) :
    ∃ z : FactoryWireCoverage.NativeWait p α ha h₀ e,
      z.occurrence p = (originalSlice p α ha h₀ e).at p q ∧ z.wire p = w ∧
      ∀ (ψ : R → ℂ) (t : FactoryOutputRecord R I p),
        SelectedSupport p (syndromeTarget (reedSolomon α (d + 1)).toAddSubgroup)
          ((weightedFourierCircuit p (polynomialFourierWeights p α ha h₀)).op *ᵥ
            branchSlice p (corrected (k := 2 * d) p α h₀ (z.branch p K)) ψ t) := by
  obtain ⟨z, hz, hwire, hs⟩ := wait_dispatch (R := R) p α ha h₀ e
    (by omega) (by omega) q w hw K
  exact ⟨z, hz, hwire, fun ψ t => RecoveryComplementaryFactory.dit_rotate_support p hm α ha h₀
    (hs ψ t)⟩

end FTQCLean.AharonovBenOr.RecoveryComplementaryClock
