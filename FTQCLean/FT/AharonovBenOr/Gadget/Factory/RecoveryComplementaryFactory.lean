/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.RecoveryVerifiedTarget

/-!
# Complementary-code factory preparation and terminal branches

At source degree `k` the addressed paired tail uses dimension `m - k`.
Resource fault proofs use the ideal verifier. With a clean head, the
final copy, predicate, selection and terminal stages have separate
single-location contracts for fixed unnormalized records.
-/

open Matrix ManyBody

namespace FTQCLean.AharonovBenOr.RecoveryComplementaryFactory

open PreparedFactory FactoryProbes FactoryOutputRecovery RecoveryFaultLocations
open RecoveryVerifiedTarget
open FactoryTerminalClock
open FinalFactoryFault (projectReport)

variable {I : Type} [Fintype I] [DecidableEq I]
variable (p : ℕ) [Fact p.Prime]

local notation "W" => I → ZMod p
local notation "DitOp" => Matrix (ZMod p) (ZMod p) ℂ

variable {R : Type} [Fintype R] [DecidableEq R]
variable {k : ℕ} {α : W} {ha : Function.Injective α} {h₀ : ∀ i, α i ≠ 0}
variable {e : Fin k ↪ I}


local notation "TRef" => TailReference R I p
local notation "Work" => TailOutput R I p

local instance : Fintype TRef := inferInstance
local instance : DecidableEq TRef := inferInstance
local instance : Fintype (PairedReplacement.Live TRef I p) := inferInstance
local instance : Fintype (PairedReplacement.Bank I p) := inferInstance
local instance : Fintype (PairedReplacement.Output TRef I p) := inferInstance
local instance : Fintype Work := inferInstance
local instance : DecidableEq Work := FinalFactoryFault.finalDecEqWork p
local instance : Fintype (PairedReplacement.Spectator TRef I p) := inferInstance

/-- Recompile the actual native schedule for the complementary
predicate. Only the final private arithmetic segment is replaced. -/
noncomputable def nativeSegments (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I) : Schedule.NativeSegments p I :=
  { Schedule.nativeSegments p α ha h₀ e with
    finalArithmetic := (ElementaryReplacement.coordinates I).flatMap
      (fun i => (PairedReplacement.laneSchedule p (zeroLabelCode α h₀ k)
        (reedSolomon α (Fintype.card I - k))).map (.finalPredicate i)) }

/-- The private arithmetic clock labels the recompiled physical gates. -/
theorem finalArithmetic_labels (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I) :
    (FactoryCompilerClock.schedule (I := I) p (zeroLabelCode α h₀ k)
      (reedSolomon α (Fintype.card I - k))).map
        (fun x => Schedule.Step.finalPredicate x.1 x.2) =
      (nativeSegments p α ha h₀ e).finalArithmetic :=
  FactoryCompilerClock.schedule_labels p _ _

/-- The corrected selection/readout segment retains its native suffix. -/
noncomputable def terminalPrefix (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I) :
    FactoryWireCoverage.TerminalPrefix p ((nativeSegments p α ha h₀ e).steps p) := by
  classical
  unfold nativeSegments Schedule.nativeSegments Schedule.NativeSegments.steps
  refine ⟨_, rfl, ?_⟩
  simp only [FactoryWireClock.retired, List.filterMap_append, List.filterMap_flatMap,
    List.filterMap_map, Function.comp_def, apply_ite]
  simp [FactoryWireClock.retirement]

/-- A resource cut has the same occurrence index and physical label
after recompiling the paired predicate. -/
theorem resource_clock (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I) (b : FactoryResourceCoverage.BlockTick)
    (t : FactoryResourceClock.Tick p e (FactoryResourceCoverage.Fill p α ha h₀ e)) :
    ∃ q : FactoryWireClock.Occurrence p ((nativeSegments p α ha h₀ e).steps p),
      q.val = (FactoryResourceCoverage.occurrence p α ha h₀ e b t).val ∧
        FactoryWireClock.operation p q = FactoryWireClock.operation p
          (FactoryResourceCoverage.occurrence p α ha h₀ e b t) :=
  by
    let s := nativeSegments p α ha h₀ e
    have hs : s.resources = (Schedule.nativeSegments p α ha h₀ e).resources := by
      simp only [s, nativeSegments]
    exact ⟨FactoryResourceCoverage.occurrenceWithin p α ha h₀ e s hs b t,
      FactoryResourceCoverage.occurrenceWithin_eq p α ha h₀ e s hs b t⟩

/-- The corrected compiler with its flag bank still live, immediately
after the elementary conditional swap. -/
noncomputable def cleanBeforeReadout (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I) : Matrix Work R ℂ :=
  ElementaryReplacement.prepareAndReplace p TRef (zeroLabelCode α h₀ k)
    (reedSolomon α (Fintype.card I - k)) *
      (nativeBeforeTail p R α ha h₀ e 0).submatrix (tailLayout p).symm id

/-- The clean branch keeps the physical report projection separate
from the selected word and the original bank. -/
noncomputable def cleanBranch (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I) (f : W) : Matrix Work R ℂ :=
  projectReport (R := TRef) p f * cleanBeforeReadout (R := R) p α ha h₀ e

theorem cleanBranch_eq (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I) (f : W) :
    cleanBranch (R := R) p α ha h₀ e f =
      elementaryTail p (zeroLabelCode α h₀ k) (reedSolomon α (Fintype.card I - k)) f
        (nativeBeforeTail p R α ha h₀ e 0) := by
  simp only [cleanBranch, cleanBeforeReadout, elementaryTail, projectReport,
    ElementaryReplacement.replacementBranch, Matrix.mul_assoc]

private noncomputable def cleanPayload (α : W) (h₀ : ∀ i, α i ≠ 0) (k : ℕ)
    (ψ : R → ℂ) (r : TRef) (raw : PairedReplacement.Probe I p) (v : W) : ℂ :=
  let C := (zeroLabelCode α h₀ k).toAddSubgroup
  let D := (reedSolomon α (Fintype.card I - k)).toAddSubgroup
  ψ r.1.1 * syndromeTarget C (fun i => raw (false, i)) *
    syndromeTarget D (fun i => raw (true, i)) * probeProfile p C 0 r.1.2 r.2 *
    syndromeTarget C v

omit [Fintype R] [DecidableEq R] in
private theorem cleanPayload_pair (α : W) (h₀ : ∀ i, α i ≠ 0) (k : ℕ)
    (ψ : R → ℂ) (r : TRef)
    (raw : PairedReplacement.Probe I p) (v : W)
    (h : cleanPayload p α h₀ k ψ r raw v ≠ 0) :
    FinalFactoryFault.validPair p (zeroLabelCode α h₀ k) (reedSolomon α (Fintype.card I - k))
      raw := by
  let q : W := fun i => raw (false, i)
  let y : W := fun i => raw (true, i)
  let C := (zeroLabelCode α h₀ k).toAddSubgroup
  let D := (reedSolomon α (Fintype.card I - k)).toAddSubgroup
  change ψ r.1.1 * syndromeTarget C q * syndromeTarget D y * probeProfile p C 0 r.1.2 r.2 *
    syndromeTarget C v ≠ 0 at h
  constructor
  · by_contra hn
    exact h (by rw [show syndromeTarget C q = 0 from ite_eq_right hn, mul_zero, zero_mul,
      zero_mul, zero_mul])
  · by_contra hn
    exact h (by rw [show syndromeTarget D y = 0 from ite_eq_right hn, mul_zero, zero_mul,
      zero_mul])

omit [Fintype R] [DecidableEq R] in
private theorem cleanPayload_valid (α : W) (h₀ : ∀ i, α i ≠ 0) (k : ℕ)
    (ψ : R → ℂ) (r : TRef)
    (raw : PairedReplacement.Probe I p) (v : W)
    (h : cleanPayload p α h₀ k ψ r raw v ≠ 0) :
    PairedReplacement.reject p (zeroLabelCode α h₀ k)
      (reedSolomon α (Fintype.card I - k)) raw = 0 := by
  let q : W := fun i => raw (false, i)
  let y : W := fun i => raw (true, i)
  obtain ⟨hq, hy⟩ := cleanPayload_pair p α h₀ k ψ r raw v h
  have he : PairedReplacement.packProbe p q y = raw := by
    funext ⟨b, i⟩
    cases b <;> rfl
  rw [← he, PairedReplacement.reject_pack]
  exact ⟨PairedProbe.zip q y, ⟨hq, hy⟩, by simp⟩

/-- Before final copying, a clean head separates the selected word
and produces a payload supported on admissible probe pairs. -/
theorem clean_tailInput (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin k ↪ I) (hk : k < Fintype.card I) (ψ : R → ℂ) :
    (nativeBeforeTail p R α ha h₀ e 0).submatrix (tailLayout p).symm id *ᵥ ψ =
      FinalFactoryFault.inputKet p (syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup)
        (cleanPayload p α h₀ k ψ) := by
  rw [nativeTailInput_mulVec_of_lt p α ha h₀ e hk]
  funext x
  let C := (zeroLabelCode α h₀ k).toAddSubgroup
  let D := (reedSolomon α (Fintype.card I - k)).toAddSubgroup
  change ψ x.1.1.1.1.1 * syndromeTarget C x.1.1.2 *
    syndromeTarget C (fun i => x.2 (false, i)) * syndromeTarget D (fun i => x.2 (true, i)) *
    probeProfile p C 0 x.1.1.1.1.2 x.1.1.1.2 * syndromeTarget C x.1.2 = _
  simp only [FinalFactoryFault.inputKet, cleanPayload]
  ring

/-- A local replacement in the corrected final paired predicate or
in an elementary swap gate. Includes dirty records and scratch. -/
theorem finalTail_support (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin k ↪ I) (hk : k < Fintype.card I)
    (fault : FinalFactoryFault.Fault (I := I) p (zeroLabelCode α h₀ k)
      (reedSolomon α (Fintype.card I - k)))
    (ψ : R → ℂ) (t : FactoryOutputRecord R I p) :
    SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup)
      (branchSlice (I := I) (R := R) p (fun f =>
        FinalFactoryFault.branch p (zeroLabelCode α h₀ k)
          (reedSolomon α (Fintype.card I - k)) fault f *
        (nativeBeforeTail p R α ha h₀ e 0).submatrix (tailLayout p).symm id) ψ t) := by
  obtain ⟨j, _, h⟩ := FinalFactoryFault.branch_outputSlice p (zeroLabelCode α h₀ k)
    (reedSolomon α (Fintype.card I - k)) fault
    (syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup)
    (cleanPayload p α h₀ k ψ) (cleanPayload_valid p α h₀ k ψ)
  obtain ⟨E, hE, he, _⟩ := h t.report ((PairedReplacement.flags p t.bank, t.other), t.scratch)
    ((t.reference, t.probes), (PairedReplacement.splitFlags p t.bank).1)
  rw [outputSlice_eq] at he
  unfold branchSlice
  rw [← Matrix.mulVec_mulVec, clean_tailInput p α ha h₀ e hk ψ]
  exact SelectedSupport.of_site p hE he

/-- An idle on an allocated wire of a final arithmetic lane resolves
within that same lane of the complementary compiler. The dirty bank
is propagated through the actual swap and report projection. -/
theorem finalCompiler_wait_support (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin k ↪ I) (hk : k < Fintype.card I)
    (q : FactoryCompilerClock.Slot (I := I) p (zeroLabelCode α h₀ k)
      (reedSolomon α (Fintype.card I - k))) (K : DitOp)
    (ψ : R → ℂ) (t : FactoryOutputRecord R I p) :
    SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup)
      (branchSlice (I := I) (R := R) p (fun f =>
        FinalFactoryFault.predicateBranchWithProgram p
          (q.run p (zeroLabelCode α h₀ k) (reedSolomon α (Fintype.card I - k)) K) f *
        (nativeBeforeTail p R α ha h₀ e 0).submatrix (tailLayout p).symm id) ψ t) := by
  obtain ⟨cut, h⟩ := FactoryCompilerClock.Slot.resolve (I := I) p (zeroLabelCode α h₀ k)
    (reedSolomon α (Fintype.card I - k)) q K
  simp only [h, ← FinalFactoryFault.branch_predicate_eq_program p (zeroLabelCode α h₀ k)
    (reedSolomon α (Fintype.card I - k)) q.lane cut]
  exact finalTail_support p α ha h₀ e hk (.predicate q.lane cut) ψ t

/-- A replacement in the complementary tail's copy network keeps
a clean selected word. The actual paired workspace remains live. -/
theorem finalCopy_support (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin k ↪ I) (hk : k < Fintype.card I) (fault : FinalFactoryFault.CopyCut (I := I) p)
    (ψ : R → ℂ) (t : FactoryOutputRecord R I p) :
    SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup)
      (branchSlice p (fun f =>
        FinalFactoryFault.copyBranch p (zeroLabelCode α h₀ k)
          (reedSolomon α (Fintype.card I - k)) fault f *
        (nativeBeforeTail p R α ha h₀ e 0).submatrix (tailLayout p).symm id) ψ t) := by
  let SrcCode := zeroLabelCode α h₀ k
  let DualCode := reedSolomon α (Fintype.card I - k)
  let S := syndromeTarget SrcCode.toAddSubgroup
  let u : PairedReplacement.Probe I p → ℂ := fun raw =>
    S (fun i => raw (false, i)) * syndromeTarget (DualCode).toAddSubgroup (fun i => raw (true, i))
  let v : PairedReplacement.Live TRef I p → ℂ := fun x =>
    let r := x.1.1
    ψ r.1.1 * S x.1.2 * probeProfile p (SrcCode).toAddSubgroup 0 r.1.2 r.2 * S x.2
  have hu (raw : PairedReplacement.Probe I p) (h : u raw ≠ 0) :
      FinalFactoryFault.validPair p SrcCode DualCode raw := by
    constructor
    · by_contra hn
      exact h (show u raw = 0 from by
        dsimp only [u]
        rw [show S (fun i => raw (false, i)) = 0 from ite_eq_right hn, zero_mul])
    · by_contra hn
      exact h (show u raw = 0 from by
        dsimp only [u]
        rw [show syndromeTarget (DualCode).toAddSubgroup (fun i => raw (true, i)) = 0
          from ite_eq_right hn, mul_zero])
  have hi : FinalFactoryFault.inputKet p S (cleanPayload p α h₀ k ψ) =
      fun x => u x.2 * v x.1 := by
    funext x
    simp only [FinalFactoryFault.inputKet, cleanPayload, u, v]
    ring
  unfold branchSlice
  rw [← Matrix.mulVec_mulVec, clean_tailInput p α ha h₀ e hk ψ, hi]
  let a := if t.report = 0 ∧ t.scratch = 0 then
    (FinalFactoryFault.copyProbeOp p SrcCode DualCode fault *ᵥ u) (t.probes, t.bank) *
      (ψ t.reference.1.1 * probeProfile p (SrcCode).toAddSubgroup 0 t.reference.1.2 t.reference.2 *
        S t.other) else 0
  have he : (fun x => (FinalFactoryFault.copyBranch p SrcCode DualCode fault t.report *ᵥ
      fun x => u x.2 * v x.1)
      (selectedOutputRow p t.reference t.other t.probes t.bank t.scratch x)) = a • S := by
    funext x
    rw [selectedOutputRow, FinalFactoryFault.copyBranch_separated p SrcCode DualCode fault u v hu]
    unfold a
    split_ifs <;> simp [v]
    ring
  rw [he]
  exact SelectedSupport.clean p _ a

/-- An ideal corrected branch factors the clean selected word for
every fixed report and retained record. -/
theorem clean_selectedScalar (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I) (hk : k < Fintype.card I)
    (ψ : R → ℂ) (t : FactoryOutputRecord R I p) :
    ∃ c : ℂ, branchSlice p (cleanBranch (R := R) p α ha h₀ e) ψ t =
      c • syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup := by
  unfold branchSlice
  rw [cleanBranch_eq]
  exact PreparedFactory.ideal_complement_selectedScalar p α ha h₀ e hk ψ t

private theorem beforeReadout_scalar (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I) (hk : k < Fintype.card I) (ψ : R → ℂ)
    (t : FactoryOutputRecord R I p) :
    ∃ a : ℂ, branchSlice p (fun _ => cleanBeforeReadout (R := R) p α ha h₀ e) ψ t =
      a • syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup := by
  obtain ⟨a, h⟩ := clean_selectedScalar p α ha h₀ e hk ψ
    { t with report := PairedReplacement.flags p t.bank }
  refine ⟨a, ?_⟩
  funext x
  have h' := congrFun h x
  simpa only [branchSlice, cleanBranch, ← Matrix.mulVec_mulVec, projectReport,
    Matrix.mulVec_diagonal, selectedOutputRow, ite_true, one_mul] using h'

/-- The actual terminal tick inserts its local matrix before the
corresponding report check, with the swap already performed. -/
noncomputable def terminalBranch (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I) (q : Tick I) (K : DitOp) (f : W) :
    Matrix Work R ℂ :=
  FactoryNativeRecovery.terminalColumns (R := R) p q K f *
    cleanBeforeReadout (R := R) p α ha h₀ e

/-- The selected data idle and a fault immediately before a flag's
own readout use their physical operators on the corrected factory. -/
theorem terminal_support (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I) (hk : k < Fintype.card I) (q : Tick I) (K : DitOp)
    (ψ : R → ℂ) (t : FactoryOutputRecord R I p) :
    SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup)
      (branchSlice (I := I) (R := R) p (terminalBranch (R := R) p α ha h₀ e q K) ψ t) := by
  cases q with
  | selectedIdle j =>
    have h (f : W) : terminalBranch (R := R) p α ha h₀ e (.selectedIdle j) K f =
        projectReport (R := TRef) p f *
          (portOp p ((ElementaryReplacement.coordinates I)[j.val], some .data) K *
            cleanBeforeReadout (R := R) p α ha h₀ e) := by
      rw [terminalBranch]
      simp only [FactoryNativeRecovery.terminalColumns, readPart_complete, Matrix.mul_assoc]
    rw [funext h]
    exact projectedGrid_support p (syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup)
      _ ψ (beforeReadout_scalar p α ha h₀ e hk ψ)
      ((ElementaryReplacement.coordinates I)[j.val], some .data) K t
  | flagReadout j =>
    have h (f : W) : terminalBranch (R := R) p α ha h₀ e (.flagReadout j) K f =
        projectReport (R := TRef) p f *
          (portOp p ((ElementaryReplacement.coordinates I)[j.val], some .reject) K *
            cleanBeforeReadout (R := R) p α ha h₀ e) := by
      rw [terminalBranch, FactoryNativeRecovery.readout_columns, Matrix.mul_assoc]
    rw [funext h]
    exact projectedGrid_support p (syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup)
      _ ψ (beforeReadout_scalar p α ha h₀ e hk ψ)
      ((ElementaryReplacement.coordinates I)[j.val], some .reject) K t

/-- A wait on an unread flag uses the projection at its own future
readout. The report can change without rerunning selection. -/
theorem unreadFlag_wait_support (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I) (hk : k < Fintype.card I)
    (q : UnreadFlagSlot I) (K : DitOp) (ψ : R → ℂ) (t : FactoryOutputRecord R I p) :
    SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup)
      (branchSlice (I := I) (R := R) p (fun f =>
      q.columns p K f * cleanBeforeReadout (R := R) p α ha h₀ e) ψ t) := by
  simp only [UnreadFlagSlot.columns_terminal, Matrix.mul_assoc, portOp]
  exact projectedGrid_support p (syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup) _ ψ
    (beforeReadout_scalar p α ha h₀ e hk ψ) _ K t

/-- An operation on the complete unmeasured spectator factor changes
only the scalar of the selected word in every fixed raw record. This
also applies to a wait transported from before conditional selection. -/
theorem heldOutput_support (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I) (hk : k < Fintype.card I)
    (E : Matrix (PairedReplacement.Spectator TRef I p)
      (PairedReplacement.Spectator TRef I p) ℂ)
    (ψ : R → ℂ) (t : FactoryOutputRecord R I p) :
    SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup)
      (branchSlice p (fun f => FactoryClockedIdle.heldOutputOp p E *
        cleanBranch (R := R) p α ha h₀ e f) ψ t) := by
  let S := syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup
  let M := cleanBranch (R := R) p α ha h₀ e t.report *ᵥ ψ
  let v := ((PairedReplacement.flags p t.bank, t.other), t.scratch)
  let s := ((t.reference, t.probes), (PairedReplacement.splitFlags p t.bank).1)
  have h := FactoryClockedIdle.heldOutput_factor p S M E v s (fun u => by
    exact clean_selectedScalar p α ha h₀ e hk ψ ⟨t.report, u.1.1, t.other, u.1.2,
      (PairedReplacement.splitFlags p).symm (u.2, v.1.1), t.scratch⟩)
  obtain ⟨a, ha'⟩ := h
  have he (x : W) : (FinalFactoryFault.registers p).symm ((x, v), s) =
      selectedOutputRow p t.reference t.other t.probes t.bank t.scratch x := by
    change selectedOutputRow p t.reference t.other t.probes
      ((PairedReplacement.splitFlags p).symm (PairedReplacement.splitFlags p t.bank))
      t.scratch x = _
    rw [Equiv.symm_apply_apply]
  unfold branchSlice
  rw [← Matrix.mulVec_mulVec]
  simp only [he] at ha'
  change SelectedSupport p S (fun x =>
    (FactoryClockedIdle.heldOutputOp p E *ᵥ M)
      (selectedOutputRow p t.reference t.other t.probes t.bank t.scratch x))
  rw [ha']
  exact SelectedSupport.clean p S a

/-- A wait on a retained site during the terminal segment. The
chronological slot fixes which flag projections precede the wait. -/
theorem retained_wait_support (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I) (hk : k < Fintype.card I)
    (q : Slot p I) (K : DitOp)
    (ψ : R → ℂ) (t : FactoryOutputRecord R I p) :
    SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup)
      (branchSlice (I := I) (R := R) p (fun f =>
        q.columns p K f * cleanBeforeReadout (R := R) p α ha h₀ e) ψ t) := by
  let S := syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup
  have hterminal (f : W) : q.columns (R := R) p K f * cleanBeforeReadout (R := R) p α ha h₀ e =
      q.wire.op (R := R) p K * cleanBranch (R := R) p α ha h₀ e f := by
    rw [Slot.columns_terminal, Matrix.mul_assoc, cleanBranch]
  rw [funext hterminal]
  have hgrid (w : Wire p I) (z : ElementarySwap.Site I)
      (hz : w.op (R := R) p K = portOp p z K) :
      SelectedSupport p S
        (branchSlice p (fun f => w.op p K * cleanBranch (R := R) p α ha h₀ e f) ψ t) := by
    have h (f : W) : w.op (R := R) p K * cleanBranch (R := R) p α ha h₀ e f =
        projectReport (R := TRef) p f *
          (portOp (R := R) p z K * cleanBeforeReadout (R := R) p α ha h₀ e) := by
      have hc := Wire.commutes_readPart (R := R) p w K (ElementaryReplacement.coordinates I) f
      rw [readPart_complete] at hc
      rw [cleanBranch, ← Matrix.mul_assoc, ← hc.eq, Matrix.mul_assoc, hz]
    rw [funext h]
    exact projectedGrid_support p S _ ψ (beforeReadout_scalar p α ha h₀ e hk ψ) z K t
  cases q.wire with
  | selected i => exact hgrid (.selected i) (i, some .data) rfl
  | spare i => exact hgrid (.spare i) (i, some .target) rfl
  | scratch i => exact hgrid (.scratch i) (i, none) rfl
  | record w =>
    exact heldOutput_support p α ha h₀ e hk (w.op p K) ψ t

/-- The fixed-record operator for a genuinely live terminal wait. -/
noncomputable def terminalWaitBranch (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I)
    (s : FactoryWireCoverage.TerminalWait p I) (K : DitOp) (f : W) : Matrix Work R ℂ :=
  (match s with
   | .spectator q => q.columns (R := R) p K f
   | .unreadFlag q => q.columns (R := R) p K f) * cleanBeforeReadout (R := R) p α ha h₀ e

/-- Every quantum wait in the post-selection segment has an exact
descriptor in the corrected schedule and satisfies the bound for its
actual fixed-record branch. -/
theorem terminal_wait_complete (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I) (hk : k < Fintype.card I)
    (j : FactoryWireClock.Occurrence p ((nativeSegments p α ha h₀ e).steps p))
    (w : FactoryWireClock.Wire p I) (hj : (terminalPrefix p α ha h₀ e).prior.length ≤ j.val)
    (hw : FactoryWireClock.IsWait p j w) (K : DitOp) (ψ : R → ℂ)
    (r : FactoryOutputRecord R I p) :
    ∃ s : FactoryWireCoverage.TerminalWait p I,
      (terminalPrefix p α ha h₀ e).at p (s.tick p) = j ∧
      s.wire p = w ∧ SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup)
        (branchSlice (R := R) p (terminalWaitBranch (R := R) p α ha h₀ e s K) ψ r) := by
  obtain ⟨s, hs, hwire⟩ := (terminalPrefix p α ha h₀ e).wait_complete p j w hj hw
  refine ⟨s, hs, hwire, ?_⟩
  cases s with
  | spectator q => exact retained_wait_support p α ha h₀ e hk q K ψ r
  | unreadFlag q => exact unreadFlag_wait_support p α ha h₀ e hk q K ψ r

/-- Any of the selected-word contracts above survives the ideal
onsite rotation at the dit-half parameters. -/
theorem dit_rotate_support {d : ℕ} (hm : Fintype.card I = 3 * d + 1)
    (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) {s : W → ℂ}
    (h : SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ (2 * d)).toAddSubgroup) s) :
    SelectedSupport p (syndromeTarget (reedSolomon α (d + 1)).toAddSubgroup)
      ((weightedFourierCircuit p (polynomialFourierWeights p α ha h₀)).op *ᵥ s) := by
  have hout := rotate_support p .forward (polynomialFourierWeights p α ha h₀) h
  rwa [fourierLayer_forward, ← labelZero_eq,
    polynomialFourier_zeroLabel_twiceDegree_eq_target α ha h₀ hm] at hout

/-- One fault in the appended rotation is a different budget from one
fault in the factory followed by ideal rotation. -/
theorem dit_rotation_fault_support {d : ℕ} (hm : Fintype.card I = 3 * d + 1)
    {α : W} {ha : Function.Injective α} {h₀ : ∀ i, α i ≠ 0} {e : Fin (2 * d) ↪ I}
    (i : I) (K : DitOp) (ψ : R → ℂ) (t : FactoryOutputRecord R I p) :
    SelectedSupport p (syndromeTarget (reedSolomon α (d + 1)).toAddSubgroup)
      (fourierReplacement .forward (polynomialFourierWeights p α ha h₀) i K *ᵥ
        branchSlice (I := I) (R := R) p (cleanBranch (R := R) p α ha h₀ e) ψ t) := by
  obtain ⟨a, hc⟩ := clean_selectedScalar p α ha h₀ e (by omega) ψ t
  refine faulty_rotation_of_clean p _ i K a ?_
  rw [hc, Matrix.mulVec_smul, ← labelZero_eq,
    polynomialFourier_zeroLabel_twiceDegree_eq_target α ha h₀ hm]

end FTQCLean.AharonovBenOr.RecoveryComplementaryFactory
