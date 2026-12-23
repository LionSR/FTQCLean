/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.SelectionCoverage
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.RecoveryComplementaryFactory

/-!
# Physical waits during scratch initialization and conditional selection

The complementary predicate changes the length of the arithmetic segment,
but it neither introduces nor retires any register. Compare the two clocks by
the local position in the unchanged suffix and by the actual live inventory.
Transport the local operator in the fixed-report quantum circuit, not in a
channel that has discarded the report or the fallback.
-/

open Matrix

namespace FTQCLean.AharonovBenOr.RecoveryComplementarySelectionWait

open PreparedFactory FactoryProbes FactoryOutputRecovery RecoveryFaultLocations
open FactoryWireClock
open FactorySelectionCoverage (ScratchTick SelectionTick SelectionWait scratchSlice selectionSlice)
open FactoryPrivateWireCoverage (ProgramStage)
open RecoveryComplementaryFactory (nativeSegments cleanBranch finalTail_support heldOutput_support)

variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
variable (p : ℕ) [Fact p.Prime] {k : ℕ}

local notation "W" => I → ZMod p
local notation "DitOp" => Matrix (ZMod p) (ZMod p) ℂ
local notation "Ref" => TailReference R I p
local notation "Out" => TailOutput R I p
local notation "Step" => Schedule.Step I p

local instance : DecidableEq Ref := inferInstance
local instance : Fintype Ref := inferInstance
local instance : Fintype Out := inferInstance
local instance : DecidableEq Out := FinalFactoryFault.finalDecEqWork p

/-- Two prefixes with the same allocation and retirement inventories
give the same waits through any common suffix, even at birth ticks. -/
private theorem wait_at_same_body {a b body : List Step}
    (sa : Slice p a body) (sb : Slice p b body) (j : Occurrence p body)
    (hbirth : allocated p sa.prior = allocated p sb.prior)
    (hret : retired p sa.prior = retired p sb.prior) (w : Wire p I) :
    IsWait p (sa.at p j) w ↔ IsWait p (sb.at p j) w := by
  simp only [IsWait, Slice.through_at, Slice.operation_at, live, allocated_append,
    retired_append, hbirth, hret]

private theorem quiet_predicate_inventory
    (ls : List (I × FeedbackGate (PairedReplacement.LaneSite I p) p)) :
    let gs := ls.map (fun x => Schedule.Step.finalPredicate (p := p) x.1 x.2)
    allocated p gs = ∅ ∧ retired p gs = ∅ := by
  simp [allocated, retired, List.filterMap_map, Function.comp_def, birth, retirement]

private theorem scratch_prior_inventory (s : Schedule.NativeSegments p I) (gs : List Step)
    (ha : allocated p gs = allocated p s.finalArithmetic)
    (hr : retired p gs = retired p s.finalArithmetic) :
    allocated p (scratchSlice p { s with finalArithmetic := gs }).prior =
      allocated p (scratchSlice p s).prior ∧
    retired p (scratchSlice p { s with finalArithmetic := gs }).prior =
      retired p (scratchSlice p s).prior := by
  simp only [scratchSlice, ProgramStage.slice, allocated_append, retired_append, ha, hr, and_self]

private theorem selection_prior_inventory (s : Schedule.NativeSegments p I) (gs : List Step)
    (ha : allocated p gs = allocated p s.finalArithmetic)
    (hr : retired p gs = retired p s.finalArithmetic) :
    allocated p (selectionSlice p { s with finalArithmetic := gs }).prior =
      allocated p (selectionSlice p s).prior ∧
    retired p (selectionSlice p { s with finalArithmetic := gs }).prior =
      retired p (selectionSlice p s).prior := by
  obtain ⟨hb, ht⟩ := scratch_prior_inventory p s gs ha hr
  simp only [selectionSlice, allocated_append, retired_append, hb, ht, and_self]

private theorem predicate_inventory (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I) :
    allocated p (nativeSegments p α ha h₀ e).finalArithmetic =
      allocated p (Schedule.nativeSegments p α ha h₀ e).finalArithmetic ∧
    retired p (nativeSegments p α ha h₀ e).finalArithmetic =
      retired p (Schedule.nativeSegments p α ha h₀ e).finalArithmetic := by
  rw [← RecoveryComplementaryFactory.finalArithmetic_labels p α ha h₀ e]
  have h := quiet_predicate_inventory p
    (FactoryCompilerClock.schedule (I := I) p (zeroLabelCode α h₀ k)
      (reedSolomon α (Fintype.card I - k)))
  have h' := quiet_predicate_inventory p
    (FactoryCompilerClock.schedule (I := I) p (zeroLabelCode α h₀ k)
      (reedSolomon α (2 * k + 1)))
  rw [FactoryCompilerClock.schedule_labels] at h'
  exact ⟨h.1.trans h'.1.symm, h.2.trans h'.2.symm⟩

private def newScratch (s : Schedule.NativeSegments p I) (gs : List Step) :
    Slice p (({ s with finalArithmetic := gs }).steps p) s.scratch :=
  scratchSlice p { s with finalArithmetic := gs }

private def newSelection (s : Schedule.NativeSegments p I) (gs : List Step) :
    Slice p (({ s with finalArithmetic := gs }).steps p) s.swap :=
  selectionSlice p { s with finalArithmetic := gs }

private theorem scratch_wait_recompile (s : Schedule.NativeSegments p I) (gs : List Step)
    (hb : allocated p gs = allocated p s.finalArithmetic)
    (hr : retired p gs = retired p s.finalArithmetic)
    (j : Occurrence p s.scratch) (w : Wire p I) :
    IsWait p ((newScratch p s gs).at p j) w ↔ IsWait p ((scratchSlice p s).at p j) w :=
  wait_at_same_body p _ _ j (scratch_prior_inventory p s gs hb hr).1
    (scratch_prior_inventory p s gs hb hr).2 w

private theorem selection_wait_recompile (s : Schedule.NativeSegments p I) (gs : List Step)
    (hb : allocated p gs = allocated p s.finalArithmetic)
    (hr : retired p gs = retired p s.finalArithmetic)
    (j : Occurrence p s.swap) (w : Wire p I) :
    IsWait p ((newSelection p s gs).at p j) w ↔ IsWait p ((selectionSlice p s).at p j) w :=
  wait_at_same_body p _ _ j (selection_prior_inventory p s gs hb hr).1
    (selection_prior_inventory p s gs hb hr).2 w

/-- Use local gate indices as the common clock for the two suffixes. -/
inductive Tick (I : Type) [Fintype I] [DecidableEq I] where
  | scratch (j : ScratchTick I)
  | selection (j : SelectionTick (I := I) p)

noncomputable def occurrence (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin k ↪ I) (j : Tick p I) : Occurrence p ((nativeSegments p α ha h₀ e).steps p) :=
  let s := Schedule.nativeSegments p α ha h₀ e
  let gs := (nativeSegments p α ha h₀ e).finalArithmetic
  match j with
  | .scratch t => (newScratch p s gs).at p ⟨t.val, by
      simpa only [s, Schedule.nativeSegments, List.length_map] using t.isLt⟩
  | .selection t => (newSelection p s gs).at p ⟨t.val, by
      simpa only [s, Schedule.nativeSegments, List.length_map] using t.isLt⟩

noncomputable def oldOccurrence (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin k ↪ I) (j : Tick p I) : Occurrence p (Schedule.nativeSchedule p α ha h₀ e) :=
  match j with
  | .scratch t => FactorySelectionCoverage.scratchOccurrence p α ha h₀ e t
  | .selection t => FactorySelectionCoverage.selectionOccurrence p α ha h₀ e t

/-- Operation identity is by index within a common segment, not by
matching possibly repeated gate labels. -/
theorem operation_occurrence (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin k ↪ I) (j : Tick p I) :
    operation p (occurrence p α ha h₀ e j) = operation p (oldOccurrence p α ha h₀ e j) := by
  let s := Schedule.nativeSegments p α ha h₀ e
  let gs := (nativeSegments p α ha h₀ e).finalArithmetic
  cases j with
  | scratch t =>
    let j : Occurrence p s.scratch := ⟨t.val, by
      simpa only [s, Schedule.nativeSegments, List.length_map] using t.isLt⟩
    exact (Slice.operation_at p (newScratch p s gs) j).trans
      (Slice.operation_at p (scratchSlice p s) j).symm
  | selection t =>
    let j : Occurrence p s.swap := ⟨t.val, by
      simpa only [s, Schedule.nativeSegments, List.length_map] using t.isLt⟩
    exact (Slice.operation_at p (newSelection p s gs) j).trans
      (Slice.operation_at p (selectionSlice p s) j).symm

theorem wait_iff (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin k ↪ I) (j : Tick p I) (w : Wire p I) :
    IsWait p (occurrence p α ha h₀ e j) w ↔ IsWait p (oldOccurrence p α ha h₀ e j) w := by
  obtain ⟨hb, hr⟩ := predicate_inventory p α ha h₀ e
  let s := Schedule.nativeSegments p α ha h₀ e
  let gs := (nativeSegments p α ha h₀ e).finalArithmetic
  cases j with
  | scratch t => exact scratch_wait_recompile p s gs hb hr ⟨t.val, by
      simpa only [s, Schedule.nativeSegments, List.length_map] using t.isLt⟩ w
  | selection t => exact selection_wait_recompile p s gs hb hr ⟨t.val, by
      simpa only [s, Schedule.nativeSegments, List.length_map] using t.isLt⟩ w

/-- A window in the recompiled native master list. -/
def IsWindow (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I)
    (t : Occurrence p ((nativeSegments p α ha h₀ e).steps p)) : Prop :=
  let c := nativeSegments p α ha h₀ e
  (scratchSlice p c).Contains p t ∨ (selectionSlice p c).Contains p t

theorem occurrence_exists (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin k ↪ I) (t : Occurrence p ((nativeSegments p α ha h₀ e).steps p))
    (ht : IsWindow p α ha h₀ e t) : ∃ j, occurrence p α ha h₀ e j = t := by
  rcases ht with h | h
  · obtain ⟨j, rfl⟩ := Slice.at_exists p _ t h
    exact ⟨.scratch ⟨j.val, by
      simpa only [nativeSegments, Schedule.nativeSegments, List.length_map] using j.isLt⟩, rfl⟩
  · obtain ⟨j, rfl⟩ := Slice.at_exists p _ t h
    exact ⟨.selection ⟨j.val, by
      simpa only [nativeSegments, Schedule.nativeSegments, List.length_map] using j.isLt⟩, rfl⟩

private theorem contains_at {xs body : List Step} (s : Slice p xs body)
    (j : Occurrence p body) : s.Contains p (s.at p j) := by
  have hj := j.isLt
  change s.prior.length ≤ s.prior.length + j.val ∧
    s.prior.length + j.val < s.prior.length + body.length
  omega

/-- Keep the physical idle descriptor, not just the later gate to which
the operator can be moved. -/
abbrev Wait := FactoryScratchClock.Wait p I ⊕ SelectionWait p I

def Wait.tick (q : Wait (I := I) p) : Tick p I :=
  match q with
  | .inl s => .scratch (FactorySelectionCoverage.scratchTick p s)
  | .inr s => .selection (s.tick p)

def Wait.wire (q : Wait (I := I) p) : Wire p I :=
  match q with
  | .inl s => FactorySelectionCoverage.scratchWire p s
  | .inr s => s.wire p

theorem wait_at_occurrence (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin k ↪ I) (t : Occurrence p ((nativeSegments p α ha h₀ e).steps p))
    (ht : IsWindow p α ha h₀ e t) (w : Wire p I) (hw : IsWait p t w) :
    ∃ q : Wait (I := I) p, occurrence p α ha h₀ e (q.tick p) = t ∧ q.wire p = w := by
  obtain ⟨j, rfl⟩ := occurrence_exists p α ha h₀ e t ht
  have hw' := (wait_iff p α ha h₀ e j w).mp hw
  cases j with
  | scratch j =>
    have h : FactorySelectionCoverage.IsScratch p α ha h₀ e
        (FactorySelectionCoverage.scratchOccurrence p α ha h₀ e j) := by
      exact contains_at p _ _
    obtain ⟨q, hq, he⟩ := FactorySelectionCoverage.scratch_wait p α ha h₀ e _ w h hw'
    have hj : FactorySelectionCoverage.scratchTick p q = j :=
      Fin.ext (by
        have hval := congrArg Fin.val hq
        change (scratchSlice p (Schedule.nativeSegments p α ha h₀ e)).prior.length +
          (FactorySelectionCoverage.scratchTick p q).val =
          (scratchSlice p (Schedule.nativeSegments p α ha h₀ e)).prior.length + j.val at hval
        omega)
    exact ⟨.inl q, by simp only [Wait.tick, hj], he⟩
  | selection j =>
    have h : FactorySelectionCoverage.IsSelection p α ha h₀ e
        (FactorySelectionCoverage.selectionOccurrence p α ha h₀ e j) := by
      exact contains_at p _ _
    obtain ⟨q, hq, he⟩ := FactorySelectionCoverage.selection_wait p α ha h₀ e _ w h hw'
    have hj : q.tick p = j :=
      Fin.ext (by
        have hval := congrArg Fin.val hq
        change (selectionSlice p (Schedule.nativeSegments p α ha h₀ e)).prior.length +
          (q.tick p).val =
          (selectionSlice p (Schedule.nativeSegments p α ha h₀ e)).prior.length + j.val at hval
        omega)
    exact ⟨.inr q, by simp only [Wait.tick, hj], he⟩

private noncomputable abbrev Src (α : W) (h₀ : ∀ i, α i ≠ 0) : Set W :=
  zeroLabelCode α h₀ k
private noncomputable abbrev Dual (α : W) (k : ℕ) : Set W :=
  reedSolomon α (Fintype.card I - k)

private noncomputable def heldBranch (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I) (j : FactorySelectionLifetime.Tick p I)
    (w : FactorySelectionLifetime.Wire p I) (K : DitOp) (f : W) : Matrix Out R ℂ :=
  FactorySelectionLifetime.waitBranch p j (w.op (R := R) p K) f *
    (PairedReplacement.prepare p Ref (Src (k := k) p α h₀) (Dual p α k) *
      (nativeBeforeTail p R α ha h₀ e 0).submatrix (tailLayout p).symm id)

/-- Faulty columns for the actual scratch/selection wait followed by the
original raw report. The complementary bank replaces the old predicate. -/
noncomputable def branch (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin k ↪ I) (q : Wait (I := I) p) (K : DitOp) (f : W) : Matrix Out R ℂ :=
  let C := Src (k := k) p α h₀
  let D := Dual p α k
  let X := (nativeBeforeTail p R α ha h₀ e 0).submatrix (tailLayout p).symm id
  match q with
  | .inl (.selectionPort s) => s.branch (R := R) p C D K f * X
  | .inl (.record j w) => heldBranch p α ha h₀ e (.scratch j) w K f
  | .inr (.addressed s) => FinalFactoryFault.swapBranchWithProgram (R := Ref) p C D
      (s.run (ManyBody.placeAt (X := fun _ : ElementarySwap.Site I => ZMod p) s.wire K)) f * X
  | .inr (.record j w) => heldBranch p α ha h₀ e (.selection j) w K f

private theorem heldBranch_eq (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I) (j : FactorySelectionLifetime.Tick p I)
    (w : FactorySelectionLifetime.Wire p I) (K : DitOp) (f : W) :
    heldBranch (R := R) p α ha h₀ e j w K f =
      FactoryClockedIdle.heldOutputOp p (w.op p K) * cleanBranch (R := R) p α ha h₀ e f := by
  rw [heldBranch, FactorySelectionLifetime.waitBranch_terminal]
  simp only [cleanBranch, RecoveryComplementaryFactory.cleanBeforeReadout,
    ElementaryReplacement.prepareAndReplace, Matrix.mul_assoc]

/-- Every declared wait uses one physical representative for all report
branches. For a held record the representative is the original output wire;
otherwise it is the supported replacement in the subsequent swap circuit. -/
theorem resolve (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin k ↪ I) (q : Wait (I := I) p) (K : DitOp) :
    ∃ r : FinalFactoryFault.SwapCut (I := I) p ⊕ FactorySelectionLifetime.Wire p I,
      ∀ f : W, branch (R := R) p α ha h₀ e q K f =
        match r with
        | .inl s => FinalFactoryFault.branch p (Src (k := k) p α h₀) (Dual p α k) (.swap s) f *
            (nativeBeforeTail p R α ha h₀ e 0).submatrix (tailLayout p).symm id
        | .inr w => FactoryClockedIdle.heldOutputOp p (w.op p K) * cleanBranch p α ha h₀ e f := by
  rcases q with (s | ⟨j, w⟩) | (s | ⟨j, w⟩)
  · obtain ⟨r, _, h⟩ := s.resolve (R := R) p (Src (k := k) p α h₀) (Dual p α k) K
    exact ⟨.inl r, fun f => congrArg (fun x => x * _) (h f)⟩
  · exact ⟨.inr w, heldBranch_eq p α ha h₀ e (.scratch j) w K⟩
  · obtain ⟨r, h⟩ := FactoryClockedIdle.swapIdle_withReference (R := Ref) p s K
      (Src (k := k) p α h₀) (Dual p α k)
    exact ⟨.inl r, fun f => congrArg (fun x => x * _) (h f)⟩
  · exact ⟨.inr w, heldBranch_eq p α ha h₀ e (.selection j) w K⟩

theorem support (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin k ↪ I) (hk : k < Fintype.card I) (q : Wait (I := I) p) (K : DitOp)
    (ψ : R → ℂ) (b : FactoryOutputRecord R I p) :
    SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup)
      (branchSlice p (branch p α ha h₀ e q K) ψ b) := by
  obtain ⟨r, h⟩ := resolve (R := R) p α ha h₀ e q K
  rw [funext h]
  cases r with
  | inl s => exact finalTail_support p α ha h₀ e hk (.swap s) ψ b
  | inr w => exact heldOutput_support p α ha h₀ e hk (w.op p K) ψ b

/-- All live nonports in both stages are covered; the witness retains
the original occurrence and wire, independently of the input and report. -/
theorem support_at_occurrence (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin k ↪ I) (hk : k < Fintype.card I)
    (t : Occurrence p ((nativeSegments p α ha h₀ e).steps p))
    (ht : IsWindow p α ha h₀ e t) (w : Wire p I) (hw : IsWait p t w) (K : DitOp) :
    ∃ q : Wait (I := I) p, occurrence p α ha h₀ e (q.tick p) = t ∧ q.wire p = w ∧
      ∀ (ψ : R → ℂ) (b : FactoryOutputRecord R I p),
        SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup)
          (branchSlice p (branch p α ha h₀ e q K) ψ b) := by
  obtain ⟨q, hq, he⟩ := wait_at_occurrence p α ha h₀ e t ht w hw
  exact ⟨q, hq, he, support p α ha h₀ e hk q K⟩

/-- The fault remains in the same one-site error space when this
factory supplies the dit half through the ideal appended Fourier. -/
theorem dit_support_at_occurrence {d : ℕ} (hm : Fintype.card I = 3 * d + 1)
    (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (e : Fin (2 * d) ↪ I)
    (t : Occurrence p ((nativeSegments p α ha h₀ e).steps p))
    (ht : IsWindow p α ha h₀ e t) (w : Wire p I) (hw : IsWait p t w) (K : DitOp) :
    ∃ q : Wait (I := I) p, occurrence p α ha h₀ e (q.tick p) = t ∧ q.wire p = w ∧
      ∀ (ψ : R → ℂ) (b : FactoryOutputRecord R I p),
        SelectedSupport p (syndromeTarget (reedSolomon α (d + 1)).toAddSubgroup)
          ((weightedFourierCircuit p (polynomialFourierWeights p α ha h₀)).op *ᵥ
            branchSlice p (branch p α ha h₀ e q K) ψ b) := by
  obtain ⟨q, hq, hw', hs⟩ :=
    support_at_occurrence (R := R) p α ha h₀ e (by omega) t ht w hw K
  exact ⟨q, hq, hw', fun ψ b =>
    RecoveryComplementaryFactory.dit_rotate_support p hm α ha h₀ (hs ψ b)⟩

/-- The gate at this local selection index is replaced on its original
ports. The list decomposition keeps consecutive identical labels distinct. -/
noncomputable def activeCut (j : SelectionTick (I := I) p)
    (K : Matrix (ElementarySwap.Basis I p) (ElementarySwap.Basis I p) ℂ)
    (hK : K ∈ ManyBody.supportedOperators (fun _ : ElementarySwap.Site I => ZMod p)
      (FactorySelectionCoverage.gates (I := I) p)[j.val].ports) :
    FinalFactoryFault.SwapCut (I := I) p := by
  let gs := FactorySelectionCoverage.gates (I := I) p
  refine ⟨gs.take j.val, gs[j.val], gs.drop (j.val + 1), ?_, K, hK⟩
  have he := List.take_succ_eq_append_getElem j.isLt
  have hs := List.take_append_drop (j.val + 1) gs
  rw [he, List.append_assoc] at hs
  exact hs.symm

/-- A replacement of an active selection gate in the corrected native
clock obeys the same bound on every retained raw branch. -/
theorem selection_gate_support (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin k ↪ I) (hk : k < Fintype.card I) (j : SelectionTick (I := I) p)
    (K : Matrix (ElementarySwap.Basis I p) (ElementarySwap.Basis I p) ℂ)
    (hK : K ∈ ManyBody.supportedOperators (fun _ : ElementarySwap.Site I => ZMod p)
      (FactorySelectionCoverage.gates (I := I) p)[j.val].ports) :
    operation p (occurrence p α ha h₀ e (.selection j)) = .swap (activeCut p j K hK).gate ∧
      ∀ (ψ : R → ℂ) (b : FactoryOutputRecord R I p),
        SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup)
          (branchSlice p (fun f => FinalFactoryFault.branch p (Src (k := k) p α h₀)
            (Dual p α k) (.swap (activeCut p j K hK)) f *
              (nativeBeforeTail p R α ha h₀ e 0).submatrix (tailLayout p).symm id) ψ b) := by
  constructor
  · rw [operation_occurrence, oldOccurrence, FactorySelectionCoverage.selection_operation]
    rfl
  · exact finalTail_support p α ha h₀ e hk (.swap (activeCut p j K hK))

end FTQCLean.AharonovBenOr.RecoveryComplementarySelectionWait
