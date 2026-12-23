/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.ComplementaryWaits
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.TargetFourier

/-!
# Coverage of the complementary schedule

Every active gate and every wait of the complementary factory has a position in the original
schedule.
-/

/-!
## Physical waits during scratch initialization and conditional selection

The complementary predicate changes the length of the arithmetic segment,
but it neither introduces nor retires any register. Compare the two clocks by
the local position in the unchanged suffix and by the actual live inventory.
Transport the local operator in the fixed-report quantum circuit, not in a
channel that has discarded the report or the fallback.
-/

section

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

end

section

open Matrix ManyBody

/-!
## Exhaustive single-wait dispatch on the corrected factory clock

The corrected program is partitioned by physical position. Recompiling
the complementary predicate changes the positions after that predicate,
not the identity of any waiting wire. One branch operator, with its
original occurrence and wire certified, works for every unnormalized
output record and every input with a live reference.
-/

namespace FTQCLean.AharonovBenOr.RecoveryComplementaryWaitCoverage

open PreparedFactory FactoryProbes FactoryOutputRecovery RecoveryFaultLocations
open FactoryWireClock
open FactoryPrivateWireCoverage (ProgramStage)
open RecoveryComplementaryFactory (nativeSegments terminalPrefix)
open RecoveryComplementaryClock (earlySteps originalSlice recompiledSlice EarlyOccurrence)

variable {I : Type} [Fintype I] [DecidableEq I]

variable (p : ℕ) [Fact p.Prime]

variable {R : Type} [Fintype R] [DecidableEq R]

local notation "W" => I → ZMod p
local notation "DitOp" => Matrix (ZMod p) (ZMod p) ℂ
local notation "Out" => TailOutput R I p

/-- The prefix followed by corrected paired allocations and arithmetic,
then scratch and selection, and finally the terminal readout window. -/
private theorem segment_partition (s : Schedule.NativeSegments p I)
    (j : Occurrence p (s.steps p)) :
    j.val < (earlySteps p s).length ∨
      FactoryPrivateWireCoverage.IsFinalAllocation p s j ∨
      (ProgramStage.finalCopy.slice p s).Contains p j ∨
      (ProgramStage.finalPredicate.slice p s).Contains p j ∨
      (FactorySelectionCoverage.scratchSlice p s).Contains p j ∨
      (FactorySelectionCoverage.selectionSlice p s).Contains p j ∨
      (FactorySelectionCoverage.selectionSlice p s).prior.length + s.swap.length ≤ j.val := by
  simp only [earlySteps, FactoryPrivateWireCoverage.IsFinalAllocation,
    FactoryPrivateWireCoverage.finalCopySlice, FactoryPrivateWireCoverage.finalWorkSlice,
    ProgramStage.slice, ProgramStage.body, FactorySelectionCoverage.scratchSlice,
    FactorySelectionCoverage.selectionSlice, Slice.Contains, List.length_append]
  omega

variable {k : ℕ}

/-- The terminal prefix begins exactly where the selection interval ends. -/
theorem terminal_start (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin k ↪ I) :
    (terminalPrefix p α ha h₀ e).prior.length =
      (FactorySelectionCoverage.selectionSlice p (nativeSegments p α ha h₀ e)).prior.length +
        (nativeSegments p α ha h₀ e).swap.length := by
  rw [← List.length_append]
  rfl

/-- The case split uses indices into one corrected master list,
rather than equality of possibly repeated operation labels. -/
theorem occurrence_partition (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin k ↪ I) (j : Occurrence p ((nativeSegments p α ha h₀ e).steps p)) :
    (recompiledSlice p α ha h₀ e).Contains p j ∨
      FactoryPrivateWireCoverage.IsFinalAllocation p (nativeSegments p α ha h₀ e) j ∨
      RecoveryComplementaryProgramWait.IsProgram p α ha h₀ e j ∨
      RecoveryComplementarySelectionWait.IsWindow p α ha h₀ e j ∨
      (terminalPrefix p α ha h₀ e).prior.length ≤ j.val := by
  rcases segment_partition p (nativeSegments p α ha h₀ e) j with h | h | h | h | h | h | h
  · left
    rw [RecoveryComplementaryClock.earlySteps_eq p α ha h₀ e] at h
    simpa only [Slice.Contains, recompiledSlice, List.length_nil, Nat.zero_add,
      Nat.zero_le, true_and] using h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inl (Or.inr h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr h))))
  · right; right; right; right
    rw [terminal_start]
    exact h

/-- Evidence that a fixed-report operator comes from the specified
physical wait. The typed local clock and its embedding are retained in
each case, including the unmodified prefix and the recompiled suffix. -/
inductive Resolves (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin k ↪ I) (K : DitOp) :
    Occurrence p ((nativeSegments p α ha h₀ e).steps p) → Wire p I →
      (W → Matrix Out R ℂ) → Prop
  | early (q : EarlyOccurrence p α ha h₀ e)
      (z : FactoryWireCoverage.NativeWait p α ha h₀ e)
      (hz : z.occurrence p = (originalSlice p α ha h₀ e).at p q) :
      Resolves α ha h₀ e K ((recompiledSlice p α ha h₀ e).at p q) (z.wire p)
        (RecoveryComplementaryClock.corrected (k := k) p α h₀ (z.branch p K))
  | allocation (t : FactoryTailChronology.AllocationTick p I)
      (q : RecoveryComplementaryHeldWait.Allocation I p) (hq : q.tick p = .inr t) :
      Resolves α ha h₀ e K (RecoveryComplementaryHeldWait.occurrence p α ha h₀ e t)
        (q.wire p) (RecoveryComplementaryHeldWait.factoryBranch p α ha h₀ e q K)
  | program (t : RecoveryComplementaryProgramWait.ComplementaryTick p α h₀ k)
      (q : RecoveryComplementaryProgramWait.ProgramWait p
        (zeroLabelCode α h₀ k : Set W) (reedSolomon α (Fintype.card I - k) : Set W))
      (hq : (q.original p).tick p = .inr t) :
      Resolves α ha h₀ e K (RecoveryComplementaryProgramWait.occurrence p α ha h₀ e t)
        ((q.original p).wire p) (RecoveryComplementaryProgramWait.factoryBranch p α ha h₀ e q K)
  | selection (q : RecoveryComplementarySelectionWait.Wait p) :
      Resolves α ha h₀ e K
        (RecoveryComplementarySelectionWait.occurrence p α ha h₀ e (q.tick p))
        (q.wire p) (RecoveryComplementarySelectionWait.branch p α ha h₀ e q K)
  | terminal (q : FactoryWireCoverage.TerminalWait p I) :
      Resolves α ha h₀ e K ((terminalPrefix p α ha h₀ e).at p (q.tick p))
        (q.wire p) (RecoveryComplementaryFactory.terminalWaitBranch p α ha h₀ e q K)

/-- A physical idle may be replaced with any one-dit operator. The
contract applies to each fixed report before normalization, without
discarding the retained bank, workspace or reference. -/
theorem complete [Nonempty I] (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin k ↪ I) (hpos : 1 ≤ k) (hk : k < Fintype.card I)
    (j : Occurrence p ((nativeSegments p α ha h₀ e).steps p)) (w : Wire p I)
    (hw : IsWait p j w) (K : DitOp) :
    ∃ B, Resolves (R := R) p α ha h₀ e K j w B ∧
      ∀ (ψ : R → ℂ) (b : FactoryOutputRecord R I p),
        SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup)
          (branchSlice p B ψ b) := by
  rcases occurrence_partition p α ha h₀ e j with h | h | h | h | h
  · obtain ⟨q, rfl⟩ := (recompiledSlice p α ha h₀ e).at_exists p j h
    obtain ⟨z, hz, rfl, hs⟩ :=
      RecoveryComplementaryClock.wait_dispatch (R := R) p α ha h₀ e hpos hk q w hw K
    exact ⟨_, .early q z hz, hs⟩
  · obtain ⟨t, q, rfl, hq, rfl, hs⟩ :=
      RecoveryComplementaryHeldWait.allocation_at_occurrence (R := R) p α ha h₀ e hk j h w hw K
    exact ⟨_, .allocation t q hq, hs⟩
  · obtain ⟨t, q, rfl, hq, rfl, hs⟩ :=
      RecoveryComplementaryProgramWait.support_at_occurrence (R := R) p α ha h₀ e hk j h w hw K
    exact ⟨_, .program t q hq, hs⟩
  · obtain ⟨q, rfl, rfl, hs⟩ :=
      RecoveryComplementarySelectionWait.support_at_occurrence (R := R) p α ha h₀ e hk j h w hw K
    exact ⟨_, .selection q, hs⟩
  · obtain ⟨q, rfl, rfl⟩ := (terminalPrefix p α ha h₀ e).wait_complete p j w h hw
    refine ⟨_, .terminal q, fun ψ b => ?_⟩
    cases q with
    | spectator z =>
      exact RecoveryComplementaryFactory.retained_wait_support p α ha h₀ e hk z K ψ b
    | unreadFlag z =>
      exact RecoveryComplementaryFactory.unreadFlag_wait_support p α ha h₀ e hk z K ψ b

/-- After the factory, the selected target receives the serialized Fourier
layer. Its later ticks are distinct from all factory ticks. -/
abbrev DitTick (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin (2 * d) ↪ I) :=
  Occurrence p ((nativeSegments p α ha h₀ e).steps p) ⊕ RecoveryTargetHeldFourier.Tick I

/-- Live and disjoint at an actual native step or through the subsequent
selected-word rotation. Retired flags are excluded in the latter case. -/
def IsDitWait (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin (2 * d) ↪ I) (j : DitTick p α ha h₀ e) (w : Wire p I) : Prop :=
  match j with
  | .inl i => IsWait p i w
  | .inr i => RecoveryTargetHeldFourier.IsWaitAt p ((nativeSegments p α ha h₀ e).steps p) i w

/-- The dit contract includes the ideal Fourier after a factory wait and
the actual faulty Fourier schedule after an appended wait. -/
inductive ResolvesDit (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin (2 * d) ↪ I) (K : DitOp) :
    DitTick p α ha h₀ e → Wire p I →
      ((R → ℂ) → FactoryOutputRecord R I p → W → ℂ) → Prop
  | factory {j w B} (h : Resolves (R := R) p α ha h₀ e K j w B) :
      ResolvesDit α ha h₀ e K (.inl j) w (fun ψ b =>
        (weightedFourierCircuit p (polynomialFourierWeights p α ha h₀)).op *ᵥ
          branchSlice p B ψ b)
  | rotate (q : RecoveryTargetHeldFourier.Wait p I) :
      ResolvesDit α ha h₀ e K (.inr (q.tick p)) (q.wire p)
        (RecoveryTargetHeldFourier.ditBranch p α ha h₀ e q K)

/-- Every addressed live wait of the full dit preparation produces a
selected word in the one-site support space, with one witness uniform
over reference amplitudes and raw reports. -/
theorem dit_complete [Nonempty I] {d : ℕ} (hm : Fintype.card I = 3 * d + 1) (hd : 1 ≤ d)
    (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (e : Fin (2 * d) ↪ I)
    (j : DitTick p α ha h₀ e) (w : Wire p I) (hw : IsDitWait p α ha h₀ e j w) (K : DitOp) :
    ∃ B, ResolvesDit (R := R) p α ha h₀ e K j w B ∧
      ∀ (ψ : R → ℂ) (b : FactoryOutputRecord R I p),
        SelectedSupport p (syndromeTarget (reedSolomon α (d + 1)).toAddSubgroup) (B ψ b) := by
  cases j with
  | inl j =>
    obtain ⟨B, hB, hs⟩ := complete (R := R) p α ha h₀ e (by omega) (by omega) j w hw K
    exact ⟨_, .factory hB, fun ψ b => RecoveryComplementaryFactory.dit_rotate_support p hm
      α ha h₀ (hs ψ b)⟩
  | inr j =>
    obtain ⟨q, rfl, rfl, hs⟩ :=
      RecoveryTargetHeldFourier.dit_wait_complete (R := R) p hm α ha h₀ e j w hw K
    exact ⟨_, .rotate q, hs⟩

end FTQCLean.AharonovBenOr.RecoveryComplementaryWaitCoverage

/-!
## Active locations in the recompiled polynomial-code target factory

Each physical occurrence selects the type of its admissible single
replacement: an initializer column, a supported operator on the
active gate, the selected delay, or a flag operator just before the
original readout. The active fault model does not replace the
classical report by an independent arbitrary outcome.
-/

namespace FTQCLean.AharonovBenOr.RecoveryComplementaryActiveCoverage

open PreparedFactory FactoryProbes FactoryOutputRecovery RecoveryFaultLocations
open FactoryWireClock
open ElementaryReplacement (coordinates)
open RecoveryComplementaryFactory (nativeSegments terminalPrefix)
open RecoveryComplementaryClock (EarlyOccurrence originalSlice recompiledSlice corrected)
open FactoryInitialization (Initializer)
open FactorySelectionCoverage (SelectionTick)
open RecoveryComplementaryBirth (Location)
open RecoveryComplementaryProgramWait (ComplementaryTick)

variable {I : Type} [Fintype I] [DecidableEq I]

variable (p : ℕ) [Fact p.Prime]

variable {k : ℕ}

local notation "W" => I → ZMod p
local notation "DitOp" => Matrix (ZMod p) (ZMod p) ℂ
local notation "SwapBasis" => ElementarySwap.Basis I p
local notation "Active" => FactoryNativeRecovery.ActiveLocation

/-- The later bank allocation tick determines the input column and its
physical wire without searching for an initializer by label. -/
noncomputable def bankBirth : FactoryTailChronology.AllocationTick p I → Location I p
  | .copy t =>
    let v := (PairedReplacement.visits I)[t.val]'(by
      simpa only [FactoryCopyAllocationClock.targets, List.length_map] using t.isLt)
    .finalCopy v.1 v.2
  | .workspace t =>
    let v := (FactoryWorkspaceClock.allocationOrder (J := I) (A := Bool × I) p)[t.val]
    .finalWorkspace v.1 ⟨v.2, by
      intro i hi
      have hv : v ∈ FactoryWorkspaceClock.allocationOrder (J := I) (A := Bool × I) p :=
        List.getElem_mem t.isLt
      have h := FactoryWorkspaceClock.allocationOrder_noncopy p hv
      rw [hi] at h
      exact Bool.noConfusion h⟩

private theorem bank_initializer (e : Fin k ↪ I) (t : FactoryTailChronology.AllocationTick p I) :
    (bankBirth p t).initializer (e := e) = FactoryPrivateBankClock.initializer p (.inr t) := by
  cases t <;> rfl

/-- Each paired birth position has an exact initializer, including the
non-copy address of a workspace allocation. -/
theorem allocation_birth (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin k ↪ I) (j : Occurrence p ((nativeSegments p α ha h₀ e).steps p))
    (hj : FactoryPrivateWireCoverage.IsFinalAllocation p (nativeSegments p α ha h₀ e) j) :
    ∃ q : Location I p, operation p j = (q.initializer (e := e)).step p := by
  let gs := (nativeSegments p α ha h₀ e).finalArithmetic
  obtain ⟨t, ht⟩ := FactoryPrivateWireCoverage.occurrenceWithFinalArithmetic_final_exists
    p α ha h₀ e gs j hj
  refine ⟨bankBirth p t, ?_⟩
  calc
    operation p j =
        operation p (FactoryPrivateWireCoverage.occurrenceWithFinalArithmetic
          p α ha h₀ e gs (.inr t)) := congrArg (operation p) ht.symm
    _ = operation p (FactoryPrivateWireCoverage.occurrence p α ha h₀ e (.inr t)) :=
      FactoryPrivateWireCoverage.occurrenceWithFinalArithmetic_operation p α ha h₀ e gs (.inr t)
    _ = _ := (FactoryPrivateWireCoverage.operation_occurrence p α ha h₀ e (.inr t)).trans
      (congrArg (Initializer.step p) (bank_initializer p e t).symm)

/-- At each scratch initializer the active wire is the original
allocated scratch site, not a later touching swap gate. -/
theorem scratch_operation (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin k ↪ I) (j : FactorySelectionCoverage.ScratchTick I) :
    operation p (RecoveryComplementarySelectionWait.occurrence p α ha h₀ e (.scratch j)) =
      ((Location.scratch (p := p) (coordinates I)[j.val]).initializer (e := e)).step p := by
  rw [RecoveryComplementarySelectionWait.operation_occurrence,
    RecoveryComplementarySelectionWait.oldOccurrence,
    FactorySelectionCoverage.scratch_operation]
  rfl

/-- The active step in the shared prefix has two compatible clock embeddings. -/
structure EarlyCut (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin k ↪ I) where
  tick : EarlyOccurrence p α ha h₀ e
  active : Active p α ha h₀ e
  original : active.occurrence p = (originalSlice p α ha h₀ e).at p tick

/-- A birth is identified by its exact corrected index and initializer. -/
structure BirthCut (xs : List (Schedule.Step I p)) (e : Fin k ↪ I) where
  tick : Occurrence p xs
  location : Location I p
  step : operation p tick = (location.initializer (e := e)).step p

/-- A witness keeps the exact corrected occurrence, as well as any
different original index used to evaluate a shared prefix fault. -/
inductive Cut (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin k ↪ I) where
  | early (s : EarlyCut p α ha h₀ e)
  | birth (s : BirthCut p ((nativeSegments p α ha h₀ e).steps p) e)
  | program (t : ComplementaryTick p α h₀ k)
  | selection (t : SelectionTick (I := I) p)
  | terminal (t : FactoryTerminalClock.Tick I)

/-- Master-clock position of the physical replacement. -/
noncomputable def Cut.occurrence {α : W} {ha : Function.Injective α} {h₀ : ∀ i, α i ≠ 0}
    {e : Fin k ↪ I} :
    Cut p α ha h₀ e → Occurrence p ((nativeSegments p α ha h₀ e).steps p)
  | .early s => (recompiledSlice p α ha h₀ e).at p s.tick
  | .birth s => s.tick
  | .program t => RecoveryComplementaryProgramWait.occurrence p α ha h₀ e t
  | .selection t => RecoveryComplementarySelectionWait.occurrence p α ha h₀ e (.selection t)
  | .terminal t => (terminalPrefix p α ha h₀ e).at p t

/-- Every factory operation has a cut; the choice is independent of
its replacement, input state and raw report. -/
theorem cut_at (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin k ↪ I) (j : Occurrence p ((nativeSegments p α ha h₀ e).steps p)) :
    ∃ c : Cut p α ha h₀ e, c.occurrence p = j := by
  rcases RecoveryComplementaryWaitCoverage.occurrence_partition p α ha h₀ e j with
    h | h | h | h | h
  · obtain ⟨q, rfl⟩ := (recompiledSlice p α ha h₀ e).at_exists p j h
    obtain ⟨x, hx⟩ := RecoveryComplementaryClock.active_at p α ha h₀ e q
    exact ⟨.early ⟨q, x, hx⟩, rfl⟩
  · obtain ⟨s, hs⟩ := allocation_birth p α ha h₀ e j h
    exact ⟨.birth ⟨j, s, hs⟩, rfl⟩
  · obtain ⟨t, rfl⟩ := RecoveryComplementaryProgramWait.occurrence_exists p α ha h₀ e j h
    exact ⟨.program t, rfl⟩
  · obtain ⟨t, rfl⟩ := RecoveryComplementarySelectionWait.occurrence_exists p α ha h₀ e j h
    cases t with
    | scratch t =>
      exact ⟨.birth ⟨_, .scratch (coordinates I)[t.val],
        scratch_operation p α ha h₀ e t⟩, rfl⟩
    | selection t => exact ⟨.selection t, rfl⟩
  · obtain ⟨t, rfl⟩ := (terminalPrefix p α ha h₀ e).at_surjective p j h
    exact ⟨.terminal t, rfl⟩

/-- Actual selection-gate ports, type-level to exclude unsupported operators. -/
noncomputable abbrev SwapReplacement (t : SelectionTick (I := I) p) :=
  { K : Matrix SwapBasis SwapBasis ℂ //
    K ∈ ManyBody.supportedOperators (fun _ : ElementarySwap.Site I => ZMod p)
      (FactorySelectionCoverage.gates (I := I) p)[t.val].ports }

/-- An elementary branch can carry a ket on a birth, or the matrix
allowed by its original active gate. -/
noncomputable def Cut.Replacement {α : W} {ha : Function.Injective α} {h₀ : ∀ i, α i ≠ 0}
    {e : Fin k ↪ I} : Cut p α ha h₀ e → Type
  | .early s => FactoryNativeRecovery.ActiveReplacement p s.active
  | .birth .. => ZMod p → ℂ
  | .program t => RecoveryComplementaryProgramActive.Replacement p t
  | .selection t => SwapReplacement p t
  | .terminal _ => DitOp

variable {R : Type} [Fintype R] [DecidableEq R]

local notation "Out" => TailOutput R I p
local notation "Ref" => TailReference R I p

local instance : Fintype Ref := inferInstance
local instance : DecidableEq Ref := inferInstance
local instance : Fintype Out := inferInstance
local instance : DecidableEq Out := FinalFactoryFault.finalDecEqWork p

private noncomputable abbrev Src (α : W) (h₀ : ∀ i, α i ≠ 0) (k : ℕ) : Set W :=
  zeroLabelCode α h₀ k

private noncomputable abbrev Dual (α : W) (k : ℕ) : Set W :=
  reedSolomon α (Fintype.card I - k)

/-- The unnormalized branch of one active replacement. When a flag
read is faulted the matrix precedes its original measurement projector;
a replacement of the classical readout rule is a different model. -/
noncomputable def Cut.branch [Nonempty I] (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin k ↪ I) (hpos : 1 ≤ k) (c : Cut p α ha h₀ e)
    (K : c.Replacement p) (f : W) : Matrix Out R ℂ :=
  match c, K with
  | .early s, M =>
    corrected (k := k) p α h₀ (FactoryNativeRecovery.Location.branch p hpos (.inl s.active) M) f
  | .birth s, a =>
    RecoveryComplementaryBirth.tailBranch p (Src p α h₀ k) (Dual p α k) s.location a f *
      (nativeBeforeTail p R α ha h₀ e 0).submatrix (tailLayout p).symm id
  | .program t, M => RecoveryComplementaryProgramActive.branch p α ha h₀ e t M f
  | .selection t, M =>
    FinalFactoryFault.branch p (Src p α h₀ k) (Dual p α k)
      (.swap (RecoveryComplementarySelectionWait.activeCut p t M.val M.property)) f *
        (nativeBeforeTail p R α ha h₀ e 0).submatrix (tailLayout p).symm id
  | .terminal t, M => RecoveryComplementaryFactory.terminalBranch p α ha h₀ e t M f

/-- The single active fault retains the selected target in its linear
one-site error space for every original raw record and live reference. -/
theorem Cut.support [Nonempty I] (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin k ↪ I) (hpos : 1 ≤ k) (hk : k < Fintype.card I)
    (c : Cut p α ha h₀ e) (K : c.Replacement p)
    (ψ : R → ℂ) (b : FactoryOutputRecord R I p) :
    SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup)
      (branchSlice p (Cut.branch p α ha h₀ e hpos c K) ψ b) := by
  cases c with
  | early s =>
    obtain ⟨g, he, hs⟩ := RecoveryComplementaryClock.active_dispatch (R := R) p α ha h₀ e
      hpos hk s.tick s.active s.original K
    change SelectedSupport p _
      (branchSlice p (corrected (k := k) p α h₀
        (FactoryNativeRecovery.Location.branch p hpos (.inl s.active) K)) ψ b)
    unfold corrected
    rw [funext he]
    exact hs ψ b
  | birth s => exact RecoveryComplementaryBirth.support p α ha h₀ e hk s.location K ψ b
  | program t => exact RecoveryComplementaryProgramActive.support p α ha h₀ e hk t K ψ b
  | selection t =>
    exact (RecoveryComplementarySelectionWait.selection_gate_support p α ha h₀ e hk
      t K.val K.property).2 ψ b
  | terminal t => exact RecoveryComplementaryFactory.terminal_support p α ha h₀ e hk t K ψ b

/-- Exhaustive physical operation statement in master-list coordinates. -/
theorem complete [Nonempty I] (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin k ↪ I) (hpos : 1 ≤ k) (hk : k < Fintype.card I)
    (j : Occurrence p ((nativeSegments p α ha h₀ e).steps p)) :
    ∃ c : Cut p α ha h₀ e, c.occurrence p = j ∧
      ∀ (K : c.Replacement p) (ψ : R → ℂ) (b : FactoryOutputRecord R I p),
        SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup)
          (branchSlice p (Cut.branch p α ha h₀ e hpos c K) ψ b) := by
  obtain ⟨c, hc⟩ := cut_at p α ha h₀ e j
  exact ⟨c, hc, Cut.support p α ha h₀ e hpos hk c⟩

/-- Active cuts for the original dit preparation, either within the
corrected factory or at the selected port of a subsequent Fourier tick. -/
abbrev DitCut (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin (2 * d) ↪ I) :=
  Cut p α ha h₀ e ⊕ RecoveryTargetHeldFourier.Tick I

/-- Only the later tick's selected port may carry the active matrix;
spectator waits are a separate fault, not combined with it. -/
noncomputable def ditReplacement {α : W} {ha : Function.Injective α} {h₀ : ∀ i, α i ≠ 0}
    {d : ℕ} {e : Fin (2 * d) ↪ I} : DitCut p α ha h₀ e → Type
  | .inl c => c.Replacement p
  | .inr _ => DitOp

/-- The active dit cut uses the same physical time domain as dit waits. -/
noncomputable def ditOccurrence {α : W} {ha : Function.Injective α} {h₀ : ∀ i, α i ≠ 0}
    {d : ℕ} {e : Fin (2 * d) ↪ I} :
    DitCut p α ha h₀ e → RecoveryComplementaryWaitCoverage.DitTick p α ha h₀ e
  | .inl c => .inl (c.occurrence p)
  | .inr j => .inr j

/-- Selected-output ket for one active location and the true recorded
output. An earlier fault is followed by the ideal rotation; a rotation
fault instead acts upon the clean compiled factory. -/
noncomputable def ditBranch [Nonempty I] {d : ℕ} (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin (2 * d) ↪ I) (hd : 1 ≤ d)
    (c : DitCut p α ha h₀ e) (K : ditReplacement p c)
    (ψ : R → ℂ) (b : FactoryOutputRecord R I p) : W → ℂ :=
  let w := polynomialFourierWeights p α ha h₀
  match c, K with
  | .inl c, M =>
    (weightedFourierCircuit p w).op *ᵥ branchSlice p (Cut.branch p α ha h₀ e (by omega) c M) ψ b
  | .inr j, M =>
    fourierReplacement .forward w (coordinates I)[j.val] M *ᵥ
      branchSlice p (RecoveryComplementaryFactory.cleanBranch p α ha h₀ e) ψ b

/-- Every active occurrence on the full dit preparation has one
clock witness and the same one-site support guarantee. -/
theorem dit_complete [Nonempty I] {d : ℕ} (hd : 1 ≤ d) (hm : Fintype.card I = 3 * d + 1)
    (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (e : Fin (2 * d) ↪ I)
    (j : RecoveryComplementaryWaitCoverage.DitTick p α ha h₀ e) :
    ∃ c : DitCut p α ha h₀ e, ditOccurrence p c = j ∧
      ∀ (K : ditReplacement p c) (ψ : R → ℂ) (b : FactoryOutputRecord R I p),
        SelectedSupport p (syndromeTarget (reedSolomon α (d + 1)).toAddSubgroup)
          (ditBranch p α ha h₀ e hd c K ψ b) := by
  cases j with
  | inl j =>
    obtain ⟨c, rfl⟩ := cut_at p α ha h₀ e j
    refine ⟨.inl c, rfl, fun K ψ b => ?_⟩
    exact RecoveryComplementaryFactory.dit_rotate_support p hm α ha h₀
      (Cut.support p α ha h₀ e (by omega) (by omega) c K ψ b)
  | inr j =>
    exact ⟨.inr j, rfl, fun K ψ b =>
      RecoveryComplementaryFactory.dit_rotation_fault_support p hm (e := e)
        (coordinates I)[j.val] K ψ b⟩

end FTQCLean.AharonovBenOr.RecoveryComplementaryActiveCoverage

end
