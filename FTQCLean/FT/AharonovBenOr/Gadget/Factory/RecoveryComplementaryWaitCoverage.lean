/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.RecoveryComplementaryProgramWait
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.RecoveryComplementarySelectionWait
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.RecoveryTargetHeldFourier

/-!
# Exhaustive single-wait dispatch on the corrected factory clock

The corrected program is partitioned by physical position. Recompiling
the complementary predicate changes the positions after that predicate,
not the identity of any waiting wire. One branch operator, with its
original occurrence and wire certified, works for every unnormalized
output record and every input with a live reference.
-/

open Matrix ManyBody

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
