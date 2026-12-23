/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.RecoveryComplementaryProgramWait

/-!
# Active replacements in the complementary paired programs

The two gate programs use different port types. A copy SUM can
affect the original probe and one resident copy; a compiled predicate
gate acts on one lane. In both cases the cut is reconstructed from
the actual position and carries its port support into the branch theorem.
-/

open Matrix

namespace FTQCLean.AharonovBenOr.RecoveryComplementaryProgramActive

open PreparedFactory FactoryProbes FactoryOutputRecovery RecoveryFaultLocations FactoryWireClock
open RecoveryComplementaryProgramWait (ComplementaryTick occurrence IsProgram)
open FactoryPrivateGateCoverage (Tick)
open FactoryHeldRecordClock (FinalTick)

variable {I : Type} [Fintype I] [DecidableEq I]
variable (p : ℕ) [Fact p.Prime]
variable {R : Type} [Fintype R] [DecidableEq R]
variable {k : ℕ}

local notation "W" => I → ZMod p
local notation "Out" => TailOutput R I p
local notation "Cpy" => RepeatedExtraction.Basis (Bool × I) I p
local notation "Lane" => PairedReplacement.Lane I p
local notation "CopySite" => RepeatedExtraction.Site (Bool × I) I

/-- The two addressed ports of one physical probe copy SUM. -/
noncomputable def copyPorts (j : Fin (PairedReplacement.visits I).length) :
    Finset CopySite :=
  (RepeatedExtraction.extractionGate (p := p) (PairedReplacement.visits I)[j.val]).addressed.ports

private noncomputable abbrev Src (α : W) (h₀ : ∀ i, α i ≠ 0) (k : ℕ) : Set W :=
  zeroLabelCode α h₀ k

private noncomputable abbrev Dual (α : W) (k : ℕ) : Set W :=
  reedSolomon α (Fintype.card I - k)

private theorem split_at {A : Type} (xs : List A) (t : Fin xs.length) :
    xs = xs.take t.val ++ xs[t.val] :: xs.drop (t.val + 1) := by
  have h := List.take_append_drop (t.val + 1) xs
  rw [List.take_succ_eq_append_getElem t.isLt, List.append_assoc] at h
  exact h.symm

/-- The replacement is on the source and resident ports of this
precise occurrence of the copy SUM. -/
noncomputable def copyCut (j : Fin (PairedReplacement.visits I).length) (K : Matrix Cpy Cpy ℂ)
    (hK : K ∈ ManyBody.supportedOperators (fun _ : CopySite => ZMod p) (copyPorts p j)) :
    FinalFactoryFault.CopyCut (I := I) p :=
  let xs := PairedReplacement.visits I
  ⟨xs.take j.val, xs[j.val], xs.drop (j.val + 1), split_at xs j, K, hK⟩

/-- The cut is within the lane at the compiler's actual local index;
no search for the first occurrence of a repeated gate is involved. -/
noncomputable def predicateCut {C D : Set W} (j : FactoryCompilerClock.Tick p C D)
    (K : Matrix Lane Lane ℂ)
    (hK : K ∈ ManyBody.supportedOperators (fun _ : PairedReplacement.LaneSite I p => ZMod p)
      (j.activeGate p C D).addressed.ports) : FinalFactoryFault.PredicateCut p C D :=
  let xs := PairedReplacement.laneSchedule p C D
  ⟨xs.take j.gate.val, j.activeGate p C D, xs.drop (j.gate.val + 1),
    split_at xs j.gate, K, hK⟩

/-- Supported replacement inputs depend on the actual active program
gate and therefore cannot put a copy operator on a predicate lane. -/
def Replacement {C D : Set W} : FinalTick p C D → Type
  | .copy j => { K : Matrix Cpy Cpy ℂ //
      K ∈ ManyBody.supportedOperators (fun _ : CopySite => ZMod p) (copyPorts p j) }
  | .compiler j => { K : Matrix Lane Lane ℂ //
      K ∈ ManyBody.supportedOperators (fun _ : PairedReplacement.LaneSite I p => ZMod p)
        (j.activeGate p C D).addressed.ports }

local notation "TRef" => TailReference R I p
local instance : DecidableEq TRef := inferInstance
local instance : Fintype TRef := inferInstance
local instance : Fintype Out := inferInstance
local instance : DecidableEq Out := FinalFactoryFault.finalDecEqWork p

/-- Raw output operator with exactly the chosen gate replaced. The
unaffected parts of the factory are not replaced by projected data
states; the clean native head and full recorded tail remain. -/
noncomputable def branch (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin k ↪ I) (t : ComplementaryTick p α h₀ k) (K : Replacement p t) (f : W) :
    Matrix Out R ℂ :=
  match t, K with
  | .copy j, K =>
    FinalFactoryFault.copyBranch p (Src p α h₀ k) (Dual p α k)
      (copyCut p j K.val K.property) f *
      (nativeBeforeTail p R α ha h₀ e 0).submatrix (tailLayout p).symm id
  | .compiler j, K =>
    FinalFactoryFault.branch p (Src p α h₀ k) (Dual p α k)
      (.predicate (j.activeLane p _ _) (predicateCut p j K.val K.property)) f *
      (nativeBeforeTail p R α ha h₀ e 0).submatrix (tailLayout p).symm id

/-- Either type of replacement satisfies the same selected-word
bound on every fixed raw report and all retained registers. -/
theorem support (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin k ↪ I) (hk : k < Fintype.card I)
    (t : ComplementaryTick p α h₀ k) (K : Replacement p t)
    (ψ : R → ℂ) (b : FactoryOutputRecord R I p) :
    SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup)
      (branchSlice p (branch p α ha h₀ e t K) ψ b) := by
  cases t with
  | copy j =>
    exact RecoveryComplementaryFactory.finalCopy_support p α ha h₀ e hk
      (copyCut p j K.val K.property) ψ b
  | compiler j =>
    exact RecoveryComplementaryFactory.finalTail_support p α ha h₀ e hk
      (.predicate (j.activeLane p _ _) (predicateCut p j K.val K.property)) ψ b

/-- Recover the type of replacement from a master-list occurrence;
once recovered, every supported matrix at that occurrence is covered. -/
theorem support_at_occurrence (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin k ↪ I) (hk : k < Fintype.card I)
    (j : Occurrence p ((RecoveryComplementaryFactory.nativeSegments p α ha h₀ e).steps p))
    (hj : IsProgram p α ha h₀ e j) :
    ∃ t : ComplementaryTick p α h₀ k, occurrence p α ha h₀ e t = j ∧
      operation p j = Tick.label p (.inr t) ∧
      ∀ (K : Replacement p t) (ψ : R → ℂ) (b : FactoryOutputRecord R I p),
        SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup)
          (branchSlice p (branch p α ha h₀ e t K) ψ b) := by
  obtain ⟨t, rfl⟩ := RecoveryComplementaryProgramWait.occurrence_exists p α ha h₀ e j hj
  exact ⟨t, rfl, RecoveryComplementaryProgramWait.operation_occurrence p α ha h₀ e t,
    support p α ha h₀ e hk t⟩

end FTQCLean.AharonovBenOr.RecoveryComplementaryProgramActive
