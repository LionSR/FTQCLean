/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Hamiltonian.RwGadget
import FTQCLean.FT.Tower.CoherentDistill

/-!
# Record-conditional correctness of the distillation factories

A factory outputs `|T⟩` on every branch when its bad leaves contain no malignant set
(`DistillTower.Fac.output`). For two fault paths of the Hamiltonian model the bad leaves of the
two paths appear together in the cross terms, and their union may contain a malignant set. This
file states what remains true: on a branch whose record the bad leaves of *one* path can
produce, the factory outputs `|T⟩` from every input that is `|T⟩` off the bad leaves of *both*
paths, when neither set contains a malignant set.

## Main definitions

* `DistillTower.Fac.Reach`: the records that a set of bad leaves can produce.
* `DistillTower.Fac.OutputPair`: the record-conditional correctness of a factory.

## Main statements

* `DistillTower.Fac.outputPair_depth`: the factories of `r` rounds are correct in this sense.
* `QDistill.facT_facState_of_reach`: the same for the factories of the composite circuit.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 13.4 (distillation of `|T⟩`), Section 13.5 (malignant sets), Section 15.8.3,
Lemma 15.7 (p. 312).
-/

open Matrix Finset

namespace DistillTower

open CSSTower HTower STower ATower MTower MagicTwirl GateTeleportation DistillCircuit DistillCorrect

namespace Fac

/-- **The records that the bad leaves `B` can produce**: `ρ` is the record of a branch that has
nonzero amplitude on some input in `|T⟩` on every leaf outside `B`. -/
def Reach (F : Fac) (B : Finset F.Lv) (ρ : F.L → Bool) : Prop :=
  ∃ (ψ : (F.Q → F2) → ℂ) (m : F.L → Bool), (∀ x, x ∉ B → FacT ψ (F.leaf x)) ∧
    qrec (fun _ => false) 0 F.prog m = ρ ∧ F.kraus m *ᵥ ψ ≠ 0

/-- **Record-conditional correctness of a factory**: let `B₁` and `B₂` contain no malignant
set. On a branch whose record `B₁` can produce, the factory outputs `|T⟩` from every input in
`|T⟩` on the leaves outside `B₁ ∪ B₂`. -/
def OutputPair (F : Fac) : Prop :=
  ∀ B₁ B₂ : Finset F.Lv, (∀ S ∈ F.mal, ¬ S ⊆ B₁) → (∀ S ∈ F.mal, ¬ S ⊆ B₂) →
    ∀ m : F.L → Bool, F.Reach B₁ (qrec (fun _ => false) 0 F.prog m) →
      ∀ ψ : (F.Q → F2) → ℂ, (∀ x, x ∉ B₁ ∪ B₂ → FacT ψ (F.leaf x)) →
        FacT (F.kraus m *ᵥ ψ) F.out

/-- Without distillation the only leaf is malignant, so both sets of bad leaves are empty. -/
theorem outputPair_leaf0 : leaf0.OutputPair := by
  intro B₁ B₂ h₁ h₂ m _ ψ hψ
  refine leaf0.output (B₁ ∪ B₂) (fun S hS hsub => ?_) ψ hψ m
  have h := hsub (show () ∈ S by rw [Finset.mem_singleton.mp hS]; exact mem_singleton_self _)
  rcases mem_union.mp h with h | h
  · exact h₁ {()} (mem_singleton_self _) (singleton_subset_iff.mpr h)
  · exact h₂ {()} (mem_singleton_self _) (singleton_subset_iff.mpr h)

-- SKEL unit=g15.rw_factory size=L route=copies by hF (Reach by slicing), then the two gadget lemmas
/-- **One more round preserves the record-conditional correctness.** -/
theorem outputPair_step (F : Fac) (hF : F.OutputPair) : F.step.OutputPair := by
  sorry

/-- **The factories of `r` rounds of distillation are record-conditionally correct.** -/
theorem outputPair_depth : ∀ r, (depth r).OutputPair
  | 0 => outputPair_leaf0
  | r + 1 => outputPair_step _ (outputPair_depth r)

end Fac

end DistillTower

namespace QDistill

open CSSTower HTower STower ATower MTower MagicTwirl GateTeleportation DistillCircuit DistillTower

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out)
  (M : MInj.MagicIn A Rm) (F : Fac)

-- SKEL unit=g15.rw_factory size=M route=as goodIn_of, with a two-set version of seq_facT
/-- **The factories of the composite on a branch that one set of bad leaves can produce**: let
`B₁ r` and `B₂ r` contain no malignant set of the factory of the magic qubit `r`, and let the
input be in `|T⟩` on the leaves outside `B₁ r ∪ B₂ r` and in `|0⟩` on the other qubits of the
consumer. On a branch whose record in every factory `B₁ r` can produce, the magic qubits of
the consumer are in `|T⟩` and its other qubits in `|0⟩`. -/
theorem facT_facState_of_reach (hF : F.OutputPair) (ψ : (A.C.Q ⊕ (Rm × F.Q) → F2) → ℂ)
    (B₁ B₂ : Rm → Finset F.Lv) (hB₁ : ∀ r, ∀ S ∈ F.mal, ¬ S ⊆ B₁ r)
    (hB₂ : ∀ r, ∀ S ∈ F.mal, ¬ S ⊆ B₂ r)
    (hψ : ∀ r x, x ∉ B₁ r ∪ B₂ r → FacT ψ (leafQ A M F (r, x)))
    (hz : ∀ q, (∀ r, M.ι r ≠ q) → ZeroAt ψ (.inl q)) (mf : Rm × F.L → Bool)
    (hm : ∀ r, F.Reach (B₁ r) (qrec (fun _ => false) 0 F.prog fun l => mf (r, l))) :
    (∀ r, FacT (facState A M F mf ψ) (.inl (M.ι r))) ∧
      ∀ q, (∀ r, M.ι r ≠ q) → ZeroAt (facState A M F mf ψ) (.inl q) := by
  sorry

end QDistill
