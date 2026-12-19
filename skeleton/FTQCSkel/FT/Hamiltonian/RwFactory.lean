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

end Fac

/-- **Copies of a factory on disjoint qubits, with a given correctness of each copy**: if the
copy `j` outputs `|T⟩` from every input in `|T⟩` on its leaves outside `B j`, then it does so
after all the copies. -/
theorem seq_facT_of {J Q : Type} [Fintype Q] [DecidableEq Q] (F : Fac) (g : J → F.Q → Q)
    (hg : ∀ j, Function.Injective (g j)) (hd : ∀ j j' a b, g j a = g j' b → j = j')
    (B : J → Finset F.Lv) (mj : J → F.L → Bool) :
    ∀ (js : List J), js.Nodup → ∀ v, (∀ j ∈ js, ∀ x, x ∉ B j → FacT v (g j (F.leaf x))) →
      ∀ j ∈ js, (∀ u : (F.Q → F2) → ℂ, (∀ x, x ∉ B j → FacT u (F.leaf x)) →
          FacT (F.kraus (mj j) *ᵥ u) F.out) →
        FacT (js.foldl (fun v j => liftM (g j) (F.kraus (mj j)) *ᵥ v) v) (g j F.out)
  | [], _, _, _, j, hj, _ => absurd hj List.not_mem_nil
  | j0 :: js, hn, v, hv, j, hj, hgood => by
    rw [List.nodup_cons] at hn
    rw [List.foldl_cons]
    have hv1 : ∀ j' ∈ js, ∀ x, x ∉ B j' →
        FacT (liftM (g j0) (F.kraus (mj j0)) *ᵥ v) (g j' (F.leaf x)) := by
      intro j' hj' x hx
      refine facT_liftM_of_ne (hg j0) (fun a e => ?_) _ (hv j' (List.mem_cons_of_mem _ hj') x hx)
      exact hn.1 (hd j0 j' a _ e ▸ hj')
    rcases List.mem_cons.mp hj with rfl | hj
    · refine foldl_facT_of_ne g hg (fun j => F.kraus (mj j)) js (fun j' hj' a e => ?_) _ ?_
      · exact hn.1 (hd j' j a _ e ▸ hj')
      · exact facT_liftM_out (hg j) F.out _ v fun σ =>
          hgood _ fun x hx => facT_slice (hg j) (hv j List.mem_cons_self x hx) σ
    · exact seq_facT_of F g hg hd B mj js hn.2 _ hv1 j hj hgood

namespace Fac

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
  refine ⟨fun r => ?_, fun q hq => ?_⟩
  · have := seq_facT_of F (fun k => gr A M F ((eR (Rm := Rm)).symm k))
      (fun k => gr_injective A M F _)
      (fun k k' a b e => (eR (Rm := Rm)).symm.injective (gr_eq_imp A M F e))
      (fun k => B₁ ((eR (Rm := Rm)).symm k) ∪ B₂ ((eR (Rm := Rm)).symm k))
      (fun k l => mf ((eR (Rm := Rm)).symm k, l)) (List.finRange _) (List.nodup_finRange _) ψ
      (fun k _ x hx => hψ _ x hx) (eR r) (List.mem_finRange _)
      (fun u hu => hF _ _ (hB₁ _) (hB₂ _) _ (hm _) u hu)
    rw [Equiv.symm_apply_apply, gr_out] at this
    exact this
  · exact foldl_zeroAt _ (fun k => gr_injective A M F _) _ _
      (fun k _ a => gr_ne_inl A M F hq) ψ (hz q hq)

end QDistill
