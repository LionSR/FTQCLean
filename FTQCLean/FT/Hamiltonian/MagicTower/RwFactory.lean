/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.MagicTower.RwGadget
import FTQCLean.FT.Tower.Coherent.Distill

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

/-- Operators tensored with the identity send the zero vector to zero. -/
theorem foldl_liftM_zero {J Q Q₀ : Type} [Fintype Q] [DecidableEq Q] [Fintype Q₀]
    (g : J → Q₀ → Q) (K : J → Matrix (Q₀ → F2) (Q₀ → F2) ℂ) :
    ∀ js : List J, js.foldl (fun v j => liftM (g j) (K j) *ᵥ v) 0 = 0
  | [] => rfl
  | j :: js => by rw [List.foldl_cons, mulVec_zero, foldl_liftM_zero g K js]

/-- **A copy inside a nonzero branch of the copies reaches its record**: if the copies on
disjoint qubits send `v` to a nonzero vector and `v` is in `|T⟩` on the leaves of the copy `j`
outside `B j`, then `B j` can produce the record of the branch of the copy `j`. -/
theorem reach_of_foldl_ne_zero {J Q : Type} [Fintype Q] [DecidableEq Q] (F : Fac)
    (g : J → F.Q → Q) (hg : ∀ j, Function.Injective (g j))
    (hd : ∀ j j' a b, g j a = g j' b → j = j') (B : J → Finset F.Lv) (mj : J → F.L → Bool) :
    ∀ (js : List J), js.Nodup → ∀ v, ∀ j ∈ js, (∀ x, x ∉ B j → FacT v (g j (F.leaf x))) →
      js.foldl (fun v j => liftM (g j) (F.kraus (mj j)) *ᵥ v) v ≠ 0 →
        F.Reach (B j) (qrec (fun _ => false) 0 F.prog (mj j))
  | [], _, _, j, hj, _, _ => absurd hj List.not_mem_nil
  | j0 :: js, hn, v, j, hj, hv, hne => by
    rw [List.nodup_cons] at hn
    rw [List.foldl_cons] at hne
    rcases List.mem_cons.mp hj with rfl | hj
    · have h0 : liftM (g j) (F.kraus (mj j)) *ᵥ v ≠ 0 := fun h =>
        hne (by rw [h, foldl_liftM_zero])
      obtain ⟨σ, hσ⟩ := Function.ne_iff.mp h0
      refine ⟨fun u => v (Function.extend (g j) u σ), mj j,
        fun x hx => facT_slice (hg j) (hv x hx) σ, rfl, fun h => hσ ?_⟩
      rw [liftM_mulVec (hg j)]
      simpa [mulVec, dotProduct] using congrFun h (σ ∘ g j)
    · exact reach_of_foldl_ne_zero F g hg hd B mj js hn.2 _ j hj (fun x hx =>
        facT_liftM_of_ne (hg j0) (fun a e => hn.1 (hd j0 j a _ e ▸ hj)) _ (hv x hx)) hne

section Step

local notation "Q15" => {x : Fin 4 → ZMod 2 // x ≠ 0}

variable (F : Fac)

/-- The leaves of the copy `p` in a set of leaves of the next round. -/
def copyB (B : Finset (Q15 × F.Lv)) (p : Q15) : Finset F.Lv :=
  Finset.univ.filter fun x => (p, x) ∈ B

/-- A leaf of the copy `p` is in `copyB F B p` exactly when it is in `B`. -/
theorem mem_copyB {B : Finset (Q15 × F.Lv)} {p : Q15} {x : F.Lv} :
    x ∈ copyB F B p ↔ (p, x) ∈ B := by
  simp [copyB]

/-- **At most one copy is bad**: if `B` contains no malignant set of the next round, then
the leaves of `B` in every copy but one contain no malignant set of `F`. -/
theorem exists_good_copies (B : Finset (Q15 × F.Lv)) (hB : ∀ S ∈ stepMal F, ¬ S ⊆ B) :
    ∃ j, ∀ p, p ≠ j → ∀ S ∈ F.mal, ¬ S ⊆ copyB F B p := by
  have hsub : ∀ (p : Q15) (S : Finset F.Lv), S ⊆ copyB F B p → S.map (pe p) ⊆ B := by
    intro p S hS x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    exact (mem_copyB F).mp (hS hy)
  have hpair : ∀ p p' : Q15, idx p < idx p' → ∀ S ∈ F.mal, ∀ S' ∈ F.mal,
      S.map (pe p) ∪ S'.map (pe p') ∈ stepMal F := by
    intro p p' h S hS S' hS'
    refine Finset.mem_biUnion.mpr ⟨(p, p'), ?_, Finset.mem_image.mpr
      ⟨(S, S'), Finset.mem_product.mpr ⟨hS, hS'⟩, rfl⟩⟩
    simpa only [pairsQ, Finset.mem_filter, Finset.mem_univ, true_and] using h
  by_contra hc
  push Not at hc
  obtain ⟨p1, -, S1, hS1, h1⟩ := hc (ptE 0)
  obtain ⟨p2, hne, S2, hS2, h2⟩ := hc p1
  rcases lt_or_gt_of_ne (fun e => hne (idx_injective e)) with hlt | hlt
  · exact hB _ (hpair p2 p1 hlt S2 hS2 S1 hS1)
      (Finset.union_subset (hsub _ _ h2) (hsub _ _ h1))
  · exact hB _ (hpair p1 p2 hlt S1 hS1 S2 hS2)
      (Finset.union_subset (hsub _ _ h1) (hsub _ _ h2))

/-- The output of the copy `p` is the magic input `p` of the gadget. -/
theorem subQ_out (p : Q15) : subQ F p F.out = .mag p := ite_eq_left rfl

/-- **The branch of one more round**: the copies on their own qubits, then the gadget. -/
theorem step_kraus_mulVec (m : Q15 × F.L ⊕ DL → Bool) (ψ : (DQ (Q15 × F.Q) → F2) → ℂ) :
    F.step.kraus m *ᵥ ψ = kr 0 (fun d => qrec (fun _ => false) 0 (stepProg F) m (.inr d))
      (fun d => m (.inr d)) DistillCircuit.prog *ᵥ (List.finRange 15).foldl (fun v k =>
        liftM (subQ F (ptE k)) (F.kraus fun l => m (.inl (ptE k, l))) *ᵥ v) ψ := by
  set R := qrec (fun _ => false) 0 (stepProg F) m with hR
  have hblk : ∀ k : Fin 15, skprod (fun _ => false) (stepHad F) (stepPh F R) (stepDg F) 0
      (subProg F (ptE k)) m = liftM (subQ F (ptE k)) (F.kraus fun l => m (.inl (ptE k, l))) := by
    intro k
    have e1 : (stepPh F R ∘ fun l => (Sum.inl (ptE k, l) : Q15 × F.L ⊕ DL)) =
        F.ph (qrec (fun _ => false) 0 F.prog fun l => m (.inl (ptE k, l))) := by
      funext l
      simp only [Function.comp_apply, stepPh, Sum.elim_inl]
      refine congrArg (F.ph · l) ?_
      funext l'
      rw [hR, stepRec_inl]
    rw [subProg_eq, skprod_mapL (fun l => (Sum.inl (ptE k, l) : Q15 × F.L ⊕ DL)), e1, Fac.kraus,
      liftM_skprod]
    rfl
  have hg : skprod (fun _ => false) (stepHad F) (stepPh F R) (stepDg F) 0
      ((DistillCircuit.prog : List (DL × Op (DQ (Q15 × F.Q)))).map
        fun x => ((Sum.inr x.1 : Q15 × F.L ⊕ DL), x.2)) m =
      kr 0 (fun d => R (.inr d)) (fun d => m (.inr d)) DistillCircuit.prog := by
    rw [skprod_mapL Sum.inr]
    rfl
  change skprod (fun _ => false) (stepHad F) (stepPh F R) (stepDg F) 0 (stepProg F) m *ᵥ ψ = _
  rw [stepProg, skprod_append_mulVec, skprod_flatMap_mulVec, hg]
  simp only [hblk]

end Step

namespace Fac

/-- **One more round preserves the record-conditional correctness.** -/
theorem outputPair_step (F : Fac) (hF : F.OutputPair) : F.step.OutputPair := by
  intro B₁ B₂ h₁ h₂ m hm ψ hψ
  obtain ⟨j₁, hj₁⟩ := exists_good_copies F B₁ h₁
  obtain ⟨j₂, hj₂⟩ := exists_good_copies F B₂ h₂
  obtain ⟨ψ₀, m₀, hψ₀, hrec, hk⟩ := hm
  change qrec (fun _ => false) 0 (stepProg F) m₀ = qrec (fun _ => false) 0 (stepProg F) m
    at hrec
  have hinj : ∀ k : Fin 15, Function.Injective (subQ F (ptE k)) := fun k => subQ_injective F _
  have hdis : ∀ (k k' : Fin 15) a b, subQ F (ptE k) a = subQ F (ptE k') b → k = k' :=
    fun k k' a b e => ptE.injective (subQ_eq_imp F e)
  replace hk := (step_kraus_mulVec F m₀ ψ₀).symm.trans_ne hk
  generalize hw₀ : (List.finRange 15).foldl (fun v k =>
    liftM (subQ F (ptE k)) (F.kraus fun l => m₀ (.inl (ptE k, l))) *ᵥ v) ψ₀ = w₀ at hk
  -- the syndrome of the branch is that of one bad copy among the copies of `B₁`
  have hw₀T : ∀ p, p ≠ j₁ → FacT w₀ (.mag p) := by
    intro p hp
    rw [← hw₀]
    have := seq_facT F (fun k => subQ F (ptE k)) hinj hdis (fun k => copyB F B₁ (ptE k))
      (fun k l => m₀ (.inl (ptE k, l))) (List.finRange 15) (List.nodup_finRange 15) ψ₀
      (fun k _ x hx => hψ₀ (ptE k, x) fun h => hx ((mem_copyB F).mpr h))
      (ptE.symm p) (List.mem_finRange _) (by rw [Equiv.apply_symm_apply]; exact hj₁ p hp)
    rwa [Equiv.apply_symm_apply, subQ_out] at this
  have hsyn₀ := gadget_synR_of_ne_zero w₀ j₁ hw₀T _ _ (fun p => stepRec_meas F m₀ (mz_mem F p)) hk
  have hsyn : synR (fun d => m (.inr d)) = synR (fun d => m₀ (.inr d)) := by
    funext k
    simp only [synR]
    rw [← stepRec_meas F m (ms_mem F k), ← stepRec_meas F m₀ (ms_mem F k), hrec]
  -- every copy outside `j₁` and `j₂` is correct on its branch
  have hreach : ∀ p, F.Reach (copyB F B₁ p)
      (qrec (fun _ => false) 0 F.prog fun l => m (.inl (p, l))) := by
    intro p
    have hne : w₀ ≠ 0 := fun h => hk (by rw [h]; exact mulVec_zero _)
    rw [← hw₀] at hne
    have := reach_of_foldl_ne_zero F (fun k => subQ F (ptE k)) hinj hdis
      (fun k => copyB F B₁ (ptE k)) (fun k l => m₀ (.inl (ptE k, l))) (List.finRange 15)
      (List.nodup_finRange 15) ψ₀ (ptE.symm p) (List.mem_finRange _)
      (fun x hx => hψ₀ (ptE (ptE.symm p), x) fun h => hx ((mem_copyB F).mpr h)) hne
    rw [Equiv.apply_symm_apply] at this
    convert this using 1
    funext l
    rw [← stepRec_inl F m p l, ← stepRec_inl F m₀ p l, hrec]
  set w := (List.finRange 15).foldl (fun v k =>
    liftM (subQ F (ptE k)) (F.kraus fun l => m (.inl (ptE k, l))) *ᵥ v) ψ with hw
  have hwT : ∀ p, p ≠ j₁ → p ≠ j₂ → FacT w (.mag p) := by
    intro p hp₁ hp₂
    have := seq_facT_of F (fun k => subQ F (ptE k)) hinj hdis
      (fun k => copyB F B₁ (ptE k) ∪ copyB F B₂ (ptE k)) (fun k l => m (.inl (ptE k, l)))
      (List.finRange 15) (List.nodup_finRange 15) ψ
      (fun k _ x hx => hψ (ptE k, x) fun h =>
        hx (mem_union.mpr ((mem_union.mp h).imp (mem_copyB F).mpr (mem_copyB F).mpr)))
      (ptE.symm p) (List.mem_finRange _) (by
        rw [Equiv.apply_symm_apply]
        exact hF _ _ (hj₁ p hp₁) (hj₂ p hp₂) _ (hreach p))
    rwa [Equiv.apply_symm_apply, subQ_out] at this
  have := gadget_facT_two w j₁ j₂ hwT (fun d => qrec (fun _ => false) 0 (stepProg F) m (.inr d))
    (fun d => m (.inr d)) (fun p => stepRec_meas F m (mz_mem F p))
    (funext fun k => by simp only [synR]; rw [stepRec_meas F m (ms_mem F k)])
    (by rw [hsyn]; exact hsyn₀)
  rw [hw] at this
  exact (congrArg (FacT · (DQ.info 0)) (step_kraus_mulVec F m ψ)).mpr this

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
