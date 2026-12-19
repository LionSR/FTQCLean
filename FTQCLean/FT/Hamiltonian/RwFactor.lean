/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.RwCoarse
import FTQCLean.FT.Hamiltonian.RwFactory
import FTQCLean.FT.Hamiltonian.DistFactor

/-!
# The good slices factor through the consumer's law, without a common decoder

This file proves the factorization of the good part of every slice of the Hamiltonian model
(`QHam.exists_qlaw_factor_rw`) from the Gram form with operators on the *union* of the bad leaves
of two fault paths (`QHam.gram_coarse_rw`). The union of the bad leaves of two good paths may
contain a malignant set of a factory, so the factories need not output `|T⟩` on every branch.
Two facts replace this.

* A fault run vanishes at the logical records whose factory part the bad leaves of its own
  path cannot produce (`QHam.reach_of_runW_ne_zero`, from the support of the run).
* On the branches whose record the bad leaves of the first path can produce, the factories
  output `|T⟩` from inputs that are `|T⟩` off the union (`QDistill.facT_facState_of_reach`).

So for two good paths, either the Gram form vanishes on the records with the factory part of
the slice, or every term of the Gram form is the consumer's law times a constant.

## Main statements

* `QHam.reach_of_runW_ne_zero`: the factory records in the support of a run.
* `QHam.leaf_factor_pair`: leaf faults on the union do not change the consumer's law on the
  records that the first set can produce.
* `QHam.exists_qlaw_factor_rw`: the factorization of the slices.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Lemma 15.7 (p. 312); Sections 13.4-13.5 (distillation, malignant sets).
-/

open Matrix Finset

namespace QHam

open QCoh QIn CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit
  MTower MInj QFF DistillTower GateTeleportation

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out) (M : MagicIn A Rm)
  (F : Fac)

/-- **The factory records in the support of a leaf-faulty run**: if the fault run from perfect
raw magic states is nonzero at a configuration whose logical record has the factory part of
the slice `κ'`, then in every factory the bad leaves of the path can produce the record of
`κ'`. -/
theorem reach_of_runW_ne_zero (κ' : (compW A M F).C.L → Bool) (n : ℕ)
    {Φ : Finset (jlevelW (compMagic A M F) n).B.L}
    (hΦ : jbadToW (compMagic A M F) n Φ ⊆ leafW A M F)
    {N : (jlevelW (compMagic A M F) n).B.L → Bool →
      Matrix ((jlevelW (compMagic A M F) n).B.Q → F2)
        ((jlevelW (compMagic A M F) n).B.Q → F2) ℂ}
    (hN : N ∈ Frames ((lvn A M F n).slice κ') Φ)
    (p : Cfg (jlevelW (compMagic A M F) n).B.L (jlevelW (compMagic A M F) n).B.Q)
    (hp : runW A M F n N tT p ≠ 0)
    (hκ : fac A M F (readQ ((lvn A M F n).slice κ') p) = fac A M F κ') (r : Rm) :
    F.Reach (univ.filter fun x => (r, x) ∈ leafBad A M F n Φ)
      fun l => fac A M F κ' (.inr (r, l)) := by
  obtain ⟨P, hP, m, hm, hne⟩ := exists_leaf_of_runW_ne_zero A M F κ' n hΦ hN tT p hp
  obtain ⟨mw, mf, mc, rfl⟩ : ∃ (mw : Rm × F.Lv → Bool) (mf : Rm × F.L → Bool)
      (mc : A.C.L → Bool), m = Sum.elim mw (Sum.elim mf mc) :=
    ⟨fun y => m (.inl y), fun rl => m (.inr (.inl rl)), fun j => m (.inr (.inr j)), by
      funext l
      rcases l with y | rl | j <;> rfl⟩
  set ψ := isoM (leafQ A M F) *ᵥ (pmat P.1 P.2 *ᵥ tT)
  change lv0Kraus A M F κ' (Sum.elim mw (Sum.elim mf mc)) *ᵥ ψ ≠ 0 at hne
  rw [lv0Kraus_elim_mulVec] at hne
  have hmw : mw = 0 := by
    by_contra h
    exact hne (ite_eq_right h)
  rw [ite_eq_left hmw] at hne
  have hrec : ∀ r l, fac A M F κ' (.inr (r, l)) =
      qrec (fun _ => false) 0 F.prog (fun l => mf (r, l)) l := by
    intro r l
    rw [← hκ]
    change readQ ((lvn A M F n).slice κ') p (.inr (.inl (r, l))) = _
    rw [← hm]
    change qrec (wBasis A M F) 0 (wProg A M F) (Sum.elim mw (Sum.elim mf mc))
      (.inr (.inl (r, l))) = _
    rw [qrec_lv0_elim]
    rfl
  rw [comp_branch_slice A M F (κ' ∘ Sum.inr) (Sum.elim mf mc) (fun ⟨r, l⟩ =>
    (hrec r l).trans (compRec_inl A M F (Sum.elim mf mc) r l).symm) ψ] at hne
  have hfs : facState A M F mf ψ ≠ 0 := fun h => hne (by
    change _ *ᵥ facState A M F mf ψ = 0
    rw [h, mulVec_zero])
  have hloc : IsLocalMat (leafBad A M F n Φ) (pmat P.1 P.2) :=
    isLocalMat_pmat (mem_supF.mpr fun x hx => (hP x hx).1)
      (mem_supF.mpr fun x hx => (hP x hx).2)
  have := reach_of_foldl_ne_zero F (fun k => gr A M F ((eR (Rm := Rm)).symm k))
    (fun k => gr_injective A M F _)
    (fun k k' a b e => (eR (Rm := Rm)).symm.injective (gr_eq_imp A M F e))
    (fun k => univ.filter fun x => ((eR (Rm := Rm)).symm k, x) ∈ leafBad A M F n Φ)
    (fun k l => mf ((eR (Rm := Rm)).symm k, l)) (List.finRange _) (List.nodup_finRange _) ψ
    (eR r) (List.mem_finRange _) (fun x hx => ?_) hfs
  · rw [Equiv.symm_apply_apply] at this
    rw [show (fun l => fac A M F κ' (.inr (r, l))) = _ from funext (hrec r)]
    exact this
  · simp only [Equiv.symm_apply_apply, mem_filter, mem_univ, true_and] at hx ⊢
    exact facT_isoM (ι := leafQ A M F) (x := (r, x)) (leafQ_injective A M F)
      (facT_mulVec_tT hloc hx)

/-- **Leaf faults on the union of two sets do not change the consumer's law in a slice**, on
the records that the first set can produce. Let `S₁` and `S₂` be sets of raw magic qubits
without malignant set, `X` and `Y` operators on `S₁ ∪ S₂`, and suppose that in every factory
the leaves of `S₁` can produce the record of `κ'`. On the logical records with the factory part
of `κ'`, the ideal level-`0` effect in the slice `κ'`, between `X |T⟩^{⊗}` and `Y |T⟩^{⊗}`, is
the consumer's law under the flags of `κ'` times a constant. -/
theorem leaf_factor_pair (hF : F.OutputPair) (κ' : (compW A M F).C.L → Bool)
    {S₁ S₂ : Finset (Rm × F.Lv)} (hS₁ : NoMal F S₁) (hS₂ : NoMal F S₂)
    {X Y : Matrix (Rm × F.Lv → F2) (Rm × F.Lv → F2) ℂ}
    (hX : IsLocalMat (S₁ ∪ S₂) X) (hY : IsLocalMat (S₁ ∪ S₂) Y)
    (hR : ∀ r, F.Reach (univ.filter fun x => (r, x) ∈ S₁) fun l => fac A M F κ' (.inr (r, l))) :
    ∃ c : ℂ, ∀ κ, fac A M F κ = fac A M F κ' →
      star (X *ᵥ tT) ⬝ᵥ (gR A M F κ' κ *ᵥ (Y *ᵥ tT)) =
        c * (pA A M (cons A M F κ') (cons A M F κ) : ℂ) := by
  have hg : ∀ {Z : Matrix (Rm × F.Lv → F2) (Rm × F.Lv → F2) ℂ}, IsLocalMat (S₁ ∪ S₂) Z →
      ∀ mf, fac A M F κ' = facRec F mf →
        (∀ r, FacT (facState A M F mf (isoM (leafQ A M F) *ᵥ (Z *ᵥ tT))) (.inl (M.ι r))) ∧
          ∀ q, (∀ r, M.ι r ≠ q) →
            ZeroAt (facState A M F mf (isoM (leafQ A M F) *ᵥ (Z *ᵥ tT))) (.inl q) := by
    intro Z hZ mf hmf
    refine QDistill.facT_facState_of_reach A M F hF _ (fun r => univ.filter fun x => (r, x) ∈ S₁)
      (fun r => univ.filter fun x => (r, x) ∈ S₂)
      (fun r T hT hsub => hS₁ r T hT fun _ hv => (mem_filter.mp (hsub hv)).2)
      (fun r T hT hsub => hS₂ r T hT fun _ hv => (mem_filter.mp (hsub hv)).2)
      (fun r x hx => facT_isoM (ι := leafQ A M F) (x := (r, x)) (leafQ_injective A M F)
        (facT_mulVec_tT hZ fun h => hx ?_))
      (fun _ hq => zeroAt_isoM (leafQ_injective A M F) _ fun ⟨_, h⟩ => gr_ne_inl A M F hq h)
      mf fun r => ?_
    · rcases mem_union.mp h with h | h
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩)
    · rw [show qrec (fun _ => false) 0 F.prog (fun l => mf (r, l)) =
          fun l => fac A M F κ' (.inr (r, l)) from funext fun l => by rw [hmf]; rfl]
      exact hR r
  refine ⟨∑ mf, if fac A M F κ' = facRec F mf then ∑ y : Rm × F.Q → F2,
      star (facState A M F mf (isoM (leafQ A M F) *ᵥ (X *ᵥ tT)) (Sum.elim 0 y) /
        ∏ _r : Rm, magicStateT 0) *
      (facState A M F mf (isoM (leafQ A M F) *ᵥ (Y *ᵥ tT)) (Sum.elim 0 y) /
        ∏ _r : Rm, magicStateT 0) else 0, fun κ hκ => ?_⟩
  refine (dot_gR_eq_sum A M F κ' κ _ _).trans ?_
  rw [MagicRealize.sum_sumArrow, sum_eq_single 0,
    MagicRealize.sum_sumArrow, sum_mul]
  · refine sum_congr rfl fun mf _ => ?_
    by_cases hmf : fac A M F κ' = facRec F mf
    · rw [ite_eq_left hmf, pA_eq_sum, mul_sum]
      refine sum_congr rfl fun mc _ => ?_
      have hrec : qrec (wBasis A M F) 0 (wProg A M F) (Sum.elim 0 (Sum.elim mf mc)) = κ ↔
          qrec A.C.basis 0 A.C.prog mc = cons A M F κ := by
        rw [qrec_lv0_elim]
        constructor
        · intro h
          rw [← h]
          rfl
        · intro h
          funext l
          rcases l with y | rl | j
          · exact (congrFun (hκ.trans hmf) (.inl y)).symm
          · exact (congrFun (hκ.trans hmf) (.inr rl)).symm
          · exact congrFun h j
      have hk : ∀ v, lv0Kraus A M F κ' (Sum.elim 0 (Sum.elim mf mc)) *ᵥ v =
          liftM Sum.inl (consKf A (cons A M F κ') mc) *ᵥ facState A M F mf v := fun v => by
        rw [lv0Kraus_elim_mulVec, ite_eq_left rfl]
        exact comp_branch_slice A M F (κ' ∘ Sum.inr) (Sum.elim mf mc)
          (fun ⟨r, l⟩ => (congrFun hmf (.inr (r, l))).trans
            (compRec_inl A M F (Sum.elim mf mc) r l).symm) v
      by_cases hc : qrec A.C.basis 0 A.C.prog mc = cons A M F κ
      · rw [ite_eq_left (hrec.mpr hc), ite_eq_left hc, hk, hk,
          dot_liftM_inl A M _ (hg hX mf hmf).1 (hg hX mf hmf).2 (hg hY mf hmf).1
            (hg hY mf hmf).2, mul_comm]
      · rw [ite_eq_right (mt hrec.mp hc), ite_eq_right hc, mul_zero]
    · rw [ite_eq_right hmf, zero_mul]
      refine sum_eq_zero fun mc _ => ite_eq_right fun h => hmf ?_
      have h' : Sum.elim (fun _ => false) (Sum.elim (fun rl => facRec F mf (.inr rl))
          (qrec A.C.basis 0 A.C.prog mc)) = κ := (qrec_lv0_elim A M F 0 mf mc).symm.trans h
      refine hκ.symm.trans ?_
      rw [← h']
      funext s
      rcases s with y | rl <;> rfl
  · intro mw _ hmw
    refine sum_eq_zero fun m _ => ?_
    simp only [lv0Kraus_elim_mulVec, ite_eq_right hmw, star_zero, zero_dotProduct, ite_self]
  · simp

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Lemma 15.7 for the factories: the good slices factor through the consumer's law.** Let
the factories be record-conditionally correct. For a Hamiltonian model with feed-forward of the
level `n` and a bath state `h₀`, consider the good part of every slice `κ'`, started from
perfect `|T⟩` states. On the logical records with the factory part of `κ'`, its decoded law is
the consumer's law under the flags of `κ'` times a weight. -/
theorem exists_qlaw_factor_rw (hF : F.OutputPair) (n : ℕ) {k : ℕ}
    (Mh : FFHamModel (lvn A M F n) H k) (h₀ : H) (κ' : (compW A M F).C.L → Bool) :
    ∃ a : ℝ, ∀ κ, fac A M F κ = fac A M F κ' →
      qlaw Mh (goodW A M F n) (vec 0 (isoM (jlevelW (compMagic A M F) n).ι *ᵥ tT) h₀) κ' κ =
        pA A M (cons A M F κ') (cons A M F κ) * a := by
  classical
  set D := (lvn A M F n).slice κ'
  set φ := isoM (jlevelW (compMagic A M F) n).ι *ᵥ tT
  let S : Set (Cfg D.L D.Q → ℂ) := {ξ | ∃ Ω, goodW A M F n Ω ∧ ∃ N ∈ Frames D Ω,
    ξ = QRead.runF (QRead.cfgOf φ) D.prog N}
  have hv : (∑ Ω with goodW A M F n Ω, (Mh.slice κ').W Ω) (vec 0 φ h₀) ∈
      Submodule.span ℂ {w | ∃ ξ ∈ S, ∃ h : H, w = tensV ξ h} := by
    rw [_root_.sum_apply]
    refine Submodule.sum_mem _ fun Ω hΩ => Submodule.span_mono ?_
      (HamModel.W_mem_runSpanF (Mh.slice κ') Ω φ h₀)
    rintro w ⟨ξ, ⟨N, hN, rfl⟩, h, rfl⟩
    exact ⟨_, ⟨Ω, (mem_filter.mp hΩ).2, N, hN, rfl⟩, h, rfl⟩
  have hS : ∀ ξ ∈ S, ∀ ξ' ∈ S, ∃ c : ℂ, ∀ κ ∈ {κ | fac A M F κ = fac A M F κ'},
      gramQ (readQ D) ξ ξ' κ = c * (pA A M (cons A M F κ') (cons A M F κ) : ℂ) := by
    rintro ξ ⟨Ω, hΩ, N, hN, rfl⟩ ξ' ⟨Ω', hΩ', N', hN', rfl⟩
    by_cases hR : ∀ r, F.Reach (univ.filter fun x => (r, x) ∈ leafBad A M F n Ω)
        fun l => fac A M F κ' (.inr (r, l))
    · obtain ⟨m, X, Y, hX, hY, hg⟩ := gram_coarse_rw A M F κ' n
        (jbadToW_subset_leafW A M F hΩ) (jbadToW_subset_leafW A M F hΩ') hN hN'
      choose c hc using fun i => leaf_factor_pair A M F hF κ' (noMal_leafBad A M F hΩ)
        (noMal_leafBad A M F hΩ') (hX i) (hY i) hR
      refine ⟨∑ i, c i, fun κ hκ => ?_⟩
      rw [sum_mul]
      exact (hg tT tT κ).trans (sum_congr rfl fun i _ => hc i κ hκ)
    · refine ⟨0, fun κ hκ => ?_⟩
      rw [zero_mul]
      unfold gramQ
      refine sum_eq_zero fun p hp => ?_
      have h0 : QRead.runF (QRead.cfgOf φ) D.prog N p = 0 := by
        by_contra hne
        exact hR fun r => reach_of_runW_ne_zero A M F κ' n (jbadToW_subset_leafW A M F hΩ) hN
          p hne (by rw [(mem_filter.mp hp).2]; exact hκ) r
      rw [h0, star_zero, zero_mul]
  obtain ⟨a, ha⟩ := factor_of_gram_on (readQ D) {κ | fac A M F κ = fac A M F κ'} hS hv
  exact ⟨a, fun κ hκ => (ha κ hκ).trans (mul_comm _ _)⟩

end QHam
