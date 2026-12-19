/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.DistFactor
import FTQCLean.FT.Hamiltonian.RwFactor
import FTQCLean.FT.Hamiltonian.DistThreshold
import FTQCLean.FT.Hamiltonian.RwThreshold
import FTQCSkel.FT.LateMagic.RwCoarse
import FTQCSkel.FT.LateMagic.Glue

/-!
# The threshold of the Hamiltonian model on the composite along a schedule

Lemma 15.6 and Lemma 15.7 for distillation factories (Gottesman, Section 15.4) and the
statistical-distance form of Theorem 15.5 at every number of rounds and every level, for the
tower `LateMagic.jlevelW` of the composite listed along a schedule: the statements of
`QHam.exists_qlaw_factor_rw`, `QHam.exists_bad_le` and `QHam.exists_statDist_distillW_le_rw`.
The ideal law is that of the consumer on perfect magic states; the size of the level `0` is the
number of locations of the composite along its schedule, waiting steps included.
-/

open Matrix Finset

namespace LateMagic

open Matrix Finset
open QCoh QIn CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit MTower MInj QFF DistillTower GateTeleportation
open scoped ComplexOrder
open QCoh QIn CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit MTower MInj QFF DistillTower CDist MagicRealize MagicTwirl GateTeleportation CompilingMultiQubit CompilingBudget SolovayKitaev CompilingEmbedded
open QHam MInj

universe u

section

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out) (M : MInj.MagicIn A Rm)
  (F : Fac) (Ts : Sched (DistillTower.compW A M F))

/-- **The good fault paths of the level `n`**: no malignant set of the composite (a location other
than an input wait, or a malignant set of leaves of a factory) lies in the level-`0` bad set. -/
def goodW (n : ℕ) (Ω : Finset (lvn A M F Ts n).B.L) : Prop :=
  ¬ ∃ S ∈ malSet A M F, S ⊆ jbadToW (compMagic A M F Ts) n Ω

end

section

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out) (M : MInj.MagicIn A Rm)
  (F : Fac) (Ts : Sched (DistillTower.compW A M F))

noncomputable instance (n : ℕ) : DecidablePred (goodW A M F Ts n) := Classical.decPred _

end

section

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out) (M : MInj.MagicIn A Rm)
  (F : Fac) (Ts : Sched (DistillTower.compW A M F))

/-- The level-`0` bad set of a good fault path consists of leaves. -/
theorem jbadToW_subset_leafW {n : ℕ} {Ω : Finset (lvn A M F Ts n).B.L}
    (hΩ : goodW A M F Ts n Ω) : jbadToW (compMagic A M F Ts) n Ω ⊆ leafW A M F := by
  intro l hl
  rcases l with x | l
  · exact mem_image_of_mem _ (mem_univ x)
  · exact absurd ⟨{Sum.inr l}, mem_union_left _ (mem_image_of_mem _ (mem_univ l)),
      singleton_subset_iff.mpr hl⟩ hΩ

end

section

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out) (M : MInj.MagicIn A Rm)
  (F : Fac) (Ts : Sched (DistillTower.compW A M F))

/-- The bad leaves of a good fault path contain no malignant set of a factory. -/
theorem noMal_leafBad {n : ℕ} {Ω : Finset (lvn A M F Ts n).B.L}
    (hΩ : goodW A M F Ts n Ω) : NoMal F (leafBad A M F Ts n Ω) := by
  classical
  intro r T hT hall
  refine hΩ ⟨_, mem_union_right _ (mem_biUnion.mpr ⟨r, mem_univ _, mem_image_of_mem _ hT⟩), ?_⟩
  intro y hy
  obtain ⟨v, hv, rfl⟩ := mem_map.mp hy
  exact (mem_filter.mp (hall v hv)).2

end

section

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out) (M : MInj.MagicIn A Rm)
  (F : Fac) (Ts : Sched (DistillTower.compW A M F))

/-- The pulled-back effect `gR` is the effect of the slice between the placed raw states. -/
theorem dot_gR (κ' κ : (compW A M F Ts).C.L → Bool) (u w : (Rm × F.Lv → F2) → ℂ) :
    star u ⬝ᵥ (gR A M F Ts κ' κ *ᵥ w) = star (isoM (leafQ A M F) *ᵥ u) ⬝ᵥ
      (gE ((lv0 A M F Ts).slice κ') κ *ᵥ (isoM (leafQ A M F) *ᵥ w)) := by
  rw [gR, ← mulVec_mulVec, ← mulVec_mulVec, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
  rfl

end

section

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out) (M : MInj.MagicIn A Rm)
  (F : Fac) (Ts : Sched (DistillTower.compW A M F))

/-- **The ideal effects on the raw register do not depend on the schedule.** -/
theorem gR_eq (κ' κ : (compW A M F Ts).C.L → Bool) :
    gR A M F Ts κ' κ = QHam.gR A M F κ' κ := by
  unfold gR QHam.gR
  rw [show gE ((lv0 A M F Ts).slice κ') κ = gE ((QHam.lv0 A M F).slice κ') κ from
    gE_resort ((QHam.lv0 A M F).slice κ') Ts.t Ts.sched κ]
  rfl

/-- **The pulled-back effect as a sum over the branches of the level `0`**:
`⟨u, gR κ' κ w⟩ = ∑_{m ↦ κ} ⟨K_m u, K_m w⟩`, the raw states placed on the leaves. -/
theorem dot_gR_eq_sum (κ' : (compW A M F Ts).C.L → Bool)
    (κ : (Rm × F.Lv) ⊕ (comp A M F).C.L → Bool) (u w : (Rm × F.Lv → F2) → ℂ) :
    star u ⬝ᵥ (gR A M F Ts κ' κ *ᵥ w) = ∑ m : (Rm × F.Lv) ⊕ ((Rm × F.L) ⊕ A.C.L) → Bool,
      if qrec (wBasis A M F) 0 (wProg A M F) m = κ then
        star (lv0Kraus A M F κ' m *ᵥ (isoM (leafQ A M F) *ᵥ u)) ⬝ᵥ
          (lv0Kraus A M F κ' m *ᵥ (isoM (leafQ A M F) *ᵥ w)) else 0 := by
  refine (congrArg (fun G => star u ⬝ᵥ (G *ᵥ w)) (gR_eq A M F Ts κ' κ)).trans ?_
  exact QHam.dot_gR_eq_sum A M F κ' κ u w

end

section

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out) (M : MInj.MagicIn A Rm)
  (F : Fac) (Ts : Sched (DistillTower.compW A M F))

/-- **The factory records in the support of a leaf-faulty run**: if the fault run from perfect
raw magic states is nonzero at a configuration whose logical record has the factory part of
the slice `κ'`, then in every factory the bad leaves of the path can produce the record of
`κ'`. -/
theorem reach_of_runW_ne_zero (κ' : (compW A M F Ts).C.L → Bool) (n : ℕ)
    {Φ : Finset (jlevelW (compMagic A M F Ts) n).B.L}
    (hΦ : jbadToW (compMagic A M F Ts) n Φ ⊆ leafW A M F)
    {N : (jlevelW (compMagic A M F Ts) n).B.L → Bool →
      Matrix ((jlevelW (compMagic A M F Ts) n).B.Q → F2)
        ((jlevelW (compMagic A M F Ts) n).B.Q → F2) ℂ}
    (hN : N ∈ Frames ((lvn A M F Ts n).slice κ') Φ)
    (p : Cfg (jlevelW (compMagic A M F Ts) n).B.L (jlevelW (compMagic A M F Ts) n).B.Q)
    (hp : runW A M F Ts n N tT p ≠ 0)
    (hκ : fac A M F (readQ ((lvn A M F Ts n).slice κ') p) = fac A M F κ') (r : Rm) :
    F.Reach (univ.filter fun x => (r, x) ∈ leafBad A M F Ts n Φ)
      fun l => fac A M F κ' (.inr (r, l)) := by
  obtain ⟨P, hP, m, hm, hne⟩ := exists_leaf_of_runW_ne_zero A M F Ts κ' n hΦ hN tT p hp
  obtain ⟨mw, mf, mc, rfl⟩ : ∃ (mw : Rm × F.Lv → Bool) (mf : Rm × F.L → Bool)
      (mc : A.C.L → Bool), m = Sum.elim mw (Sum.elim mf mc) :=
    ⟨fun y => m (.inl y), fun rl => m (.inr (.inl rl)), fun j => m (.inr (.inr j)), by
      funext l
      rcases l with y | rl | j <;> rfl⟩
  set ψ := isoM (leafQ A M F) *ᵥ (pmat P.1 P.2 *ᵥ tT)
  have hk := krausOf_resort ((QHam.lv0 A M F).slice κ') Ts.t Ts.sched 0
    (Sum.elim mw (Sum.elim mf mc))
  replace hne : ((QHam.lv0 A M F).slice κ').krausOf 0 (Sum.elim mw (Sum.elim mf mc)) *ᵥ ψ ≠ 0 :=
    fun h => hne ((congrArg (· *ᵥ ψ) hk).trans h)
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
    change readQ ((lvn A M F Ts n).slice κ') p (.inr (.inl (r, l))) = _
    rw [← hm]
    refine (congrFun (qrecord_resort ((QHam.lv0 A M F).slice κ') Ts.t 0 _) _).trans ?_
    change qrec (wBasis A M F) 0 (wProg A M F) (Sum.elim mw (Sum.elim mf mc))
      (.inr (.inl (r, l))) = _
    rw [qrec_lv0_elim]
    rfl
  rw [comp_branch_slice A M F (κ' ∘ Sum.inr) (Sum.elim mf mc) (fun ⟨r, l⟩ =>
    (hrec r l).trans (compRec_inl A M F (Sum.elim mf mc) r l).symm) ψ] at hne
  have hfs : facState A M F mf ψ ≠ 0 := fun h => hne (by
    change _ *ᵥ facState A M F mf ψ = 0
    rw [h, mulVec_zero])
  have hloc : IsLocalMat (leafBad A M F Ts n Φ) (pmat P.1 P.2) :=
    isLocalMat_pmat (mem_supF.mpr fun x hx => (hP x hx).1)
      (mem_supF.mpr fun x hx => (hP x hx).2)
  have := reach_of_foldl_ne_zero F (fun k => gr A M F ((eR (Rm := Rm)).symm k))
    (fun k => gr_injective A M F _)
    (fun k k' a b e => (eR (Rm := Rm)).symm.injective (gr_eq_imp A M F e))
    (fun k => univ.filter fun x => ((eR (Rm := Rm)).symm k, x) ∈ leafBad A M F Ts n Φ)
    (fun k l => mf ((eR (Rm := Rm)).symm k, l)) (List.finRange _) (List.nodup_finRange _) ψ
    (eR r) (List.mem_finRange _) (fun x hx => ?_) hfs
  · rw [Equiv.symm_apply_apply] at this
    rw [show (fun l => fac A M F κ' (.inr (r, l))) = _ from funext (hrec r)]
    exact this
  · simp only [Equiv.symm_apply_apply, mem_filter, mem_univ, true_and] at hx ⊢
    exact facT_isoM (ι := leafQ A M F) (x := (r, x)) (leafQ_injective A M F)
      (facT_mulVec_tT hloc hx)

end

section

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out) (M : MInj.MagicIn A Rm)
  (F : Fac) (Ts : Sched (DistillTower.compW A M F))

/-- **Leaf faults on the union of two sets do not change the consumer's law in a slice**, on
the records that the first set can produce. Let `S₁` and `S₂` be sets of raw magic qubits
without malignant set, `X` and `Y` operators on `S₁ ∪ S₂`, and suppose that in every factory
the leaves of `S₁` can produce the record of `κ'`. On the logical records with the factory part
of `κ'`, the ideal level-`0` effect in the slice `κ'`, between `X |T⟩^{⊗}` and `Y |T⟩^{⊗}`, is
the consumer's law under the flags of `κ'` times a constant. -/
theorem leaf_factor_pair (hF : F.OutputPair) (κ' : (compW A M F Ts).C.L → Bool)
    {S₁ S₂ : Finset (Rm × F.Lv)} (hS₁ : NoMal F S₁) (hS₂ : NoMal F S₂)
    {X Y : Matrix (Rm × F.Lv → F2) (Rm × F.Lv → F2) ℂ}
    (hX : IsLocalMat (S₁ ∪ S₂) X) (hY : IsLocalMat (S₁ ∪ S₂) Y)
    (hR : ∀ r, F.Reach (univ.filter fun x => (r, x) ∈ S₁) fun l => fac A M F κ' (.inr (r, l))) :
    ∃ c : ℂ, ∀ κ, fac A M F κ = fac A M F κ' →
      star (X *ᵥ tT) ⬝ᵥ (gR A M F Ts κ' κ *ᵥ (Y *ᵥ tT)) =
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
  refine (dot_gR_eq_sum A M F Ts κ' κ _ _).trans ?_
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

end

section

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out) (M : MInj.MagicIn A Rm)
  (F : Fac) (Ts : Sched (DistillTower.compW A M F))
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Lemma 15.7 for the factories: the good slices factor through the consumer's law.** Let
the factories be record-conditionally correct. For a Hamiltonian model with feed-forward of the
level `n` and a bath state `h₀`, consider the good part of every slice `κ'`, started from
perfect `|T⟩` states. On the logical records with the factory part of `κ'`, its decoded law is
the consumer's law under the flags of `κ'` times a weight. -/
theorem exists_qlaw_factor_rw (hF : F.OutputPair) (n : ℕ) {k : ℕ}
    (Mh : FFHamModel (lvn A M F Ts n) H k) (h₀ : H) (κ' : (compW A M F Ts).C.L → Bool) :
    ∃ a : ℝ, ∀ κ, fac A M F κ = fac A M F κ' →
      qlaw Mh (goodW A M F Ts n) (vec 0 (isoM (jlevelW (compMagic A M F Ts) n).ι *ᵥ tT) h₀) κ' κ =
        pA A M (cons A M F κ') (cons A M F κ) * a := by
  classical
  set D := (lvn A M F Ts n).slice κ'
  set φ := isoM (jlevelW (compMagic A M F Ts) n).ι *ᵥ tT
  let S : Set (Cfg D.L D.Q → ℂ) := {ξ | ∃ Ω, goodW A M F Ts n Ω ∧ ∃ N ∈ Frames D Ω,
    ξ = QRead.runF (QRead.cfgOf φ) D.prog N}
  have hv : (∑ Ω with goodW A M F Ts n Ω, (Mh.slice κ').W Ω) (vec 0 φ h₀) ∈
      Submodule.span ℂ {w | ∃ ξ ∈ S, ∃ h : H, w = tensV ξ h} := by
    rw [_root_.sum_apply]
    refine Submodule.sum_mem _ fun Ω hΩ => Submodule.span_mono ?_
      (HamModel.W_mem_runSpanF (Mh.slice κ') Ω φ h₀)
    rintro w ⟨ξ, ⟨N, hN, rfl⟩, h, rfl⟩
    exact ⟨_, ⟨Ω, (mem_filter.mp hΩ).2, N, hN, rfl⟩, h, rfl⟩
  have hS : ∀ ξ ∈ S, ∀ ξ' ∈ S, ∃ c : ℂ, ∀ κ ∈ {κ | fac A M F κ = fac A M F κ'},
      gramQ (readQ D) ξ ξ' κ = c * (pA A M (cons A M F κ') (cons A M F κ) : ℂ) := by
    rintro ξ ⟨Ω, hΩ, N, hN, rfl⟩ ξ' ⟨Ω', hΩ', N', hN', rfl⟩
    by_cases hR : ∀ r, F.Reach (univ.filter fun x => (r, x) ∈ leafBad A M F Ts n Ω)
        fun l => fac A M F κ' (.inr (r, l))
    · obtain ⟨m, X, Y, hX, hY, hg⟩ := gram_coarse_rw A M F Ts κ' n
        (jbadToW_subset_leafW A M F Ts hΩ) (jbadToW_subset_leafW A M F Ts hΩ') hN hN'
      choose c hc using fun i => leaf_factor_pair A M F Ts hF κ' (noMal_leafBad A M F Ts hΩ)
        (noMal_leafBad A M F Ts hΩ') (hX i) (hY i) hR
      refine ⟨∑ i, c i, fun κ hκ => ?_⟩
      rw [sum_mul]
      exact (hg tT tT κ).trans (sum_congr rfl fun i _ => hc i κ hκ)
    · refine ⟨0, fun κ hκ => ?_⟩
      rw [zero_mul]
      unfold gramQ
      refine sum_eq_zero fun p hp => ?_
      have h0 : QRead.runF (QRead.cfgOf φ) D.prog N p = 0 := by
        by_contra hne
        exact hR fun r => reach_of_runW_ne_zero A M F Ts κ' n (jbadToW_subset_leafW A M F Ts hΩ) hN
          p hne (by rw [(mem_filter.mp hp).2]; exact hκ) r
      rw [h0, star_zero, zero_mul]
  obtain ⟨a, ha⟩ := factor_of_gram_on (readQ D) {κ | fac A M F κ = fac A M F κ'} hS hv
  exact ⟨a, fun κ hκ => (ha κ hκ).trans (mul_comm _ _)⟩

end

section


/-- **The bad part of the model and of its read models** (Lemma 15.6 with the distillation
bound). There are constants `a, b ≥ 1` with the following property. Take a model with
feed-forward of the level `n` of the scheduled tower of the composite circuit. Assume:
* its coupling terms have norm at most `η`;
* there are at most two of them at every location;
* `2 a η ≤ 1` and `N₀ (2 a η) ^ (2 ^ n) ≤ 1`.
Then the sum of its fault-path operators on the fault paths that are not good has norm at most
`(1 + c) ^ N (1 + malCost r ω) ^ K - 1`, with `c` and `ω` as in
`QHam.exists_wrongProbFF_distillW_le`. The same bound holds for every model obtained by reading
the record through a causal map. -/
theorem exists_bad_le : ∃ a b : ℝ, 1 ≤ a ∧ 1 ≤ b ∧
    ∀ {Out : Type} {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      {Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out) (M : MInj.MagicIn A Rm) (r n : ℕ)
      (Ts : Sched (DistillTower.compW A M (Fac.depth r)))
      {k : ℕ} (Mh : FFHamModel (lvn A M (Fac.depth r) Ts n) H k) {η : ℝ},
      (∀ i, ∀ s ∈ Set.Icc (0 : ℝ) Mh.steps, ‖Mh.hSB i s‖ ≤ η) →
      (∀ l, locCount Mh.cloc Mh.steps (some l) ≤ 2) → 2 * η ≤ 1 → a * (2 * η) ≤ 1 →
      (Fintype.card (jlevelW (compMagic A M (Fac.depth r) Ts) 0).B.L : ℝ) *
        (a * (2 * η)) ^ 2 ^ n ≤ 1 →
      (‖∑ Ω with ¬ goodW A M (Fac.depth r) Ts n Ω, Mh.W Ω‖ ≤
          (1 + (Fintype.card (jlevelW (compMagic A M (Fac.depth r) Ts) 0).B.L : ℝ) *
                (a * (2 * η)) ^ 2 ^ n) ^ Fintype.card (comp A M (Fac.depth r)).C.L *
              (1 + malCost r (b * (4 * η +
                (Fintype.card (jlevelW (compMagic A M (Fac.depth r) Ts) 0).B.L : ℝ) *
                  (a * (2 * η)) ^ 2 ^ n))) ^ Fintype.card Rm - 1) ∧
      ∀ (g : ((compW A M (Fac.depth r) Ts).C.L → Bool) → (compW A M (Fac.depth r) Ts).C.L → Bool)
        (hc : IsCausalMap (compW A M (Fac.depth r) Ts) g),
        ‖∑ Ω with ¬ goodW A M (Fac.depth r) Ts n Ω, (Mh.withCtrl g hc).W Ω‖ ≤
          (1 + (Fintype.card (jlevelW (compMagic A M (Fac.depth r) Ts) 0).B.L : ℝ) *
                (a * (2 * η)) ^ 2 ^ n) ^ Fintype.card (comp A M (Fac.depth r)).C.L *
              (1 + malCost r (b * (4 * η +
                (Fintype.card (jlevelW (compMagic A M (Fac.depth r) Ts) 0).B.L : ℝ) *
                  (a * (2 * η)) ^ 2 ^ n))) ^ Fintype.card Rm - 1 := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_rates_jpushW.{u}
  refine ⟨a, b, ha, hb, ?_⟩
  intro Out H _ _ _ Rm _ _ A M r n Ts k Mh η hη hm h2η ha2 hN
  set N₀ : ℝ := (Fintype.card (jlevelW (compMagic A M (Fac.depth r) Ts) 0).B.L : ℝ)
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη 0 0 ⟨le_rfl, Nat.cast_nonneg _⟩)
  have h2η0 : 0 ≤ 2 * η := by positivity
  have hg : IGood (compW A M (Fac.depth r) Ts) (lvn A M (Fac.depth r) Ts n) :=
    (jgood_levelW _ n).igood isDensity_sigmaT
  have key : ∀ Wt : Finset (lvn A M (Fac.depth r) Ts n).B.L →
      CoherentTower.Op (Cfg (lvn A M (Fac.depth r) Ts n).B.L (lvn A M (Fac.depth r) Ts n).B.Q) H,
      IsLocallyBounded Wt (fun l => locCount Mh.cloc Mh.steps (some l) * η) →
      ‖∑ Ω with ¬ goodW A M (Fac.depth r) Ts n Ω, Wt Ω‖ ≤
        (1 + N₀ * (a * (2 * η)) ^ 2 ^ n) ^ Fintype.card (comp A M (Fac.depth r)).C.L *
          (1 + malCost r (b * (4 * η + N₀ * (a * (2 * η)) ^ 2 ^ n))) ^ Fintype.card Rm -
            1 := by
    intro Wt hWt
    have hW : IsLocallyBounded Wt
        (rate2 (jlevelW (compMagic A M (Fac.depth r) Ts) n) (2 * η) (2 * η)) := by
      refine isLocallyBounded_of_le hWt (fun l => by positivity) fun l => ?_
      have e : rate2 (jlevelW (compMagic A M (Fac.depth r) Ts) n) (2 * η) (2 * η) l = 2 * η := by
        unfold rate2; split_ifs <;> rfl
      rw [e]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm l) hη0
    have hP := hab (compMagic A M (Fac.depth r) Ts) n Wt h2η0 h2η0 h2η ha2 hN hW
    have hc : 0 ≤ N₀ * (a * (2 * η)) ^ 2 ^ n := by positivity
    have hω : 0 ≤ b * (2 * η + 2 * η + N₀ * (a * (2 * η)) ^ 2 ^ n) := by positivity
    have hB := norm_sum_malSet_le A M r Ts hc hω hP
    have e : 2 * η + 2 * η + N₀ * (a * (2 * η)) ^ 2 ^ n =
        4 * η + N₀ * (a * (2 * η)) ^ 2 ^ n := by ring
    rw [e] at hB
    refine (congrArg norm ?_).trans_le hB
    let dec : DecidablePred fun Φ : Finset (compW A M (Fac.depth r) Ts).C.L =>
        ∃ S ∈ malSet A M (Fac.depth r), S ⊆ Φ := fun Φ => inferInstance
    refine Eq.trans ?_ (@sum_jpushW _ _ _ _ _ _ _ (compMagic A M (Fac.depth r) Ts) n Wt
      (fun Φ : Finset (compW A M (Fac.depth r) Ts).C.L => ∃ S ∈ malSet A M (Fac.depth r), S ⊆ Φ)
      dec).symm
    exact sum_congr (@filter_congr _ (fun Ω => ¬ goodW A M (Fac.depth r) Ts n Ω)
      (fun Φ => ∃ S ∈ malSet A M (Fac.depth r), S ⊆ jbadToW (compMagic A M (Fac.depth r) Ts) n Φ) _
      (fun Φ => dec (jbadToW (compMagic A M (Fac.depth r) Ts) n Φ)) _ fun Ω _ => not_not)
      fun _ _ => rfl
  exact ⟨key Mh.W (Mh.isLocallyBounded_W hg hη), fun g hc =>
    key _ ((Mh.withCtrl g hc).isLocallyBounded_W (igood_withCtrl hg hc) hη)⟩

end

section


/-- **The Hamiltonian model on the scheduled tower with distillation factories, with the
statistical distance, at every number of rounds and every level.** There are constants
`a, b ≥ 1` with the following property. Take a circuit `A` consuming magic states, each fed by a
factory of `r` rounds, and a model with feed-forward of the level `n` of its scheduled tower,
under the hypotheses of `QHam.exists_bad_le`. Start from perfect raw magic states and a
normalized bath state. Then the distribution of the outcomes is within statistical distance
`e (2 + 2 e)` of the law of `A` on perfect magic states, where
`e = (1 + c) ^ N (1 + malCost r ω) ^ K - 1`. -/
theorem exists_statDist_distillW_le_rw : ∃ a b : ℝ, 1 ≤ a ∧ 1 ≤ b ∧
    ∀ {Out : Type} [Fintype Out] [DecidableEq Out] {H : Type u} [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] {Rm : Type} [Fintype Rm] [DecidableEq Rm]
      (A : FCircuit Out) (M : MInj.MagicIn A Rm) (r n : ℕ)
      (Ts : Sched (DistillTower.compW A M (Fac.depth r))) {k : ℕ}
      (Mh : FFHamModel ((jlevelW (compMagic A M (Fac.depth r) Ts) n).toI sigmaT) H k) {η : ℝ},
      (∀ i, ∀ s ∈ Set.Icc (0 : ℝ) Mh.steps, ‖Mh.hSB i s‖ ≤ η) →
      (∀ l, locCount Mh.cloc Mh.steps (some l) ≤ 2) → 2 * η ≤ 1 → a * (2 * η) ≤ 1 →
      (Fintype.card (jlevelW (compMagic A M (Fac.depth r) Ts) 0).B.L : ℝ) *
        (a * (2 * η)) ^ 2 ^ n ≤ 1 →
      ∀ h₀ : H, ‖h₀‖ = 1 →
        statDist (outDistQ (fun p => (compW A M (Fac.depth r) Ts).C.readout
            (((jlevelW (compMagic A M (Fac.depth r) Ts) n).toI sigmaT).dec
              (regRec (jlevelW (compMagic A M (Fac.depth r) Ts) n).B.prog p.1)))
            (Mh.evolution
              (vec 0 (isoM (jlevelW (compMagic A M (Fac.depth r) Ts) n).ι *ᵥ tT) h₀)))
          (A.adaptLaw (embed M.ι sigmaT)) ≤
          ((1 + (Fintype.card (jlevelW (compMagic A M (Fac.depth r) Ts) 0).B.L : ℝ) *
                (a * (2 * η)) ^ 2 ^ n) ^ Fintype.card (comp A M (Fac.depth r)).C.L *
              (1 + malCost r (b * (4 * η +
                (Fintype.card (jlevelW (compMagic A M (Fac.depth r) Ts) 0).B.L : ℝ) *
                  (a * (2 * η)) ^ 2 ^ n))) ^ Fintype.card Rm - 1) *
            (2 + 2 * ((1 + (Fintype.card (jlevelW (compMagic A M (Fac.depth r) Ts) 0).B.L : ℝ) *
                (a * (2 * η)) ^ 2 ^ n) ^ Fintype.card (comp A M (Fac.depth r)).C.L *
              (1 + malCost r (b * (4 * η +
                (Fintype.card (jlevelW (compMagic A M (Fac.depth r) Ts) 0).B.L : ℝ) *
                  (a * (2 * η)) ^ 2 ^ n))) ^ Fintype.card Rm - 1)) := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_bad_le.{u}
  refine ⟨a, b, ha, hb, ?_⟩
  intro Out _ _ H _ _ _ Rm _ _ A M r n Ts k Mh η hη hm h2η ha2 hN h₀ hh₀
  obtain ⟨hB, hBF⟩ := hab A M r n Ts Mh hη hm h2η ha2 hN
  have hg : IGood (compW A M (Fac.depth r) Ts) (lvn A M (Fac.depth r) Ts n) :=
    (jgood_levelW _ n).igood isDensity_sigmaT
  have hΨ : ‖(vec 0 (isoM (jlevelW (compMagic A M (Fac.depth r) Ts) n).ι *ᵥ tT) h₀ :
      StateSp (Cfg (lvn A M (Fac.depth r) Ts n).B.L (lvn A M (Fac.depth r) Ts n).B.Q) H)‖ = 1 := by
    have h1 := QRead.norm_vec_zero (L := (lvn A M (Fac.depth r) Ts n).B.L)
      (isoM (jlevelW (compMagic A M (Fac.depth r) Ts) n).ι *ᵥ tT) h₀
    have h2 : ∑ y, ‖(isoM (jlevelW (compMagic A M (Fac.depth r) Ts) n).ι *ᵥ tT) y‖ ^ 2 = 1 := by
      have h3 := (isDensity_embed (jgood_levelW (compMagic A M (Fac.depth r) Ts) n).inj
        isDensity_sigmaT).trace_eq
      rw [sigmaT, embed_vecMulVec, Matrix.trace_vecMulVec] at h3
      rw [← re_dotProduct_star', h3, Complex.one_re]
    rw [h2, one_mul, hh₀] at h1
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp h1
  exact statDist_le_of_qlaw hg Mh (goodW A M (Fac.depth r) Ts n) hΨ hB
    (fun f => hBF _ (isCausalMap_freeze _ _ _ _ f))
    (fun κ' => exists_qlaw_factor_rw A M (Fac.depth r) Ts (Fac.outputPair_depth r) n Mh h₀ κ')

end

end LateMagic
