/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.MagicTower.MalBound
import FTQCLean.FT.Hamiltonian.MagicTower.RwCoarse
import FTQCLean.FT.Hamiltonian.MagicTower.RwFactory
import FTQCLean.FT.Hamiltonian.Universal.Family

/-!
# The good fault runs factor through the consumer's law, without a common decoder

This file proves that the Gram form of two good fault runs of a record factors through the law of
the consumer of the magic states (`QHam.gram_pair_rw`), from the Gram form with operators on the
*union* of the bad leaves of two fault paths (`QHam.SMagic.gram_coarse_rw`). The union of the bad
leaves of two good paths may contain a malignant set of a factory, so the factories need not output
`|T⟩` on every branch. Two facts replace this.

* A fault run vanishes at the logical records whose factory part the bad leaves of its own
  path cannot produce (`QHam.reach_of_runW_ne_zero`, from the support of the run).
* On the branches whose record the bad leaves of the first path can produce, the factories
  output `|T⟩` from inputs that are `|T⟩` off the union (`QDistill.facT_facState_of_reach`).

So for two good paths, either the Gram form vanishes on the records with the factory part of
the slice, or every term of the Gram form is the consumer's law times a constant. The result holds
for the locations of the composite circuit in any order that gives the same branch operators
(`QHam.Listing`); then `QHam.exists_qlawW_factor` gives the factorization of the laws of the
records for every family of fault-path operators.

## Main statements

* `QHam.reach_of_runW_ne_zero`: the factory records in the support of a run.
* `QHam.leaf_factor_pair`: leaf faults on the union do not change the consumer's law on the
  records that the first set can produce.
* `QHam.gram_pair_rw`: the Gram form of two good fault runs.
* `QHam.exists_statDist_of_isFFFaultFamily`: the statistical distance of the outcome distribution
  of a locally bounded family of fault-path operators from the law of the consumer on perfect magic
  states, at every number of rounds and every level.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Lemma 15.7 (p. 312); Sections 13.4-13.5 (distillation, malignant sets).
-/

open Matrix Finset

namespace QHam

open QCoh QIn CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit
  MTower MInj QFF DistillTower GateTeleportation

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out) (M : MagicIn A Rm)
  (F : Fac)

/-- **The factory records in the support of a leaf Pauli**: if a branch of the level `0` of the
slice `κ'` whose record has the factory part of `κ'` is nonzero on a Pauli operator on the raw
magic qubits of `S` applied to perfect raw magic states, then in every factory the leaves of `S`
can produce the record of `κ'`. -/
theorem reach_of_lv0Kraus_ne_zero (κ' : (compW A M F).C.L → Bool) {S : Finset (Rm × F.Lv)}
    {P : Fr (Rm × F.Lv)} (hP : ∀ x, x ∉ S → P.1 x = 0 ∧ P.2 x = 0)
    {m : (Rm × F.Lv) ⊕ ((Rm × F.L) ⊕ A.C.L) → Bool}
    (hm : fac A M F (qrec (wBasis A M F) 0 (wProg A M F) m) = fac A M F κ')
    (hne : lv0Kraus A M F κ' m *ᵥ (isoM (leafQ A M F) *ᵥ (pmat P.1 P.2 *ᵥ tT)) ≠ 0) (r : Rm) :
    F.Reach (univ.filter fun x => (r, x) ∈ S) fun l => fac A M F κ' (.inr (r, l)) := by
  obtain ⟨mw, mf, mc, rfl⟩ : ∃ (mw : Rm × F.Lv → Bool) (mf : Rm × F.L → Bool)
      (mc : A.C.L → Bool), m = Sum.elim mw (Sum.elim mf mc) :=
    ⟨fun y => m (.inl y), fun rl => m (.inr (.inl rl)), fun j => m (.inr (.inr j)), by
      funext l
      rcases l with y | rl | j <;> rfl⟩
  set ψ := isoM (leafQ A M F) *ᵥ (pmat P.1 P.2 *ᵥ tT)
  rw [lv0Kraus_elim_mulVec] at hne
  have hmw : mw = 0 := by
    by_contra h
    exact hne (ite_eq_right h)
  rw [ite_eq_left hmw] at hne
  have hrec : ∀ r l, fac A M F κ' (.inr (r, l)) =
      qrec (fun _ => false) 0 F.prog (fun l => mf (r, l)) l := by
    intro r l
    refine (congrFun hm.symm (.inr (r, l))).trans ?_
    change qrec (wBasis A M F) 0 (wProg A M F) (Sum.elim mw (Sum.elim mf mc))
      (.inr (.inl (r, l))) = _
    rw [qrec_lv0_elim]
    rfl
  rw [comp_branch_slice A M F (κ' ∘ Sum.inr) (Sum.elim mf mc) (fun ⟨r, l⟩ =>
    (hrec r l).trans (compRec_inl A M F (Sum.elim mf mc) r l).symm) ψ] at hne
  have hfs : facState A M F mf ψ ≠ 0 := fun h => hne (by
    change _ *ᵥ facState A M F mf ψ = 0
    rw [h, mulVec_zero])
  have hloc : IsLocalMat S (pmat P.1 P.2) :=
    isLocalMat_pmat (mem_supF.mpr fun x hx => (hP x hx).1)
      (mem_supF.mpr fun x hx => (hP x hx).2)
  have := reach_of_foldl_ne_zero F (fun k => gr A M F ((eR (Rm := Rm)).symm k))
    (fun k => gr_injective A M F _)
    (fun k k' a b e => (eR (Rm := Rm)).symm.injective (gr_eq_imp A M F e))
    (fun k => univ.filter fun x => ((eR (Rm := Rm)).symm k, x) ∈ S)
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

/-! ### The good fault paths of a tower on the composite circuit -/

section Good

variable {A M F} {Λ : Listing (compW A M F)} {𝓜 : Type}
  [SMagic 𝓜 (relist (compW A M F) Λ) (Rm × F.Lv)]

variable {S : 𝓜} (hS : IsLeafReg A M F S)

include hS

/-- The level-`0` bad set of a good fault path consists of leaves. -/
theorem jbadToW_subset_leaves {n : ℕ} {Ω : Finset (jlevelW S n).B.L}
    (hΩ : goodW A M F S n Ω) : jbadToW S n Ω ⊆ SMagic.leaves S := by
  intro l hl
  rcases l with x | l
  · exact mem_image.mpr ⟨x, mem_univ x, congrFun hS.wl x⟩
  · exact absurd ⟨{Sum.inr l}, mem_union_left _ (mem_image_of_mem _ (mem_univ l)),
      singleton_subset_iff.mpr hl⟩ hΩ

/-- The bad leaves of a good fault path contain no malignant set of a factory. -/
theorem noMal_leafBad {n : ℕ} {Ω : Finset (jlevelW S n).B.L} (hΩ : goodW A M F S n Ω) :
    NoMal F (SMagic.leafBad S n Ω) := by
  classical
  intro r T hT hall
  refine hΩ ⟨_, mem_union_right _ (mem_biUnion.mpr ⟨r, mem_univ _, mem_image_of_mem _ hT⟩), ?_⟩
  intro y hy
  obtain ⟨v, hv, rfl⟩ := mem_map.mp hy
  exact Eq.mp (congrArg (· ∈ jbadToW S n Ω) (congrFun hS.wl (r, v))) (mem_filter.mp (hall v hv)).2

/-- **The factory records in the support of a leaf-faulty run**: if the fault run of a good fault
path from perfect raw magic states is nonzero at a configuration whose logical record has the
factory part of the slice `κ'`, then in every factory the bad leaves of the path can produce the
record of `κ'`. -/
theorem reach_of_runW_ne_zero (κ' : (compW A M F).C.L → Bool) (n : ℕ)
    {Ω : Finset (jlevelW S n).B.L} (hΩ : goodW A M F S n Ω)
    {N : (jlevelW S n).B.L → Bool →
      Matrix ((jlevelW S n).B.Q → F2) ((jlevelW S n).B.Q → F2) ℂ}
    (hN : N ∈ Frames ((SMagic.lvn S n).slice κ') Ω)
    (p : Cfg (jlevelW S n).B.L (jlevelW S n).B.Q) (hp : SMagic.runW S n N tT p ≠ 0)
    (hκ : fac A M F (readQ ((SMagic.lvn S n).slice κ') p) = fac A M F κ') (r : Rm) :
    F.Reach (univ.filter fun x => (r, x) ∈ SMagic.leafBad S n Ω)
      fun l => fac A M F κ' (.inr (r, l)) := by
  obtain ⟨P, hP, m, hm, hne⟩ :=
    SMagic.exists_leaf_of_runW_ne_zero (A := relist (compW A M F) Λ) S κ' n
      (jbadToW_subset_leaves hS hΩ) hN tT p hp
  have hr : ((SMagic.lv0 S).slice κ').qrecord 0 m = qrec (wBasis A M F) 0 (wProg A M F) m :=
    Λ.qrec_eq 0 m
  have hk : ((SMagic.lv0 S).slice κ').krausOf 0 m = lv0Kraus A M F κ' m := Λ.skprod_eq _ _ 0 m
  have hι : (jlev0 S).ι = leafQ A M F := hS.ι
  refine reach_of_lv0Kraus_ne_zero A M F κ' hP
    ((congrArg (fac A M F) (hr.symm.trans hm)).trans hκ) (fun h => hne ?_) r
  rw [hk, hι]
  exact h

/-- **The ideal effects on the raw magic states do not depend on the order of the locations.** -/
theorem gR_relist (κ' κ : (relist (compW A M F) Λ).C.L → Bool) :
    SMagic.gR S κ' κ = gR A M F κ' κ := by
  have hE : gE ((SMagic.lv0 S).slice κ') κ = gE ((lv0 A M F).slice κ') κ := by
    unfold gE
    refine sum_congr rfl fun m _ => ?_
    have hr : ((SMagic.lv0 S).slice κ').qrecord 0 m = ((lv0 A M F).slice κ').qrecord 0 m :=
      Λ.qrec_eq 0 m
    have hk : ((SMagic.lv0 S).slice κ').krausOf 0 m = ((lv0 A M F).slice κ').krausOf 0 m :=
      Λ.skprod_eq _ _ 0 m
    rw [hr, hk]
    rfl
  have hι : (jlev0 S).ι = (jlev0 (compMagic A M F)).ι := hS.ι
  unfold gR SMagic.gR
  rw [hE, hι]
  rfl

/-- **The Gram form of two good fault runs of the level `n`** (Lemma 15.7 for the factories).
Let the factories be record-conditionally correct. For two fault runs of the slice `κ'` of the
level `n` from perfect `|T⟩` states, on good fault paths, the Gram form on the logical records
with the factory part of `κ'` is the consumer's law under the flags of `κ'` times a constant. -/
theorem gram_pair_rw (hF : F.OutputPair) (n : ℕ) :
    GramFactors (SMagic.lvn S n) (isoM (jlevelW S n).ι *ᵥ tT) (goodW A M F S n) := by
  classical
  intro κ' Ω Ω' hΩ hΩ' N N' hN hN'
  by_cases hR : ∀ r, F.Reach (univ.filter fun x => (r, x) ∈ SMagic.leafBad S n Ω)
      fun l => fac A M F κ' (.inr (r, l))
  · obtain ⟨m, X, Y, hX, hY, hg⟩ := SMagic.gram_coarse_rw (A := relist (compW A M F) Λ) S κ' n
      (jbadToW_subset_leaves hS hΩ) (jbadToW_subset_leaves hS hΩ') hN hN'
    choose c hc using fun i => leaf_factor_pair A M F hF κ' (noMal_leafBad hS hΩ)
      (noMal_leafBad hS hΩ') (hX i) (hY i) hR
    refine ⟨∑ i, c i, fun κ hκ => ?_⟩
    rw [sum_mul]
    refine (hg tT tT κ).trans (sum_congr rfl fun i _ => ?_)
    rw [gR_relist hS κ' κ]
    exact hc i κ hκ
  · refine ⟨0, fun κ hκ => ?_⟩
    rw [zero_mul]
    unfold gramQ
    refine sum_eq_zero fun p hp => ?_
    have h0 : SMagic.runW S n N tT p = 0 := by
      by_contra hne
      exact hR fun r => reach_of_runW_ne_zero hS κ' n hΩ hN p hne
        (by rw [(mem_filter.mp hp).2]; exact hκ) r
    exact (congrArg (fun z : ℂ => star z * _) h0).trans (by rw [star_zero, zero_mul])

end Good

universe u

/-- **The outcome distribution of a family of fault-path operators, at every number of rounds and
every level** (Theorem 15.5 in the form given by Lemma 15.7). There are constants `a, b ≥ 1` with
the following property. Take a circuit `A` consuming magic states, each fed by a factory of `r`
rounds, the composite circuit with its locations in any order (`QHam.Listing`), a magic register
`S` consisting of its leaves, and a locally bounded family of fault-path operators with the rate
`p` of the level `n` of the scheduled tower, from perfect raw magic states, with `p ≤ 1`, `a p ≤ 1`
and `N₀ (a p) ^ (2 ^ n) ≤ 1`. If the total operators with feed-forward have normalized values at an
initial state `h₀` of the bath with `‖h₀‖ ≤ 1`, then the outcome distribution is within statistical
distance `e (2 + 2 e)` of the law of `A` on perfect magic states, `e` the bound `QHam.malBound` on
the bad fault paths. -/
theorem exists_statDist_of_isFFFaultFamily : ∃ a b : ℝ, 1 ≤ a ∧ 1 ≤ b ∧
    ∀ {Out Rm : Type} [Fintype Out] [DecidableEq Out] [Fintype Rm] [DecidableEq Rm]
      {A : FCircuit Out} {M : MagicIn A Rm} {r : ℕ} {Λ : Listing (compW A M (Fac.depth r))}
      {𝓜 : Type} [SMagic 𝓜 (relist (compW A M (Fac.depth r)) Λ) (Rm × (Fac.depth r).Lv)] {S : 𝓜},
      IsLeafReg A M (Fac.depth r) S → ∀ (n : ℕ) {H₀ : Type u} [NormedAddCommGroup H₀]
        [NormedSpace ℂ H₀] {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
        {W : ((compW A M (Fac.depth r)).C.L → Bool) → Finset (SMagic.lvn S n).B.L →
          H₀ →L[ℂ] StateSp (Cfg (SMagic.lvn S n).B.L (SMagic.lvn S n).B.Q) H} {p : ℝ},
        IsFFFaultFamily (SMagic.lvn S n) (isoM (jlevelW S n).ι *ᵥ tT) W (fun _ => p) →
        0 ≤ p → p ≤ 1 → a * p ≤ 1 →
        (Fintype.card (jlevelW S 0).B.L : ℝ) * (a * p) ^ 2 ^ n ≤ 1 →
        ∀ h₀ : H₀, ‖h₀‖ ≤ 1 →
          (∀ g, IsCausalMap (relist (compW A M (Fac.depth r)) Λ) g →
            ‖(∑ Φ, ffFam (SMagic.lvn S n) g W Φ) h₀‖ = 1) →
          ∀ e : ℝ, e = malBound a b (Fintype.card (jlevelW S 0).B.L)
              (Fintype.card (comp A M (Fac.depth r)).C.L) (Fintype.card Rm) r n p →
            statDist (outDistQ (fun q => (compW A M (Fac.depth r)).C.readout
                ((SMagic.lvn S n).dec (regRec (SMagic.lvn S n).B.prog q.1)))
                ((∑ Φ, ffFam (SMagic.lvn S n) id W Φ) h₀))
              (A.adaptLaw (embed M.ι sigmaT)) ≤ e * (2 + 2 * e) := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_sum_not_goodW_le.{u}
  refine ⟨a, b, ha, hb, ?_⟩
  intro Out Rm _ _ _ _ A M r Λ 𝓜 _ S hS n H₀ _ _ H _ _ W p hW hp hp1 hap hN h₀ h1 hn e he
  have hg : IGood _ (SMagic.lvn S n) := (SMagic.jgood_levelW S n).igood isDensity_sigmaT
  exact statDist_ffFam_le hg hW (hd := Classical.decPred _)
    (gram_pair_rw hS (Fac.outputPair_depth r) n) h1 hn fun g hc =>
      (hab hS n hp hp1 hap hN (hW.bound g hc)).trans_eq he.symm

end QHam
