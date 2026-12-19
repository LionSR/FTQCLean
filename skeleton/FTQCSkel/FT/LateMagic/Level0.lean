/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.RwSupport
import FTQCLean.FT.Hamiltonian.DistGramLeaf
import FTQCSkel.FT.LateMagic.Coarse

/-!
# The branches of the level `0` of the composite along a schedule

The Kraus operators and records of the branches of the level `0` with faults at the input waits
only, and the support of a leaf-faulty run (Gottesman, Lemma 14.5 for one run; Section 13.3):
the statements of `QHam.krausOf_lv0_mulVec`, `QHam.qrecord_lv0`,
`QHam.exists_leaf_of_runW_ne_zero` and `QHam.gram_ideal_zero`. The level `0` lists the
composite along its schedule; its branch operators are those of the composite with the input
waits first (`LateMagic.krausOf_resort`).
-/

open Matrix Finset

namespace LateMagic

open Matrix Finset
open QCoh QIn CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit MTower MInj QFF DistillTower
open scoped ComplexOrder
open QHam MInj


section

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out) (M : MInj.MagicIn A Rm)
  (F : Fac) (Ts : Sched (DistillTower.compW A M F))

/-- **The branches of the level `0` with faults at the input waits only**: the Kraus operator of
a branch is that of the composite on its own outcomes, after the faulty input waits on theirs. -/
theorem krausOf_lv0_mulVec (κ' : (Rm × F.Lv) ⊕ (comp A M F).C.L → Bool)
    {E : (Rm × F.Lv) ⊕ (comp A M F).C.L → Fault} (hE : ∀ l, E (.inr l) = 0)
    (m : (Rm × F.Lv) ⊕ (comp A M F).C.L → Bool) (y : ((comp A M F).C.Q → F2) → ℂ) :
    ((lv0 A M F Ts).slice κ').krausOf E m *ᵥ y =
      skprod (comp A M F).C.basis ((comp A M F).had (κ' ∘ Sum.inr))
        ((comp A M F).ph (κ' ∘ Sum.inr)) (comp A M F).C.dg 0 (comp A M F).C.prog
          (m ∘ Sum.inr) *ᵥ
        (skprod (fun _ => false) (fun _ => false) (fun _ => false) (fun _ => false)
          (fun y => E (.inl y)) (waitList A M F) (m ∘ Sum.inl) *ᵥ y) :=
  (congrArg (· *ᵥ y) (krausOf_resort ((QHam.lv0 A M F).slice κ') Ts.t Ts.sched E m)).trans
    (QHam.krausOf_lv0_mulVec A M F κ' hE m y)

end

section

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out) (M : MInj.MagicIn A Rm)
  (F : Fac) (Ts : Sched (DistillTower.compW A M F))

/-- **A branch of the level `0` with an outcome `1` at an input wait vanishes.** -/
theorem krausOf_lv0_mulVec_of_ne (κ' : (Rm × F.Lv) ⊕ (comp A M F).C.L → Bool)
    {E : (Rm × F.Lv) ⊕ (comp A M F).C.L → Fault} (hE : ∀ l, E (.inr l) = 0)
    (m : (Rm × F.Lv) ⊕ (comp A M F).C.L → Bool) (hm : ¬ ∀ r, m (.inl r) = false)
    (y : ((comp A M F).C.Q → F2) → ℂ) : ((lv0 A M F Ts).slice κ').krausOf E m *ᵥ y = 0 := by
  rw [krausOf_lv0_mulVec A M F Ts κ' hE,
    waits_skprod_ne A M F E (m ∘ Sum.inl) fun h => hm fun r => congrFun h r, zero_mulVec,
    mulVec_zero]
  rfl

end

section

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out) (M : MInj.MagicIn A Rm)
  (F : Fac) (Ts : Sched (DistillTower.compW A M F))

/-- **A branch of the level `0` with outcomes `0` at the input waits** is the composite on its
own outcomes after the Pauli errors of the input waits. -/
theorem krausOf_lv0_mulVec_of_waits (κ' : (Rm × F.Lv) ⊕ (comp A M F).C.L → Bool)
    {E : (Rm × F.Lv) ⊕ (comp A M F).C.L → Fault} (hE : ∀ l, E (.inr l) = 0)
    (m : (Rm × F.Lv) ⊕ (comp A M F).C.L → Bool) (hm : ∀ r, m (.inl r) = false)
    (y : ((comp A M F).C.Q → F2) → ℂ) :
    ((lv0 A M F Ts).slice κ').krausOf E m *ᵥ y =
      skprod (comp A M F).C.basis ((comp A M F).had (κ' ∘ Sum.inr))
        ((comp A M F).ph (κ' ∘ Sum.inr)) (comp A M F).C.dg 0 (comp A M F).C.prog
          (m ∘ Sum.inr) *ᵥ (uE A M F E *ᵥ y) := by
  rw [krausOf_lv0_mulVec A M F Ts κ' hE, show m ∘ Sum.inl = 0 from funext hm]
  rfl

end

section

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out) (M : MInj.MagicIn A Rm)
  (F : Fac) (Ts : Sched (DistillTower.compW A M F))

/-- **A fault-free branch of the level `0` with outcomes `0` at the input waits** is the
composite on its own outcomes. -/
theorem krausOf_lv0_zero_mulVec (κ' : (Rm × F.Lv) ⊕ (comp A M F).C.L → Bool)
    (m : (Rm × F.Lv) ⊕ (comp A M F).C.L → Bool) (hm : ∀ r, m (.inl r) = false)
    (y : ((comp A M F).C.Q → F2) → ℂ) :
    ((lv0 A M F Ts).slice κ').krausOf (0 : (Rm × F.Lv) ⊕ (comp A M F).C.L → Fault) m *ᵥ y =
      skprod (comp A M F).C.basis ((comp A M F).had (κ' ∘ Sum.inr))
        ((comp A M F).ph (κ' ∘ Sum.inr)) (comp A M F).C.dg 0 (comp A M F).C.prog
          (m ∘ Sum.inr) *ᵥ y :=
  (krausOf_lv0_mulVec_of_waits A M F Ts κ' (fun _ => rfl) m hm y).trans
    (congrArg _ (uE_zero_mulVec A M F y))

end

section

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out) (M : MInj.MagicIn A Rm)
  (F : Fac) (Ts : Sched (DistillTower.compW A M F))

/-- **Faults at the input waits do not change the record** of a branch of the level `0`. -/
theorem qrecord_lv0 (κ' : (compW A M F Ts).C.L → Bool)
    {E : (compW A M F Ts).C.L → Fault} (hE : ∀ l, E (.inr l) = 0) (m : (compW A M F Ts).C.L → Bool) :
    ((lv0 A M F Ts).slice κ').qrecord E m = ((lv0 A M F Ts).slice κ').qrecord 0 m :=
  (qrecord_resort ((QHam.lv0 A M F).slice κ') Ts.t E m).trans
    ((QHam.qrecord_lv0 A M F κ' hE m).trans
      (qrecord_resort ((QHam.lv0 A M F).slice κ') Ts.t 0 m).symm)

end

section

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out) (M : MInj.MagicIn A Rm)
  (F : Fac) (Ts : Sched (DistillTower.compW A M F))

/-- **Support of a leaf-faulty run** (Lemma 14.5 for one run): if the fault run from the raw
state `v` is nonzero at the configuration `p`, then for some Pauli operator `X^{P.1} Z^{P.2}`
on the bad leaves, some branch of the ideal slice `κ'` of the level `0` with the logical record
of `p` is nonzero on `X^{P.1} Z^{P.2} v`. -/
theorem exists_leaf_of_runW_ne_zero (κ' : (compW A M F Ts).C.L → Bool) (n : ℕ)
    {Φ : Finset (jlevelW (compMagic A M F Ts) n).B.L}
    (hΦ : jbadToW (compMagic A M F Ts) n Φ ⊆ leafW A M F)
    {N : (jlevelW (compMagic A M F Ts) n).B.L → Bool →
      Matrix ((jlevelW (compMagic A M F Ts) n).B.Q → F2)
        ((jlevelW (compMagic A M F Ts) n).B.Q → F2) ℂ}
    (hN : N ∈ Frames ((lvn A M F Ts n).slice κ') Φ) (v : (Rm × F.Lv → F2) → ℂ)
    (p : Cfg (jlevelW (compMagic A M F Ts) n).B.L (jlevelW (compMagic A M F Ts) n).B.Q)
    (hp : runW A M F Ts n N v p ≠ 0) :
    ∃ P : Fr (Rm × F.Lv), (∀ r, r ∉ leafBad A M F Ts n Φ → P.1 r = 0 ∧ P.2 r = 0) ∧
      ∃ m, ((lv0 A M F Ts).slice κ').qrecord 0 m = readQ ((lvn A M F Ts n).slice κ') p ∧
        ((lv0 A M F Ts).slice κ').krausOf 0 m *ᵥ
          (isoM (jlevel0 (compMagic A M F Ts)).ι *ᵥ (pmat P.1 P.2 *ᵥ v)) ≠ 0 := by
  classical
  obtain ⟨G, m, hG, hrec, hne⟩ := exists_branch_of_runF_ne_zero ((lvn A M F Ts n).slice κ') hN
    (isoM (jlevelW (compMagic A M F Ts) n).ι *ᵥ v) hp
  set s : ℝ := ∑ y, ‖v y‖ ^ 2 with hs
  have hv : v ≠ 0 := by
    rintro rfl
    simp at hne
  have hs0 : 0 < s := by
    obtain ⟨y, hy⟩ := Function.ne_iff.mp hv
    exact sum_pos' (fun _ _ => by positivity) ⟨y, mem_univ _, pow_pos (norm_pos_iff.mpr hy) 2⟩
  set c : ℂ := (((Real.sqrt s)⁻¹ : ℝ) : ℂ)
  have hc : c ≠ 0 := by
    simp only [c, ne_eq, Complex.ofReal_eq_zero, inv_eq_zero]
    exact (Real.sqrt_pos.mpr hs0).ne'
  set w := c • v with hw
  have hw1 : ∑ y, ‖w y‖ ^ 2 = 1 := by
    simp only [w, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← mul_sum, c,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hs0.le, ← hs]
    exact inv_mul_cancel₀ hs0.ne'
  obtain ⟨G0, hG0, e⟩ := exists_bornLawI_jbadToW (compMagic A M F Ts) (isDensity_pure hw1) κ' n hG
  have hpos := (bornLawI_toI_pos_iff (jlevelW (compMagic A M F Ts) n) sigmaT w κ' G
    (readQ ((lvn A M F Ts n).slice κ') p)).mpr ⟨m, congrArg _ hrec, fun h => hne ?_⟩
  swap
  · rw [hw, mulVec_smul, mulVec_smul] at h
    exact congrFun (smul_eq_zero.mp h |>.resolve_left hc) p.2
  rw [← e, bornLawI_toI_pos_iff (jlevel0 (compMagic A M F Ts)) sigmaT w κ' G0] at hpos
  obtain ⟨m0, hm0, hk0⟩ := hpos
  replace hk0 : ((lv0 A M F Ts).slice κ').krausOf G0 m0 *ᵥ (isoM (leafQ A M F) *ᵥ v) ≠ 0 :=
    fun h => hk0 (by rw [hw, mulVec_smul, mulVec_smul]; exact smul_eq_zero_of_right c h)
  have hG0r : ∀ l, G0 (.inr l) = 0 := fun l => hG0 _ fun h => by
    obtain ⟨y, -, hy⟩ := mem_image.mp (hΦ h)
    exact Sum.inl_ne_inr hy
  have hml : ∀ r, m0 (.inl r) = false := by
    by_contra h
    exact hk0 (krausOf_lv0_mulVec_of_ne A M F Ts κ' hG0r m0 h _)
  obtain ⟨a, -, hu⟩ := exists_uE_isoM A M F G0
  refine ⟨(fun r => bf (G0 (.inl r)).1.1.1, fun r => bf (G0 (.inl r)).2.1.1), fun r hr => ?_, m0,
    (qrecord_lv0 A M F Ts κ' hG0r m0).symm.trans hm0, fun h => hk0 ?_⟩
  · have h0 : G0 (.inl r) = 0 := hG0 _ fun h => hr (mem_filter.mpr ⟨mem_univ _, h⟩)
    simp [h0]
  · have h' := (krausOf_lv0_zero_mulVec A M F Ts κ' m0 hml _).symm.trans h
    refine ((krausOf_lv0_mulVec_of_waits A M F Ts κ' hG0r m0 hml _).trans
      (congrArg _ (hu v))).trans ?_
    rw [mulVec_smul]
    exact smul_eq_zero_of_right a h'

end

section

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out) (M : MInj.MagicIn A Rm)
  (F : Fac) (Ts : Sched (DistillTower.compW A M F))

/-- **Live characters off the bad leaves, left**: a live record character whose raw Heisenberg
operator commutes with every Pauli operator on the bad leaves of the first run multiplies the
Gram matrix of the two runs by its value. -/
theorem heisR_mul_gBW_of_commute (κ' : (compW A M F Ts).C.L → Bool) (n : ℕ)
    {Φ : Finset (jlevelW (compMagic A M F Ts) n).B.L}
    (hΦ : jbadToW (compMagic A M F Ts) n Φ ⊆ leafW A M F)
    {N N' : (jlevelW (compMagic A M F Ts) n).B.L → Bool →
      Matrix ((jlevelW (compMagic A M F Ts) n).B.Q → F2)
        ((jlevelW (compMagic A M F Ts) n).B.Q → F2) ℂ}
    (hN : N ∈ Frames ((lvn A M F Ts n).slice κ') Φ) (a : (compW A M F Ts).C.L → Bool)
    (ha : ((lv0 A M F Ts).slice κ').heis 0 a ≠ none)
    (hc : ∀ P : Fr (Rm × F.Lv), (∀ r, r ∉ leafBad A M F Ts n Φ → P.1 r = 0 ∧ P.2 r = 0) →
      heisR A M F Ts κ' a * pmat P.1 P.2 = pmat P.1 P.2 * heisR A M F Ts κ' a)
    (κ : (compW A M F Ts).C.L → Bool) :
    heisR A M F Ts κ' a * gBW A M F Ts κ' n N N' κ = (chiR a κ : ℂ) • gBW A M F Ts κ' n N N' κ := by
  obtain ⟨hWi, hWh, hWW⟩ := heisR_live A M F Ts κ' a ha
  refine mul_eq_smul_of_hproj hWW (chiR_pm a κ) fun μ hμ hr => ?_
  ext y y'
  rw [Matrix.zero_apply, ← star_bv_dot_mulVec_bv
    (hproj (heisR A M F Ts κ' a) μ * gBW A M F Ts κ' n N N' κ) y y', ← mulVec_mulVec]
  conv_lhs => rw [← hproj_herm hWh μ]
  rw [← star_mulVec_dot]
  set x := hproj (heisR A M F Ts κ' a) μ *ᵥ bv y with hx
  have hv : heisR A M F Ts κ' a *ᵥ x = (μ : ℂ) • x := by
    rw [hx, mulVec_mulVec, mul_hproj hWW (by rcases hμ with rfl | rfl <;> norm_num),
      smul_mulVec]
  have hk : ∀ p, readQ ((lvn A M F Ts n).slice κ') p = κ → runW A M F Ts n N x p = 0 := by
    intro p hpκ
    by_contra hp
    obtain ⟨P, hP, m, hm, hne⟩ := exists_leaf_of_runW_ne_zero A M F Ts κ' n hΦ hN x p hp
    exact hne (kraus_eq_zero_of_eigen ((lv0 A M F Ts).slice κ') a hμ
      (mulVec_eigen_of_intertwine hWi (mulVec_eigen_of_intertwine (hc P hP) hv)) hr m
      (hm.trans hpκ))
  rw [← gram_eq_gBW]
  unfold gramQ
  exact sum_eq_zero fun p hp => by rw [hk p (mem_filter.mp hp).2, star_zero, zero_mul]

end

section

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] {A : FCircuit Out} {M : MInj.MagicIn A Rm}
  {F : Fac} {Ts : Sched (DistillTower.compW A M F)}

/-- **The ideal Gram form of the level `0`**: the decoded Gram form of two ideal runs of the
slice `κ'` of the level `0` (with its waits) is the sesquilinear form of `gR_κ`. -/
theorem gram_ideal_zero (κ' κ : (compW A M F Ts).C.L → Bool) (ψ φ : (Rm × F.Lv → F2) → ℂ) :
    gramQ (readQ ((lvn A M F Ts 0).slice κ'))
        (runW A M F Ts 0 (idealM ((lvn A M F Ts 0).slice κ')) ψ)
        (runW A M F Ts 0 (idealM ((lvn A M F Ts 0).slice κ')) φ) κ =
      star ψ ⬝ᵥ (gR A M F Ts κ' κ *ᵥ φ) := by
  refine (gram_eq_gBW A M F Ts κ' 0 _ _ ψ φ κ).trans
    (congrArg (fun G => star ψ ⬝ᵥ (G *ᵥ φ)) (ext_of_star_dotProduct_mulVec_self fun v => ?_))
  set x := isoM (jlevelW (compMagic A M F Ts) 0).ι *ᵥ v
  have hR : star v ⬝ᵥ (gR A M F Ts κ' κ *ᵥ v) = star x ⬝ᵥ (gE ((lv0 A M F Ts).slice κ') κ *ᵥ x) := by
    rw [gR, ← mulVec_mulVec, ← mulVec_mulVec, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
    rfl
  obtain ⟨G₀, hG₀, hb⟩ := bornLawI_wfill ((lv0 A M F Ts).slice κ')
    (compW A M F Ts).rk (compMagic A M F Ts).sched (vecMulVec x (star x)) 0
  have h0 : G₀ = 0 := funext fun l => hG₀ l fun _ _ => rfl
  subst h0
  have e1 := gram_eq_gBW A M F Ts κ' 0 (idealM ((lvn A M F Ts 0).slice κ'))
    (idealM ((lvn A M F Ts 0).slice κ')) v v κ
  have e2 := gramQ_idealM ((lvn A M F Ts 0).slice κ') x κ
  have e3 : bornLawI ((lvn A M F Ts 0).slice κ') (vecMulVec x (star x)) 0 κ =
      bornLawI (wfill ((lv0 A M F Ts).slice κ') (compW A M F Ts).rk)
        (vecMulVec x (star x)) 0 κ := rfl
  have e4 : bornLawI ((lv0 A M F Ts).slice κ') (vecMulVec x (star x)) 0 κ =
      recDistI ((lv0 A M F Ts).slice κ') (vecMulVec x (star x)) 0 κ := by
    rw [bornLawI]
    exact (Fintype.sum_eq_single κ fun r hr => ite_eq_right hr).trans (ite_eq_left rfl)
  have e5 := (congrArg (fun t : ℝ => (t : ℂ))
    (e3.trans ((congrFun hb κ).symm.trans e4))).trans
      (hR.trans (dot_gE ((lv0 A M F Ts).slice κ') x κ)).symm
  exact (e1.symm.trans e2).trans e5

end

end LateMagic
