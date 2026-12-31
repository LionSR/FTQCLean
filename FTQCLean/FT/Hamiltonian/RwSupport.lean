/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.RawHeisenberg

/-!
# Support of a leaf-faulty run: the level-`0` branches of a leaf Pauli

Lemma 14.5, read at the level of amplitudes for one run. Let a fault path of the scheduled
tower with injection have a level-`0` bad set made of leaves. If its fault run from a raw state
`v` has a nonzero amplitude at a configuration decoding to the logical record `κ`, then some
Pauli operator `P` on the bad leaves and some branch of the ideal level-`0` circuit with record
`κ` have a nonzero amplitude on `P v`. The Pauli operator depends on `v` and on the
configuration; no single operator serves all inputs, and none is needed.

As a consequence, a live record character whose raw Heisenberg operator commutes with the Pauli
operators on the bad leaves of the first run multiplies the Gram matrix of two runs on the left by
its value.

## Main statements

* `QHam.SMagic.exists_leaf_of_runW_ne_zero`: the support of a leaf-faulty run.
* `QHam.SMagic.heisR_mul_gBW_of_commute`: the action of the live characters off the bad leaves on
  the Gram matrices.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 14.3, Lemma 14.5; Section 15.8.3, Lemma 15.7 (p. 312).
-/

open Matrix Finset

namespace QHam

open QCoh QIn CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit
  MTower MInj QFF DistillTower

/-! ### Positive Born probabilities on pure inputs -/

/-- Summing over the records read as `x` the weights of the branches with each record is summing
the weights of the branches whose record is read as `x`. -/
theorem sum_ite_readout {L R O : Type} [Fintype L] [Fintype R] [DecidableEq R] [DecidableEq O]
    (q : L → R) (rd : R → O) (N : L → ℝ) (x : O) :
    ∑ r, (if rd r = x then ∑ m, (if q m = r then N m else 0) else 0) =
      ∑ m, if rd (q m) = x then N m else 0 := by
  calc _ = ∑ r, ∑ m, if q m = r then (if rd r = x then N m else 0) else 0 := by
        refine sum_congr rfl fun r _ => ?_
        split_ifs with h
        · exact sum_congr rfl fun m _ => by split_ifs <;> rfl
        · exact (sum_eq_zero fun m _ => by split_ifs <;> rfl).symm
    _ = _ := by
        rw [sum_comm]
        exact sum_congr rfl fun m _ => by rw [sum_ite_eq, ite_eq_left (mem_univ _)]

/-- **A positive Born probability on a pure input comes from a branch**: the outcome `x` has
positive probability on `|u⟩⟨u|` exactly when some branch read as `x` does not annihilate `u`. -/
theorem bornLawI_pure_pos_iff {Out' : Type} [DecidableEq Out'] (C : STower.Circuit Out')
    (u : (C.Q → F2) → ℂ) (G : C.L → Fault) (x : Out') :
    0 < bornLawI C (vecMulVec u (star u)) G x ↔
      ∃ m, C.readout (C.qrecord G m) = x ∧ C.krausOf G m *ᵥ u ≠ 0 := by
  have hN : ∀ m, 0 < ∑ s, ‖(C.krausOf G m *ᵥ u) s‖ ^ 2 ↔ C.krausOf G m *ᵥ u ≠ 0 := fun m => by
    rw [sum_pos_iff_of_nonneg fun _ _ => by positivity, Function.ne_iff]
    simp only [mem_univ, true_and]
    exact exists_congr fun s => ⟨fun h h0 => by simp [h0] at h,
      fun h => pow_pos (norm_pos_iff.mpr h) 2⟩
  unfold bornLawI
  simp only [recDistI_pure]
  rw [sum_ite_readout, sum_pos_iff_of_nonneg fun m _ => by split_ifs <;> positivity]
  simp only [mem_univ, true_and]
  refine exists_congr fun m => ?_
  split_ifs with h
  · simp [h, hN]
  · simp [h]

/-- **Positive Born probability at a level on a pure raw state**: the outcome `x` has positive
probability on the raw state `|w⟩⟨w|` placed in a level exactly when some branch of the slice
read as `x` does not annihilate the placed vector. The slice does not depend on the input. -/
theorem bornLawI_toI_pos_iff {Out' R : Type} [Fintype R] [DecidableEq R] {A' : FCircuit Out'}
    (lv : JLevel A' R) (τ : Matrix (R → F2) (R → F2) ℂ) (w : (R → F2) → ℂ)
    (κ : A'.C.L → Bool) (G : lv.B.L → Fault) (x : A'.C.L → Bool) :
    0 < bornLawI ((lv.toI (vecMulVec w (star w))).slice κ) (lv.toI (vecMulVec w (star w))).inp G
        x ↔
      ∃ m, ((lv.toI τ).slice κ).readout (((lv.toI τ).slice κ).qrecord G m) = x ∧
        ((lv.toI τ).slice κ).krausOf G m *ᵥ (isoM lv.ι *ᵥ w) ≠ 0 := by
  have h : (lv.toI (vecMulVec w (star w))).inp =
      vecMulVec (isoM lv.ι *ᵥ w) (star (isoM lv.ι *ᵥ w)) := embed_vecMulVec lv.ι w
  rw [h]
  exact bornLawI_pure_pos_iff ((lv.toI τ).slice κ) _ G x

/-! ### Faults at first waits as Pauli operators on the input -/

section FirstWaits

variable {Q L : Type} [Fintype Q] [DecidableEq Q]

/-- A matrix on the qubit `q` commutes with the branches of a program not acting on `q`. -/
theorem mul_skprod_of_notMem (β had ph dg : L → Bool) (F : L → Fault) (m : L → Bool) {q : Q}
    {N : Matrix (Q → F2) (Q → F2) ℂ} (hN : IsLocalMat {q} N) :
    ∀ P : List (L × Op Q), (∀ x ∈ P, q ∉ x.2.supp) →
      N * skprod β had ph dg F P m = skprod β had ph dg F P m * N
  | [], _ => by simp [skprod]
  | x :: P, h => by
    have hd : Disjoint {q} (opSupp x.2) := disjoint_singleton_left.mpr fun h' =>
      h x List.mem_cons_self ((mem_opSupp_iff_mem_supp _ _).mp h')
    rw [DistillCircuit.skprod_cons, ← Matrix.mul_assoc,
      mul_skprod_of_notMem β had ph dg F m hN P fun y hy => h y (List.mem_cons_of_mem _ hy),
      Matrix.mul_assoc, hN.commute (QCoh.isLocalMat_skraus_fault _ _ _ _ _ _ _) hd,
        Matrix.mul_assoc]

variable [DecidableEq L]

/-- **A fault at the first wait on `q` is a Pauli operator on the input.** -/
theorem skprod_firstOn {P : List (L × Op Q)} {s : L} {q : Q} (hn : (P.map Prod.fst).Nodup)
    (hf : FirstOn q s P) (β had ph dg : L → Bool) (hh : had s = false) (hp : ph s = false)
    (F : L → Fault) (m : L → Bool) :
    skprod β had ph dg F P m = skprod β had ph dg (Function.update F s 0) P m *
      pmat (toF (faultX (.wait q) (F s))) (toF (faultZ (.wait q) (F s))) := by
  obtain ⟨P1, P2, rfl, h1⟩ := hf
  rw [List.map_append, List.nodup_append] at hn
  obtain ⟨-, hn2, hd⟩ := hn
  have hs1 : s ∉ P1.map Prod.fst := fun h => hd _ h _ List.mem_cons_self rfl
  have hs2 : s ∉ P2.map Prod.fst := (List.nodup_cons.mp hn2).1
  have hN := isLocalMat_pmat (toF_faultX_mem_supF (.wait q) (F s))
    (toF_faultZ_mem_supF (.wait q) (F s))
  rw [DistillCircuit.skprod_append, DistillCircuit.skprod_append, DistillCircuit.skprod_cons,
    DistillCircuit.skprod_cons, skprod_updateF _ _ _ _ _ hs1, skprod_updateF _ _ _ _ _ hs2,
    Matrix.mul_assoc _ (skprod β had ph dg F P1 m),
    ← mul_skprod_of_notMem β had ph dg F m hN P1 h1]
  simp only [Function.update_self, hh, hp]
  have e : skraus (β s) false false (dg s) (.wait q) (F s) (m s) =
      skraus (β s) false false (dg s) (.wait q) 0 (m s) *
        pmat (toF (faultX (.wait q) (F s))) (toF (faultZ (.wait q) (F s))) := by
    rw [skraus_eq_pmat_mul]
    cases m s <;> simp [skraus, hkraus, baseH, baseKraus, faultX_zero, faultZ_zero,
      pmat_zero_zero]
  rw [e]
  simp only [Matrix.mul_assoc]

/-- **Faults at first waits act as one Pauli operator on the input**, up to a nonzero scalar:
that of the sums of the `X` and `Z` parts of the faults. -/
theorem exists_skprod_firstOn {K : Type} {P : List (L × Op Q)}
    (hn : (P.map Prod.fst).Nodup) {site : K → L} (hs : Function.Injective site) {qb : K → Q}
    (hf : ∀ k, FirstOn (qb k) (site k) P) (β had ph dg : L → Bool)
    (hfl : ∀ k, had (site k) = false ∧ ph (site k) = false) (F : L → Fault) (m : L → Bool)
    (S : Finset K) : ∃ c : ℂ, c ≠ 0 ∧ skprod β had ph dg F P m =
      c • (skprod β had ph dg (fun l => if l ∈ S.image site then 0 else F l) P m *
        pmat (∑ k ∈ S, toF (faultX (.wait (qb k)) (F (site k))))
          (∑ k ∈ S, toF (faultZ (.wait (qb k)) (F (site k))))) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp [pmat_zero_zero]⟩
  | insert k S hk ih =>
    obtain ⟨c, hc, h⟩ := ih
    have hkS : site k ∉ S.image site := fun h => by
      obtain ⟨k', hk', e⟩ := mem_image.mp h
      exact hk (hs e ▸ hk')
    have hF : Function.update (fun l => if l ∈ S.image site then 0 else F l) (site k) 0 =
        fun l => if l ∈ (insert k S).image site then 0 else F l := by
      funext l
      by_cases hl : l = site k
      · subst hl
        simp
      · rw [Function.update_of_ne hl, image_insert]
        simp [hl]
    rw [skprod_firstOn hn (hf k) β had ph dg (hfl k).1 (hfl k).2
      (fun l => if l ∈ S.image site then 0 else F l), hF, ite_eq_right hkS, Matrix.mul_assoc,
      CSSTower.pmat_mul_pmat, Matrix.mul_smul, smul_smul] at h
    rw [sum_insert hk, sum_insert hk]
    exact ⟨_, mul_ne_zero hc (left_ne_zero_of_mul_eq_one (F2.sign_mul_self (R := ℂ) _)), h⟩

end FirstWaits

/-! ### The support of a leaf-faulty run -/

namespace SMagic

variable {Out : Type} {A : FCircuit Out} {R : Type} [Fintype R] [DecidableEq R] {𝓜 : Type}
  [SMagic 𝓜 A R] (M : 𝓜)

/-- **The branches of the level `0` with faults at the leaves only**: such faults act as a Pauli
operator on the raw register, up to a nonzero scalar. -/
theorem exists_krausOf_lv0 (κ' : A.C.L → Bool) {E : (jlev0 M).B.L → Fault}
    (hE : ∀ l ∉ leaves M, E l = 0) (m : (jlev0 M).B.L → Bool) : ∃ c : ℂ, c ≠ 0 ∧
      ∀ v : (R → F2) → ℂ, ((lv0 M).slice κ').krausOf E m *ᵥ (isoM (jlev0 M).ι *ᵥ v) =
        c • (((lv0 M).slice κ').krausOf 0 m *ᵥ (isoM (jlev0 M).ι *ᵥ
          (pmat (fun r => F2.ofBool (E ((jlev0 M).wl r)).1.1.1)
            (fun r => F2.ofBool (E ((jlev0 M).wl r)).2.1.1) *ᵥ v))) := by
  classical
  have hg := jgood_lev0 M
  set C := (lv0 M).slice κ'
  obtain ⟨c, hc, h⟩ := exists_skprod_firstOn C.nodup hg.wlinj hg.first C.basis C.had C.ph C.dg
    (hg.wlf κ') E m univ
  have hE0 : (fun l => if l ∈ univ.image (jlev0 M).wl then 0 else E l) = 0 := by
    funext l
    split_ifs with hl
    · rfl
    · exact hE l hl
  have key : ∀ t : R → Bool, ∑ r, Pi.single ((jlev0 M).ι r) (F2.ofBool (t r)) =
      ext (jlev0 M).ι (fun r => F2.ofBool (t r)) := fun t => by
    funext z
    rw [Finset.sum_apply]
    by_cases hz : z ∈ Set.range (jlev0 M).ι
    · obtain ⟨r₀, rfl⟩ := hz
      rw [sum_eq_single r₀ (fun r _ hr => Pi.single_eq_of_ne (hg.inj.ne hr.symm) _)
        (fun h => absurd (mem_univ _) h), Pi.single_eq_same]
      exact (congrFun (ext_comp hg.inj fun r => F2.ofBool (t r)) r₀).symm
    · rw [ext_off _ hz]
      exact sum_eq_zero fun r _ => Pi.single_eq_of_ne (fun h => hz ⟨r, h.symm⟩) _
  have e1 : ∑ r, toF (faultX (.wait ((jlev0 M).ι r)) (E ((jlev0 M).wl r))) =
      ext (jlev0 M).ι (fun r => F2.ofBool (E ((jlev0 M).wl r)).1.1.1) := by
    rw [← key]
    exact sum_congr rfl fun r _ => CSSTower.toF_single _ _
  have e2 : ∑ r, toF (faultZ (.wait ((jlev0 M).ι r)) (E ((jlev0 M).wl r))) =
      ext (jlev0 M).ι (fun r => F2.ofBool (E ((jlev0 M).wl r)).2.1.1) := by
    rw [← key]
    exact sum_congr rfl fun r _ => CSSTower.toF_single _ _
  refine ⟨c, hc, fun v => ?_⟩
  have h' := h.trans (congrArg₂ (fun F P => c • (skprod C.basis C.had C.ph C.dg F C.prog m * P))
    hE0 (congrArg₂ pmat e1 e2))
  refine (congrArg (· *ᵥ (isoM (jlev0 M).ι *ᵥ v)) h').trans ?_
  refine (smul_mulVec _ _ _).trans (congrArg (c • ·) ?_)
  refine (mulVec_mulVec _ _ _).symm.trans (congrArg (skprod C.basis C.had C.ph C.dg 0 C.prog m *ᵥ ·)
    ((mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ v) ?_).trans (mulVec_mulVec _ _ _).symm)))
  exact pmat_ext_mul_isoM hg.inj _ _

/-- **Faults at the leaves do not change the record** of a branch of the level `0`. -/
theorem qrecord_lv0 (κ' : A.C.L → Bool) {E : (jlev0 M).B.L → Fault}
    (hE : ∀ l ∉ leaves M, E l = 0) (m : (jlev0 M).B.L → Bool) :
    ((lv0 M).slice κ').qrecord E m = ((lv0 M).slice κ').qrecord 0 m := by
  refine qrec_eq_of_meas_zero _ _ _ _ _ fun x hx hm => hE _ fun hl => ?_
  obtain ⟨r, -, hr⟩ := mem_image.mp hl
  obtain ⟨P1, P2, hP, -⟩ := (jgood_lev0 M).first r
  have hw : ((jlev0 M).wl r, Op.wait ((jlev0 M).ι r)) ∈ (jlev0 M).B.prog :=
    hP ▸ List.mem_append_right _ List.mem_cons_self
  rw [← List.inj_on_of_nodup_map (jlev0 M).B.nodup hw hx hr] at hm
  simp [isMeas] at hm

/-- **Support of a leaf-faulty run** (Lemma 14.5 for one run): if the fault run from the raw
state `v` is nonzero at the configuration `p`, then for some Pauli operator `X^{P.1} Z^{P.2}`
on the bad leaves, some branch of the ideal slice `κ'` of the level `0` with the logical record
of `p` is nonzero on `X^{P.1} Z^{P.2} v`. -/
theorem exists_leaf_of_runW_ne_zero (κ' : A.C.L → Bool) (n : ℕ)
    {Φ : Finset (jlevelW M n).B.L}
    (hΦ : jbadToW M n Φ ⊆ leaves M)
    {N : (jlevelW M n).B.L → Bool →
      Matrix ((jlevelW M n).B.Q → F2)
        ((jlevelW M n).B.Q → F2) ℂ}
    (hN : N ∈ Frames ((lvn M n).slice κ') Φ) (v : (R → F2) → ℂ)
    (p : Cfg (jlevelW M n).B.L (jlevelW M n).B.Q)
    (hp : runW M n N v p ≠ 0) :
    ∃ P : Fr R, (∀ r, r ∉ leafBad M n Φ → P.1 r = 0 ∧ P.2 r = 0) ∧
      ∃ m, ((lv0 M).slice κ').qrecord 0 m = readQ ((lvn M n).slice κ') p ∧
        ((lv0 M).slice κ').krausOf 0 m *ᵥ
          (isoM (jlev0 M).ι *ᵥ (pmat P.1 P.2 *ᵥ v)) ≠ 0 := by
  classical
  obtain ⟨G, m, hG, hrec, hne⟩ := exists_branch_of_runF_ne_zero ((lvn M n).slice κ') hN
    (isoM (jlevelW M n).ι *ᵥ v) hp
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
  obtain ⟨G0, hG0, e⟩ := exists_bornLawI_jbadToW M (isDensity_pure hw1) κ' n hG
  have hpos := (bornLawI_toI_pos_iff (jlevelW M n) sigmaT w κ' G
    (readQ ((lvn M n).slice κ') p)).mpr ⟨m, congrArg _ hrec, fun h => hne ?_⟩
  swap
  · rw [hw, mulVec_smul, mulVec_smul] at h
    exact congrFun (smul_eq_zero.mp h |>.resolve_left hc) p.2
  rw [← e, bornLawI_toI_pos_iff (jlev0 M) sigmaT w κ' G0] at hpos
  obtain ⟨m0, hm0, hk0⟩ := hpos
  replace hk0 : ((lv0 M).slice κ').krausOf G0 m0 *ᵥ (isoM (jlev0 M).ι *ᵥ v) ≠ 0 :=
    fun h => hk0 (by rw [hw, mulVec_smul, mulVec_smul]; exact smul_eq_zero_of_right c h)
  have hG0r : ∀ l ∉ leaves M, G0 l = 0 := fun l hl => hG0 l fun h => hl (hΦ h)
  obtain ⟨a, -, hu⟩ := exists_krausOf_lv0 M κ' hG0r m0
  refine ⟨(fun r => F2.ofBool (G0 ((jlev0 M).wl r)).1.1.1,
    fun r => F2.ofBool (G0 ((jlev0 M).wl r)).2.1.1),
    fun r hr => ?_, m0, (qrecord_lv0 M κ' hG0r m0).symm.trans hm0, fun h => hk0 ?_⟩
  · have h0 : G0 ((jlev0 M).wl r) = 0 := hG0 _ fun h => hr (mem_filter.mpr ⟨mem_univ _, h⟩)
    simp [h0]
  · rw [hu v]
    exact smul_eq_zero_of_right a h

/-- **Live characters off the bad leaves, left**: a live record character whose raw Heisenberg
operator commutes with every Pauli operator on the bad leaves of the first run multiplies the
Gram matrix of the two runs by its value. -/
theorem heisR_mul_gBW_of_commute (κ' : A.C.L → Bool) (n : ℕ)
    {Φ : Finset (jlevelW M n).B.L}
    (hΦ : jbadToW M n Φ ⊆ leaves M)
    {N N' : (jlevelW M n).B.L → Bool →
      Matrix ((jlevelW M n).B.Q → F2)
        ((jlevelW M n).B.Q → F2) ℂ}
    (hN : N ∈ Frames ((lvn M n).slice κ') Φ) (a : A.C.L → Bool)
    (ha : ((lv0 M).slice κ').heis 0 a ≠ none)
    (hc : ∀ P : Fr R, (∀ r, r ∉ leafBad M n Φ → P.1 r = 0 ∧ P.2 r = 0) →
      heisR M κ' a * pmat P.1 P.2 = pmat P.1 P.2 * heisR M κ' a)
    (κ : A.C.L → Bool) :
    heisR M κ' a * gBW M κ' n N N' κ = (chiR a κ : ℂ) • gBW M κ' n N N' κ := by
  obtain ⟨hWi, hWh, hWW⟩ := heisR_live M κ' a ha
  refine mul_eq_smul_of_hproj hWW (chiR_pm a κ) fun μ hμ hr => ?_
  ext y y'
  rw [Matrix.zero_apply, ← star_bv_dot_mulVec_bv
    (hproj (heisR M κ' a) μ * gBW M κ' n N N' κ) y y', ← mulVec_mulVec]
  conv_lhs => rw [← hproj_herm hWh μ]
  rw [← star_mulVec_dot]
  set x := hproj (heisR M κ' a) μ *ᵥ bv y with hx
  have hv : heisR M κ' a *ᵥ x = (μ : ℂ) • x := by
    rw [hx, mulVec_mulVec, mul_hproj hWW (by rcases hμ with rfl | rfl <;> norm_num),
      smul_mulVec]
  have hk : ∀ p, readQ ((lvn M n).slice κ') p = κ → runW M n N x p = 0 := by
    intro p hpκ
    by_contra hp
    obtain ⟨P, hP, m, hm, hne⟩ := exists_leaf_of_runW_ne_zero M κ' n hΦ hN x p hp
    exact hne (kraus_eq_zero_of_eigen ((lv0 M).slice κ') a hμ
      (mulVec_eigen_of_intertwine hWi (mulVec_eigen_of_intertwine (hc P hP) hv)) hr m
      (hm.trans hpκ))
  rw [← gram_eq_gBW]
  unfold gramQ
  exact sum_eq_zero fun p hp => by rw [hk p (mem_filter.mp hp).2, star_zero, zero_mul]

end SMagic

end QHam
