/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Hamiltonian.DistTwist

/-!
# Support of a leaf-faulty run: the level-`0` branches of a leaf Pauli

Lemma 14.5, read at the level of amplitudes for one run. Let a fault path of the scheduled
tower with injection have a level-`0` bad set made of leaves. If its fault run from a raw state
`v` has a nonzero amplitude at a configuration decoding to the logical record `κ`, then some
Pauli operator `P` on the bad leaves and some branch of the ideal level-`0` circuit with record
`κ` have a nonzero amplitude on `P v`. The Pauli operator depends on `v` and on the
configuration; no single operator serves all inputs, and none is needed.

Two consequences are stated. A live record character whose raw Heisenberg operator commutes
with the Pauli operators on the bad leaves of the first (second) run multiplies the Gram matrix
of two runs on the left (right) by its value.

## Main statements

* `QHam.exists_leaf_of_runW_ne_zero`: the support of a leaf-faulty run.
* `QHam.heisR_mul_gBW_of_commute`, `QHam.gBW_mul_heisR_of_commute`: the action of the live
  characters off the bad leaves on the Gram matrices.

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

/-! ### Faulty waits as Pauli operators -/

/-- **Faulty waits act as one Pauli operator up to a scalar**: the product of the Kraus operators
of outcome `0` of waits with Pauli faults is a nonzero multiple of the Pauli operator whose `X`
and `Z` parts are the sums of those of the faults. -/
theorem exists_wK_eq_smul_pmat {Lw Q : Type} [Fintype Q] [DecidableEq Q] (E : Lw → Fault) :
    ∀ P : List (Lw × Op Q), (∀ y ∈ P, ∃ q, y.2 = .wait q) → ∃ c : ℂ, c ≠ 0 ∧ ∀ x,
      wK E P *ᵥ x = c • (pmat (P.map fun y => toF (faultX y.2 (E y.1))).sum
        (P.map fun y => toF (faultZ y.2 (E y.1))).sum *ᵥ x)
  | [], _ => ⟨1, one_ne_zero, fun x => by simp [wK, skprod, pmat_zero_zero]⟩
  | (l, op) :: P, hP => by
    obtain ⟨q, hq⟩ := hP (l, op) List.mem_cons_self
    simp only at hq
    subst hq
    obtain ⟨c, hc, h⟩ := exists_wK_eq_smul_pmat E P fun y hy => hP y (List.mem_cons_of_mem _ hy)
    refine ⟨c * sg ((P.map fun y => toF (faultZ y.2 (E y.1))).sum ⬝ᵥ
      toF (faultX (.wait q) (E l))), mul_ne_zero hc (left_ne_zero_of_mul_eq_one (sg_mul_self _)),
      fun x => ?_⟩
    rw [wK_cons, h, mulVec_mulVec, pmat_mul_pmat, smul_mulVec, smul_smul]
    simp only [List.map_cons, List.sum_cons, add_comm]

/-- **Fault-free waits of outcome `0` act as the identity.** -/
theorem wK_fun_zero_mulVec {Lw Q : Type} [Fintype Q] [DecidableEq Q] :
    ∀ P : List (Lw × Op Q), (∀ y ∈ P, ∃ q, y.2 = .wait q) → ∀ x : (Q → F2) → ℂ,
      wK (fun _ => (0 : Fault)) P *ᵥ x = x
  | [], _, x => by simp [wK, skprod]
  | (l, op) :: P, hP, x => by
    obtain ⟨q, hq⟩ := hP (l, op) List.mem_cons_self
    simp only at hq
    subst hq
    rw [wK_cons, wK_fun_zero_mulVec P (fun y hy => hP y (List.mem_cons_of_mem _ hy))]
    simp [faultX, faultZ, pmat_zero_zero]

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out) (M : MagicIn A Rm)
  (F : Fac)

/-- **The faulty input waits act on the raw register as a raw Pauli operator** up to a nonzero
scalar: `X` and `Z` on the raw magic qubit `r` with the bits of the fault at its input wait. -/
theorem exists_uE_isoM (E : (Rm × F.Lv) ⊕ (comp A M F).C.L → Fault) : ∃ c : ℂ, c ≠ 0 ∧
    ∀ v : (Rm × F.Lv → F2) → ℂ, uE A M F E *ᵥ (isoM (leafQ A M F) *ᵥ v) =
      c • (isoM (leafQ A M F) *ᵥ (pmat (fun r => bf (E (.inl r)).1.1.1)
        (fun r => bf (E (.inl r)).2.1.1) *ᵥ v)) := by
  have hι := leafQ_injective A M F
  obtain ⟨c, hc, h⟩ := exists_wK_eq_smul_pmat (fun y => E (.inl y)) (waitList A M F)
    fun y hy => by
      obtain ⟨r, -, rfl⟩ := List.mem_map.mp hy
      exact ⟨_, rfl⟩
  have key : ∀ t : Rm × F.Lv → Bool, ∑ r, Pi.single (leafQ A M F r) (bf (t r)) =
      ext (leafQ A M F) (fun r => bf (t r)) := fun t => by
    funext z
    rw [Finset.sum_apply]
    by_cases hz : z ∈ Set.range (leafQ A M F)
    · obtain ⟨r₀, rfl⟩ := hz
      rw [sum_eq_single r₀ (fun r _ hr => Pi.single_eq_of_ne (hι.ne hr.symm) _)
        (fun h => absurd (mem_univ _) h), Pi.single_eq_same]
      exact (congrFun (ext_comp hι fun r => bf (t r)) r₀).symm
    · rw [ext_off _ hz]
      exact sum_eq_zero fun r _ => Pi.single_eq_of_ne (fun h => hz ⟨r, h.symm⟩) _
  refine ⟨c, hc, fun v => ?_⟩
  have e1 : ((waitList A M F).map fun y => toF (faultX y.2 (E (.inl y.1)))).sum =
      ext (leafQ A M F) (fun r => bf (E (.inl r)).1.1.1) := by
    rw [waitList, List.map_map, sum_map_toList, ← key]
    exact sum_congr rfl fun r _ => CSSTower.toF_single _ _
  have e2 : ((waitList A M F).map fun y => toF (faultZ y.2 (E (.inl y.1)))).sum =
      ext (leafQ A M F) (fun r => bf (E (.inl r)).2.1.1) := by
    rw [waitList, List.map_map, sum_map_toList, ← key]
    exact sum_congr rfl fun r _ => CSSTower.toF_single _ _
  rw [uE, h, e1, e2, mulVec_mulVec, pmat_ext_mul_isoM hι, ← mulVec_mulVec]

/-- **The branches of the level `0` with faults at the input waits only**: the Kraus operator of
a branch is that of the composite on its own outcomes, after the faulty input waits on theirs. -/
theorem krausOf_lv0_mulVec (κ' : (Rm × F.Lv) ⊕ (comp A M F).C.L → Bool)
    {E : (Rm × F.Lv) ⊕ (comp A M F).C.L → Fault} (hE : ∀ l, E (.inr l) = 0)
    (m : (Rm × F.Lv) ⊕ (comp A M F).C.L → Bool) (y : ((comp A M F).C.Q → F2) → ℂ) :
    ((lv0 A M F).slice κ').krausOf E m *ᵥ y =
      skprod (comp A M F).C.basis ((comp A M F).had (κ' ∘ Sum.inr))
        ((comp A M F).ph (κ' ∘ Sum.inr)) (comp A M F).C.dg 0 (comp A M F).C.prog
          (m ∘ Sum.inr) *ᵥ
        (skprod (fun _ => false) (fun _ => false) (fun _ => false) (fun _ => false)
          (fun y => E (.inl y)) (waitList A M F) (m ∘ Sum.inl) *ᵥ y) := by
  have hE' : (fun l => E (Sum.inr l)) = (0 : (comp A M F).C.L → Fault) := funext hE
  change skprod (wBasis A M F) (Sum.elim (fun _ => false) ((comp A M F).had (κ' ∘ Sum.inr)))
    (Sum.elim (fun _ => false) ((comp A M F).ph (κ' ∘ Sum.inr)))
    (Sum.elim (fun _ => false) (comp A M F).C.dg) E (wProg A M F) m *ᵥ y = _
  rw [wProg, DistillCircuit.skprod_append_mulVec, skprod_mapL Sum.inl, skprod_mapL Sum.inr]
  simp only [Function.comp_def, wBasis, Sum.elim_inl, Sum.elim_inr, hE']

/-- **A branch of the level `0` with an outcome `1` at an input wait vanishes.** -/
theorem krausOf_lv0_mulVec_of_ne (κ' : (Rm × F.Lv) ⊕ (comp A M F).C.L → Bool)
    {E : (Rm × F.Lv) ⊕ (comp A M F).C.L → Fault} (hE : ∀ l, E (.inr l) = 0)
    (m : (Rm × F.Lv) ⊕ (comp A M F).C.L → Bool) (hm : ¬ ∀ r, m (.inl r) = false)
    (y : ((comp A M F).C.Q → F2) → ℂ) : ((lv0 A M F).slice κ').krausOf E m *ᵥ y = 0 := by
  rw [krausOf_lv0_mulVec A M F κ' hE,
    waits_skprod_ne A M F E (m ∘ Sum.inl) fun h => hm fun r => congrFun h r, zero_mulVec,
    mulVec_zero]
  rfl

/-- **A branch of the level `0` with outcomes `0` at the input waits** is the composite on its
own outcomes after the Pauli errors of the input waits. -/
theorem krausOf_lv0_mulVec_of_waits (κ' : (Rm × F.Lv) ⊕ (comp A M F).C.L → Bool)
    {E : (Rm × F.Lv) ⊕ (comp A M F).C.L → Fault} (hE : ∀ l, E (.inr l) = 0)
    (m : (Rm × F.Lv) ⊕ (comp A M F).C.L → Bool) (hm : ∀ r, m (.inl r) = false)
    (y : ((comp A M F).C.Q → F2) → ℂ) :
    ((lv0 A M F).slice κ').krausOf E m *ᵥ y =
      skprod (comp A M F).C.basis ((comp A M F).had (κ' ∘ Sum.inr))
        ((comp A M F).ph (κ' ∘ Sum.inr)) (comp A M F).C.dg 0 (comp A M F).C.prog
          (m ∘ Sum.inr) *ᵥ (uE A M F E *ᵥ y) := by
  rw [krausOf_lv0_mulVec A M F κ' hE, show m ∘ Sum.inl = 0 from funext hm]
  rfl

/-- Fault-free input waits act as the identity. -/
theorem uE_zero_mulVec (y : ((comp A M F).C.Q → F2) → ℂ) : uE A M F 0 *ᵥ y = y :=
  wK_fun_zero_mulVec _ (fun z hz => by
    obtain ⟨r, -, rfl⟩ := List.mem_map.mp hz
    exact ⟨_, rfl⟩) y

/-- **A fault-free branch of the level `0` with outcomes `0` at the input waits** is the
composite on its own outcomes. -/
theorem krausOf_lv0_zero_mulVec (κ' : (Rm × F.Lv) ⊕ (comp A M F).C.L → Bool)
    (m : (Rm × F.Lv) ⊕ (comp A M F).C.L → Bool) (hm : ∀ r, m (.inl r) = false)
    (y : ((comp A M F).C.Q → F2) → ℂ) :
    ((lv0 A M F).slice κ').krausOf (0 : (Rm × F.Lv) ⊕ (comp A M F).C.L → Fault) m *ᵥ y =
      skprod (comp A M F).C.basis ((comp A M F).had (κ' ∘ Sum.inr))
        ((comp A M F).ph (κ' ∘ Sum.inr)) (comp A M F).C.dg 0 (comp A M F).C.prog
          (m ∘ Sum.inr) *ᵥ y :=
  (krausOf_lv0_mulVec_of_waits A M F κ' (fun _ => rfl) m hm y).trans
    (congrArg _ (uE_zero_mulVec A M F y))

/-- **Faults at the input waits do not change the record** of a branch of the level `0`. -/
theorem qrecord_lv0 (κ' : (compW A M F).C.L → Bool)
    {E : (compW A M F).C.L → Fault} (hE : ∀ l, E (.inr l) = 0) (m : (compW A M F).C.L → Bool) :
    ((lv0 A M F).slice κ').qrecord E m = ((lv0 A M F).slice κ').qrecord 0 m := by
  refine qrec_eq_of_meas_zero _ _ _ _ _ fun x hx hm => ?_
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    obtain ⟨r, -, rfl⟩ := List.mem_map.mp hy
    simp [isMeas] at hm
  · obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
    exact hE _

/-! ### The support of a leaf-faulty run -/

/-- **Support of a leaf-faulty run** (Lemma 14.5 for one run): if the fault run from the raw
state `v` is nonzero at the configuration `p`, then for some Pauli operator `X^{P.1} Z^{P.2}`
on the bad leaves, some branch of the ideal slice `κ'` of the level `0` with the logical record
of `p` is nonzero on `X^{P.1} Z^{P.2} v`. -/
theorem exists_leaf_of_runW_ne_zero (κ' : (compW A M F).C.L → Bool) (n : ℕ)
    {Φ : Finset (jlevelW (compMagic A M F) n).B.L}
    (hΦ : jbadToW (compMagic A M F) n Φ ⊆ leafW A M F)
    {N : (jlevelW (compMagic A M F) n).B.L → Bool →
      Matrix ((jlevelW (compMagic A M F) n).B.Q → F2)
        ((jlevelW (compMagic A M F) n).B.Q → F2) ℂ}
    (hN : N ∈ Frames ((lvn A M F n).slice κ') Φ) (v : (Rm × F.Lv → F2) → ℂ)
    (p : Cfg (jlevelW (compMagic A M F) n).B.L (jlevelW (compMagic A M F) n).B.Q)
    (hp : runW A M F n N v p ≠ 0) :
    ∃ P : Fr (Rm × F.Lv), (∀ r, r ∉ leafBad A M F n Φ → P.1 r = 0 ∧ P.2 r = 0) ∧
      ∃ m, ((lv0 A M F).slice κ').qrecord 0 m = readQ ((lvn A M F n).slice κ') p ∧
        ((lv0 A M F).slice κ').krausOf 0 m *ᵥ
          (isoM (jlevel (compMagic A M F) 0).ι *ᵥ (pmat P.1 P.2 *ᵥ v)) ≠ 0 := by
  classical
  obtain ⟨G, m, hG, hrec, hne⟩ := exists_branch_of_runF_ne_zero ((lvn A M F n).slice κ') hN
    (isoM (jlevelW (compMagic A M F) n).ι *ᵥ v) hp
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
  obtain ⟨G0, hG0, e⟩ := exists_bornLawI_jbadToW (compMagic A M F) (isDensity_pure hw1) κ' n hG
  have hpos := (bornLawI_toI_pos_iff (jlevelW (compMagic A M F) n) sigmaT w κ' G
    (readQ ((lvn A M F n).slice κ') p)).mpr ⟨m, congrArg _ hrec, fun h => hne ?_⟩
  swap
  · rw [hw, mulVec_smul, mulVec_smul] at h
    exact congrFun (smul_eq_zero.mp h |>.resolve_left hc) p.2
  rw [← e, bornLawI_toI_pos_iff (jlevel (compMagic A M F) 0) sigmaT w κ' G0] at hpos
  obtain ⟨m0, hm0, hk0⟩ := hpos
  replace hk0 : ((lv0 A M F).slice κ').krausOf G0 m0 *ᵥ (isoM (leafQ A M F) *ᵥ v) ≠ 0 :=
    fun h => hk0 (by rw [hw, mulVec_smul, mulVec_smul]; exact smul_eq_zero_of_right c h)
  have hG0r : ∀ l, G0 (.inr l) = 0 := fun l => hG0 _ fun h => by
    obtain ⟨y, -, hy⟩ := mem_image.mp (hΦ h)
    exact Sum.inl_ne_inr hy
  have hml : ∀ r, m0 (.inl r) = false := by
    by_contra h
    exact hk0 (krausOf_lv0_mulVec_of_ne A M F κ' hG0r m0 h _)
  obtain ⟨a, -, hu⟩ := exists_uE_isoM A M F G0
  refine ⟨(fun r => bf (G0 (.inl r)).1.1.1, fun r => bf (G0 (.inl r)).2.1.1), fun r hr => ?_, m0,
    (qrecord_lv0 A M F κ' hG0r m0).symm.trans hm0, fun h => hk0 ?_⟩
  · have h0 : G0 (.inl r) = 0 := hG0 _ fun h => hr (mem_filter.mpr ⟨mem_univ _, h⟩)
    simp [h0]
  · have h' := (krausOf_lv0_zero_mulVec A M F κ' m0 hml _).symm.trans h
    refine ((krausOf_lv0_mulVec_of_waits A M F κ' hG0r m0 hml _).trans
      (congrArg _ (hu v))).trans ?_
    rw [mulVec_smul]
    exact smul_eq_zero_of_right a h'

/-- **Live characters off the bad leaves, left**: a live record character whose raw Heisenberg
operator commutes with every Pauli operator on the bad leaves of the first run multiplies the
Gram matrix of the two runs by its value. -/
theorem heisR_mul_gBW_of_commute (κ' : (compW A M F).C.L → Bool) (n : ℕ)
    {Φ : Finset (jlevelW (compMagic A M F) n).B.L}
    (hΦ : jbadToW (compMagic A M F) n Φ ⊆ leafW A M F)
    {N N' : (jlevelW (compMagic A M F) n).B.L → Bool →
      Matrix ((jlevelW (compMagic A M F) n).B.Q → F2)
        ((jlevelW (compMagic A M F) n).B.Q → F2) ℂ}
    (hN : N ∈ Frames ((lvn A M F n).slice κ') Φ) (a : (compW A M F).C.L → Bool)
    (ha : ((lv0 A M F).slice κ').heis 0 a ≠ none)
    (hc : ∀ P : Fr (Rm × F.Lv), (∀ r, r ∉ leafBad A M F n Φ → P.1 r = 0 ∧ P.2 r = 0) →
      heisR A M F κ' a * pmat P.1 P.2 = pmat P.1 P.2 * heisR A M F κ' a)
    (κ : (compW A M F).C.L → Bool) :
    heisR A M F κ' a * gBW A M F κ' n N N' κ = (chiR a κ : ℂ) • gBW A M F κ' n N N' κ := by
  obtain ⟨hWi, hWh, hWW⟩ := heisR_live A M F κ' a ha
  refine mul_eq_smul_of_hproj hWW (chiR_pm a κ) fun μ hμ hr => ?_
  ext y y'
  rw [Matrix.zero_apply, ← star_bv_dot_mulVec_bv
    (hproj (heisR A M F κ' a) μ * gBW A M F κ' n N N' κ) y y', ← mulVec_mulVec]
  conv_lhs => rw [← hproj_herm hWh μ]
  rw [← star_mulVec_dot]
  set x := hproj (heisR A M F κ' a) μ *ᵥ bv y with hx
  have hv : heisR A M F κ' a *ᵥ x = (μ : ℂ) • x := by
    rw [hx, mulVec_mulVec, mul_hproj hWW (by rcases hμ with rfl | rfl <;> norm_num),
      smul_mulVec]
  have hk : ∀ p, readQ ((lvn A M F n).slice κ') p = κ → runW A M F n N x p = 0 := by
    intro p hpκ
    by_contra hp
    obtain ⟨P, hP, m, hm, hne⟩ := exists_leaf_of_runW_ne_zero A M F κ' n hΦ hN x p hp
    exact hne (kraus_eq_zero_of_eigen ((lv0 A M F).slice κ') a hμ
      (mulVec_eigen_of_intertwine hWi (mulVec_eigen_of_intertwine (hc P hP) hv)) hr m
      (hm.trans hpκ))
  rw [← gram_eq_gBW]
  unfold gramQ
  exact sum_eq_zero fun p hp => by rw [hk p (mem_filter.mp hp).2, star_zero, zero_mul]

/-- **Live characters off the bad leaves, right**: a live record character whose raw Heisenberg
operator commutes with every Pauli operator on the bad leaves of the second run multiplies the
Gram matrix of the two runs on the right by its value. -/
theorem gBW_mul_heisR_of_commute (κ' : (compW A M F).C.L → Bool) (n : ℕ)
    {Φ' : Finset (jlevelW (compMagic A M F) n).B.L}
    (hΦ' : jbadToW (compMagic A M F) n Φ' ⊆ leafW A M F)
    {N N' : (jlevelW (compMagic A M F) n).B.L → Bool →
      Matrix ((jlevelW (compMagic A M F) n).B.Q → F2)
        ((jlevelW (compMagic A M F) n).B.Q → F2) ℂ}
    (hN' : N' ∈ Frames ((lvn A M F n).slice κ') Φ') (a : (compW A M F).C.L → Bool)
    (ha : ((lv0 A M F).slice κ').heis 0 a ≠ none)
    (hc : ∀ P : Fr (Rm × F.Lv), (∀ r, r ∉ leafBad A M F n Φ' → P.1 r = 0 ∧ P.2 r = 0) →
      heisR A M F κ' a * pmat P.1 P.2 = pmat P.1 P.2 * heisR A M F κ' a)
    (κ : (compW A M F).C.L → Bool) :
    gBW A M F κ' n N N' κ * heisR A M F κ' a = (chiR a κ : ℂ) • gBW A M F κ' n N N' κ := by
  obtain ⟨-, hWh, -⟩ := heisR_live A M F κ' a ha
  have h := congrArg conjTranspose
    (heisR_mul_gBW_of_commute A M F κ' n hΦ' (N' := N) hN' a ha hc κ)
  rw [conjTranspose_mul, gBW_conjTranspose, hWh, conjTranspose_smul, gBW_conjTranspose] at h
  rw [h, Complex.star_def, Complex.conj_ofReal]

end QHam
