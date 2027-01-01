/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Magic.DistillTower
import FTQCLean.FT.Tower.Magic.InjectedOutput
import FTQCLean.FT.Tower.Codes.PhaseCode

/-!
# The output state of the Steane tower with distilled magic states

`FTQCLean.FT.Tower.Magic.DistillTower` runs a Clifford circuit with feed-forward on magic states
that are distilled inside the tower, and describes its outcome distribution. Here the circuit (the
*consumer*) has outputs that are not measured, and the statement is about their state. This is what
a factory needs whose output is used in another computation.

## Main statements

* `DistillTower.comp_out`: the factories feed the consumer, without the tower. If the raw magic
  states in every factory have no malignant set of faults, the output is that of the consumer on
  perfect magic states `|T⟩`, on every branch of the factories.
* `DistillTower.Consumer`: a circuit with magic qubits and with outputs.
* `DistillTower.Consumer.distilled`: the factories and the consumer as a circuit of the kind
  `STower.InjCircuit`, with the raw magic states as its input.
* `DistillTower.Consumer.distilled_out` (**the output of the tower with distilled magic states**):
  if the locations that fail at the level `k` contain no set of `DistillTower.malSet`, the corrected
  output is a mixture of outputs of the consumer on perfect magic states, each with a Pauli error.
  The weights sum to one. An output has an error only if there is a fault next to it.

The probability of the bad cases is bounded in `FTQCLean.FT.Tower.Magic.DistilledNoise`.

## Restrictions

* Pauli faults that are fixed before the circuit runs.
* The classical computation has no faults and takes no time.
* The waits that the tower needs are not listed as locations.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 13.2–13.4 and 14.7; *Fault-Tolerant Quantum Computation with Constant
Overhead*, `arXiv:1310.2984v3`, Section 5. The sources do not write out this statement.
-/

open Finset Matrix

open scoped ComplexOrder

namespace DistillTower

open CSSTower HTower STower ATower MTower MagicTwirl GateTeleportation
  DistillCircuit

section Pure

variable {Out : Type}

/-- **The output on a pure input, branch by branch**, with any weight `f` of the records and with
the gates chosen on the record. -/
theorem sum_outValI_pure (C : STower.Circuit Out) (h p : (C.L → Bool) → C.L → Bool)
    (f : (C.L → Bool) → ℂ) (F : C.L → Fault) (w : PV C.Q)
    {ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ} (ψ : (C.Q → F2) → ℂ)
    (hρ : ρ = vecMulVec ψ (star ψ)) :
    ∑ κ, f κ * (reflag C (h κ) (p κ) fun _ => ()).outValI ρ F w κ =
      ∑ m, f (qrec C.basis F C.prog m) *
        (star (skprod C.basis (h (qrec C.basis F C.prog m)) (p (qrec C.basis F C.prog m))
          C.dg F C.prog m *ᵥ ψ) ⬝ᵥ (pmat4 w *ᵥ
            (skprod C.basis (h (qrec C.basis F C.prog m)) (p (qrec C.basis F C.prog m))
              C.dg F C.prog m *ᵥ ψ))) := by
  subst hρ
  have e : ∀ κ, (reflag C (h κ) (p κ) fun _ => ()).outValI (vecMulVec ψ (star ψ)) F w κ =
      ∑ m, if qrec C.basis F C.prog m = κ then
        trace (vecMulVec ψ (star ψ) * ((skprod C.basis (h κ) (p κ) C.dg F C.prog m)ᴴ *
          pmat4 w * skprod C.basis (h κ) (p κ) C.dg F C.prog m)) else 0 := fun κ => rfl
  simp only [e, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  rw [sum_ite_eq, ite_eq_left (mem_univ _), Matrix.vecMulVec_mul, Matrix.trace_vecMulVec,
    dotProduct_comm, ← dotProduct_mulVec, Matrix.star_mulVec, ← dotProduct_mulVec,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]

end Pure

section Product

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out)
  (M : MInj.MagicIn A Rm)

/-- An operator on the qubits of the consumer, seen on the composite. -/
theorem pmat4_inl {Q Z : Type} [Fintype Q] [DecidableEq Q] [Fintype Z] [DecidableEq Z]
    {I : Type} {o : I → Q} (ho : Function.Injective o) (a a' : I → Bool) :
    pmat4 (opI (fun i => (Sum.inl (o i) : Q ⊕ Z)) a a') = liftM Sum.inl (pmat4 (opI o a a')) := by
  have h : ∀ a : I → Bool, toF (Function.extend (fun i => (Sum.inl (o i) : Q ⊕ Z)) a
      fun _ => false) = Function.extend Sum.inl (toF (Function.extend o a fun _ => false)) 0 := by
    intro a
    have ho' : Function.Injective fun i => (Sum.inl (o i) : Q ⊕ Z) :=
      Sum.inl_injective.comp ho
    funext x
    rcases x with q | z
    · rw [Sum.inl_injective.extend_apply]
      by_cases hq : ∃ i, o i = q
      · obtain ⟨i, rfl⟩ := hq
        exact congrArg F2.ofBool ((ho'.extend_apply a _ i).trans (ho.extend_apply a _ i).symm)
      · exact congrArg F2.ofBool ((Function.extend_apply' _ _ _ fun ⟨i, hi⟩ =>
          hq ⟨i, Sum.inl_injective hi⟩).trans (Function.extend_apply' a (fun _ => false) q hq).symm)
    · rw [Function.extend_apply' _ _ _ fun ⟨q, e⟩ => Sum.inl_ne_inr e]
      exact congrArg F2.ofBool (Function.extend_apply' _ _ _ fun ⟨i, e⟩ => Sum.inl_ne_inr e)
  unfold pmat4 opI
  rw [liftM_smul, liftM_pmat Sum.inl_injective, h, h]

omit [DecidableEq Rm] in
/-- **The output of a branch**: the output of the consumer on `|T⟩`, times the squared norm of the
factory part. -/
theorem dot_branch {Z : Type} [Fintype Z] [DecidableEq Z]
    (K : Matrix (A.C.Q → F2) (A.C.Q → F2) ℂ) (w : (A.C.Q ⊕ Z → F2) → ℂ)
    (hT : ∀ r, FacT w (.inl (M.ι r))) (hz : ∀ q, (∀ r, M.ι r ≠ q) → ZeroAt w (.inl q))
    (N : Matrix (A.C.Q → F2) (A.C.Q → F2) ℂ) :
    star (liftM Sum.inl K *ᵥ w) ⬝ᵥ (liftM Sum.inl N *ᵥ (liftM Sum.inl K *ᵥ w)) =
      ((∑ y : Z → F2, ‖w (Sum.elim (0 : A.C.Q → F2) y) / ∏ _r : Rm, magicStateT 0‖ ^ 2 : ℝ) : ℂ) *
        (star (K *ᵥ phiT M.ι) ⬝ᵥ (N *ᵥ (K *ᵥ phiT M.ι))) := by
  rw [Matrix.mulVec_mulVec, ← liftM_mul Sum.inl_injective, Matrix.mulVec_mulVec]
  simp only [dotProduct, Pi.star_apply, branch_prod A M _ w hT hz]
  rw [MagicRealize.sum_sumArrow, mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [Complex.ofReal_sum, sum_mul]
  refine sum_congr rfl fun y _ => ?_
  have e1 : (Sum.elim u y ∘ Sum.inl : A.C.Q → F2) = u := rfl
  have e2 : (Sum.elim u y ∘ Sum.inr : Z → F2) = y := rfl
  rw [e1, e2, star_mul', Complex.ofReal_pow, ← Complex.conj_mul']
  simp only [Complex.star_def]
  ring

end Product

section Comp

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out)
  (M : MInj.MagicIn A Rm) (F : Fac)

/-- **The branch of the composite with faults on its input waits only**: the waits, the factories,
then the consumer. -/
theorem waits_branch (E : (Rm × F.Lv) ⊕ (comp A M F).C.L → Fault) (hE : ∀ l, E (.inr l) = 0)
    (m : (Rm × F.Lv) ⊕ (comp A M F).C.L → Bool) :
    skprod (wBasis A M F)
        (Sum.elim (fun _ => false) ((comp A M F).had (wRec A M F E m ∘ Sum.inr)))
        (Sum.elim (fun _ => false) ((comp A M F).ph (wRec A M F E m ∘ Sum.inr)))
        (Sum.elim (fun _ => false) (comp A M F).C.dg) E (wProg A M F) m *ᵥ
          phiT (leafQ A M F) =
      if m ∘ Sum.inl = 0 then liftM Sum.inl (consK A (m ∘ Sum.inr ∘ Sum.inr)) *ᵥ
        facState A M F (m ∘ Sum.inr ∘ Sum.inl) (uE A M F E *ᵥ phiT (leafQ A M F)) else 0 := by
  rw [waits_split A M F E hE]
  split_ifs with h
  · rw [wRec_inr' A M F E hE m, h]
    exact comp_branch A M F (m ∘ Sum.inr) (uE A M F E *ᵥ phiT (leafQ A M F))
  · rw [waits_skprod_ne A M F E _ h, Matrix.zero_mulVec, Matrix.mulVec_zero]

/-- `waits_branch`, for the test operator `N`. -/
theorem waits_dot (E : (Rm × F.Lv) ⊕ (comp A M F).C.L → Fault) (hE : ∀ l, E (.inr l) = 0)
    (m : (Rm × F.Lv) ⊕ (comp A M F).C.L → Bool)
    (N : Matrix ((comp A M F).C.Q → F2) ((comp A M F).C.Q → F2) ℂ) :
    star (skprod (wBasis A M F)
        (Sum.elim (fun _ => false) ((comp A M F).had (wRec A M F E m ∘ Sum.inr)))
        (Sum.elim (fun _ => false) ((comp A M F).ph (wRec A M F E m ∘ Sum.inr)))
        (Sum.elim (fun _ => false) (comp A M F).C.dg) E (wProg A M F) m *ᵥ
          phiT (leafQ A M F)) ⬝ᵥ (N *ᵥ (skprod (wBasis A M F)
        (Sum.elim (fun _ => false) ((comp A M F).had (wRec A M F E m ∘ Sum.inr)))
        (Sum.elim (fun _ => false) ((comp A M F).ph (wRec A M F E m ∘ Sum.inr)))
        (Sum.elim (fun _ => false) (comp A M F).C.dg) E (wProg A M F) m *ᵥ
          phiT (leafQ A M F))) =
      if m ∘ Sum.inl = 0 then
        star (liftM Sum.inl (consK A (m ∘ Sum.inr ∘ Sum.inr)) *ᵥ
          facState A M F (m ∘ Sum.inr ∘ Sum.inl) (uE A M F E *ᵥ phiT (leafQ A M F))) ⬝ᵥ
        (N *ᵥ (liftM Sum.inl (consK A (m ∘ Sum.inr ∘ Sum.inr)) *ᵥ
          facState A M F (m ∘ Sum.inr ∘ Sum.inl) (uE A M F E *ᵥ phiT (leafQ A M F)))) else 0 := by
  rw [waits_branch A M F E hE]
  split_ifs
  · rfl
  · rw [star_zero, zero_dotProduct]

omit [Fintype Rm] [DecidableEq Rm] in
/-- **The outputs have total probability one.** -/
theorem re_sum_outValI {I : Type} {o : I → A.C.Q} (ho : Function.Injective o)
    {ρ : Matrix (A.C.Q → F2) (A.C.Q → F2) ℂ} (hρ : IsDensity ρ) (E : A.C.L → Fault) :
    (∑ κ, (reflag A.C (A.had κ) (A.ph κ) fun _ => ()).outValI ρ E (opI o 0 0) κ).re = 1 := by
  have h := sum_adaptive_recDistI A.C _ _ ρ E A.rk A.causal fun _ => ()
  rw [hρ.trace_eq, Complex.one_re] at h
  rw [Complex.re_sum, ← h]
  refine sum_congr rfl fun κ _ => ?_
  rw [opI_zero ho]
  exact (reflag A.C (A.had κ) (A.ph κ) fun _ => ()).re_outValI_one ρ E κ

/-- The record of the composite, from the branch of the factories and the record of the
consumer. -/
noncomputable def recOf (mf : Rm × F.L → Bool) (s : A.C.L → Bool) :
    (Rm × F.Lv) ⊕ (comp A M F).C.L → Bool :=
  Sum.elim (fun _ => false)
    (Sum.elim (fun x => qrec (fun _ => false) 0 F.prog (fun l => mf (x.1, l)) x.2) s)

theorem wRec_eq (E : (Rm × F.Lv) ⊕ (comp A M F).C.L → Fault) (hE : ∀ l, E (.inr l) = 0)
    (m : (Rm × F.Lv) ⊕ (comp A M F).C.L → Bool) :
    wRec A M F E m = recOf A M F (m ∘ Sum.inr ∘ Sum.inl)
      (qrec A.C.basis 0 A.C.prog (m ∘ Sum.inr ∘ Sum.inr)) := by
  funext l
  rcases l with y | l
  · have h0 : wRec A M F E m = qrec (compW A M F).C.basis 0 (compW A M F).C.prog m := by
      refine qrec_eq_of_meas_zero _ _ _ _ _ fun x hx hm => ?_
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        obtain ⟨r, -, rfl⟩ := List.mem_map.mp hy
        simp [isMeas] at hm
      · obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
        exact hE _
    refine (congrFun h0 _).trans ((qrec_zero _ _ (compW A M F).C.nodup _ _).trans
      (ite_eq_right fun h => ?_))
    obtain ⟨op, hop, hm⟩ := (any_meas_iff _ _).mp h
    rcases List.mem_append.mp hop with hx | hx
    · obtain ⟨y, hy, he⟩ := List.mem_map.mp hx
      obtain ⟨r, -, rfl⟩ := List.mem_map.mp hy
      have h7 : Op.wait (leafQ A M F r) = op := (Prod.ext_iff.1 he).2
      rw [← h7] at hm
      simp [isMeas] at hm
    · obtain ⟨y, -, he⟩ := List.mem_map.mp hx
      exact Sum.inr_ne_inl (Prod.ext_iff.1 he).1
  · refine (congrFun (wRec_inr' A M F E hE m) l).trans ?_
    rcases l with ⟨r, l⟩ | l
    · exact compRec_inl A M F (m ∘ Sum.inr) r l
    · exact compRec_inr A M F (m ∘ Sum.inr) l

/-- The output of the consumer on perfect magic states, branch by branch. -/
theorem sum_outValI_cons {I : Type} {o : I → A.C.Q} (f : (A.C.L → Bool) → ℂ) (a a' : I → Bool) :
    ∑ s, f s * (reflag A.C (A.had s) (A.ph s) fun _ => ()).outValI (MInj.embed M.ι sigmaT) 0
        (opI o a a') s =
      ∑ mc, f (qrec A.C.basis 0 A.C.prog mc) * (star (consK A mc *ᵥ phiT M.ι) ⬝ᵥ
        (pmat4 (opI o a a') *ᵥ (consK A mc *ᵥ phiT M.ι))) := by
  have h1 := embed_sigmaT M.inj
  have h := sum_outValI_pure A.C A.had A.ph f 0 (opI o a a') (phiT M.ι) h1
  exact h

/-- **Factories feeding a consumer, for the output state** (Gottesman, Section 13.4). If the faults
are on the input waits only, and the bad leaves of no factory contain a malignant set, then the
output of the composite is the output of the consumer on perfect magic states, on every branch of
the factories. The branches have weights `c` with sum one. The weight `f` of a record is
arbitrary, so it can contain a correction. -/
theorem comp_out {I : Type} {o : I → A.C.Q} (ho : Function.Injective o)
    (E : (Rm × F.Lv) ⊕ (comp A M F).C.L → Fault) (hE : ∀ l, E (.inr l) = 0)
    (hB : ∀ r, ∀ S ∈ F.mal, ¬ S ⊆ univ.filter fun x => E (.inl (r, x)) ≠ 0) :
    ∃ c : (Rm × F.L → Bool) → ℝ, (∀ mf, 0 ≤ c mf) ∧ ∑ mf, c mf = 1 ∧
      ∀ (f : ((Rm × F.Lv) ⊕ (comp A M F).C.L → Bool) → ℂ) (a a' : I → Bool),
        ∑ κ, f κ * (reflag (compW A M F).C ((compW A M F).had κ) ((compW A M F).ph κ)
          fun _ => ()).outValI (MInj.embed (leafQ A M F) sigmaT) E
            (opI (fun i => (Sum.inl (o i) : A.C.Q ⊕ (Rm × F.Q))) a a') κ =
        ∑ mf, (c mf : ℂ) * ∑ s, f (recOf A M F mf s) *
          (reflag A.C (A.had s) (A.ph s) fun _ => ()).outValI (MInj.embed M.ι sigmaT) 0
            (opI o a a') s := by
  obtain ⟨h1, h2, -⟩ := uE_props A M F E
  set ψ := uE A M F E *ᵥ phiT (leafQ A M F) with hψ
  have hW := facState_facT_zeroAt A M F ψ _ hB h1 h2
  set c : (Rm × F.L → Bool) → ℝ := fun mf => ∑ y : Rm × F.Q → F2,
    ‖facState A M F mf ψ (Sum.elim (0 : A.C.Q → F2) y) / ∏ _r : Rm, magicStateT 0‖ ^ 2 with hc
  have key : ∀ (f : ((Rm × F.Lv) ⊕ (comp A M F).C.L → Bool) → ℂ) (a a' : I → Bool),
        ∑ κ, f κ * (reflag (compW A M F).C ((compW A M F).had κ) ((compW A M F).ph κ)
          fun _ => ()).outValI (MInj.embed (leafQ A M F) sigmaT) E
            (opI (fun i => (Sum.inl (o i) : A.C.Q ⊕ (Rm × F.Q))) a a') κ =
        ∑ mf, (c mf : ℂ) * ∑ s, f (recOf A M F mf s) *
          (reflag A.C (A.had s) (A.ph s) fun _ => ()).outValI (MInj.embed M.ι sigmaT) 0
            (opI o a a') s := by
    intro f a a'
    refine (sum_outValI_pure (compW A M F).C (compW A M F).had (compW A M F).ph f E
      (opI (fun i => (Sum.inl (o i) : A.C.Q ⊕ (Rm × F.Q))) a a') (phiT (leafQ A M F))
        (embed_sigmaT (leafQ_injective A M F))).trans ?_
    simp only [sum_outValI_cons A M]
    refine (sum_congr rfl fun m _ => congrArg₂ (· * ·) (congrArg f (wRec_eq A M F E hE m))
      (waits_dot A M F E hE m _)).trans ?_
    refine (MagicRealize.sum_sumArrow _).trans ((Finset.sum_eq_single
      (0 : Rm × F.Lv → Bool) (fun mw _ hmw => ?_) fun h => absurd (mem_univ _) h).trans ?_)
    · refine sum_eq_zero fun mc _ => ?_
      exact (congrArg (_ * ·) (ite_eq_right (show ¬ mw = 0 from hmw))).trans (mul_zero _)
    · refine (MagicRealize.sum_sumArrow _).trans ?_
      refine sum_congr rfl fun mf _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun mc _ => ?_
      refine (congrArg₂ (· * ·) rfl ((ite_eq_left rfl).trans ((congrArg (fun N => star _ ⬝ᵥ
        (N *ᵥ _)) (pmat4_inl ho a a')).trans (dot_branch A M (consK A mc) _ (hW mf).1 (hW mf).2
          (pmat4 (opI o a a')))))).trans ?_
      exact mul_left_comm _ _ _
  refine ⟨c, fun mf => sum_nonneg fun y _ => sq_nonneg _, ?_, key⟩
  have h4 := congrArg Complex.re (key (fun _ => 1) 0 0)
  have h5 := re_sum_outValI (compW A M F) (o := fun i => (Sum.inl (o i) : A.C.Q ⊕ (Rm × F.Q)))
    (Sum.inl_injective.comp ho) (MInj.isDensity_embed (leafQ_injective A M F) isDensity_sigmaT) E
  have h6 := re_sum_outValI A ho (MInj.isDensity_embed M.inj isDensity_sigmaT) 0
  simp only [one_mul, Complex.re_sum, Complex.re_ofReal_mul] at h4 h5 h6
  have h7 := h5.symm.trans h4
  simpa [h6] using h7.symm

/-! ### The tower over the composite -/

/-- The regions of the outputs of the consumer, in the composite. -/
noncomputable def compRegions {I : Type} {o : I → A.C.Q} (Rg : OutRegions A.C o) :
    OutRegions (compC A M F) fun i => (Sum.inl (o i) : A.C.Q ⊕ (Rm × F.Q)) where
  reg i := Sum.inr '' Rg.reg i
  closed i := by
    refine List.pairwise_append.2 ⟨List.pairwise_of_forall_mem_list fun x hx y _ h => ?_,
      List.pairwise_map.2 ((Rg.closed i).imp fun h h1 h2 => ?_), fun x hx y _ h => ?_⟩
    · obtain ⟨k, -, hx⟩ := List.mem_flatMap.1 hx
      obtain ⟨z, -, rfl⟩ := List.mem_map.1 hx
      obtain ⟨_, -, h⟩ := h
      exact absurd h Sum.inr_ne_inl
    · obtain ⟨_, h1, h3⟩ := h1
      obtain ⟨z, hz, hz'⟩ := h2
      rw [CSSTower.Op.supp_map] at hz hz'
      obtain ⟨z₁, h4, rfl⟩ := List.mem_map.1 hz
      obtain ⟨z₂, h5, h6⟩ := List.mem_map.1 hz'
      exact ⟨_, h (Sum.inr_injective h3 ▸ h1) ⟨z₁, h4, Sum.inl_injective h6 ▸ h5⟩, rfl⟩
    · obtain ⟨k, -, hx⟩ := List.mem_flatMap.1 hx
      obtain ⟨z, -, rfl⟩ := List.mem_map.1 hx
      obtain ⟨_, -, h⟩ := h
      exact absurd h Sum.inr_ne_inl
  disjoint i j h := (Set.disjoint_image_iff Sum.inr_injective).2 (Rg.disjoint i j h)
  only i j y hy hr ho := by
    obtain ⟨l, h1, h2⟩ := hr
    rcases List.mem_append.1 hy with hy | hy
    · obtain ⟨k, -, hx⟩ := List.mem_flatMap.1 hy
      obtain ⟨z, -, rfl⟩ := List.mem_map.1 hx
      exact absurd h2 Sum.inr_ne_inl
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      rw [CSSTower.Op.supp_map] at ho
      obtain ⟨z, hz, h3⟩ := List.mem_map.1 ho
      exact Rg.only i j x hx (Sum.inr_injective h2 ▸ h1) (Sum.inl_injective h3 ▸ hz)
  last i := Sum.inr (Rg.last i)
  last_mem i := ⟨_, Rg.last_mem i, rfl⟩
  last_spec i := by
    obtain ⟨A₁, B₁, h1, h2, l, h3⟩ := Rg.last_spec i
    let g : A.C.L × Op A.C.Q → ((Rm × F.L) ⊕ A.C.L) × Op (A.C.Q ⊕ (Rm × F.Q)) :=
      fun x => (.inr x.1, x.2.map Sum.inl Sum.inl_injective)
    refine ⟨(List.finRange (Fintype.card Rm)).flatMap (facBlk A M F) ++ A₁.map g, B₁.map g, ?_,
      fun y hy h => ?_, Sum.inr l, List.mem_append_right _ (List.mem_map.2 ⟨_, h3, rfl⟩)⟩
    · change _ = _ ++ A.C.prog.map g
      rw [← h1, List.map_append, List.append_assoc]
      rfl
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      rw [CSSTower.Op.supp_map] at h
      obtain ⟨z, hz, h4⟩ := List.mem_map.1 h
      exact h2 x hx (Sum.inl_injective h4 ▸ hz)
  plain := Rg.plain

end Comp

section Tower

/-- **A consumer of magic states with outputs**: a Clifford circuit with feed-forward and magic
qubits, some of whose qubits are not measured. -/
structure Consumer (Rm I : Type) where
  /-- The circuit. -/
  A : FCircuit Unit
  /-- The magic qubits. -/
  M : MInj.MagicIn A Rm
  /-- The outputs. -/
  o : I → A.C.Q
  oinj : Function.Injective o
  /-- The regions of the outputs. -/
  regs : OutRegions A.C o
  sep : ∀ i r, o i ≠ M.ι r
  /-- The last wait of an output is not a gate. -/
  plain : ∀ κ i, A.had κ (regs.last i) = false ∧ A.ph κ (regs.last i) = false
  /-- The correction of the outputs, from the record. -/
  cor : (A.C.L → Bool) → (I → Bool) × (I → Bool)

variable {Rm I : Type} [Fintype Rm] [DecidableEq Rm] [Fintype I] [DecidableEq I]
  (D : Consumer Rm I) (F : Fac)

omit [Fintype Rm] [DecidableEq Rm] [Fintype I] [DecidableEq I] in
theorem sum_diag {L : Type} [Fintype L] [DecidableEq L] (κ : L → Bool) (g h : (L → Bool) → ℂ) :
    ∑ s, (if s = κ then g s else 0) * h s = g κ * h κ := by
  simp

/-- **The output of the consumer on perfect magic states** `|T⟩`, without faults, on the record `s`,
tested by the Pauli operator with the words `a`, `a'`. It is not corrected. -/
noncomputable def Consumer.ideal (a a' : I → Bool) (s : D.A.C.L → Bool) : ℂ :=
  (reflag D.A.C (D.A.had s) (D.A.ph s) fun _ => ()).outValI (MInj.embed D.M.ι sigmaT) 0
    (opI D.o a a') s

/-- **The consumer with distilled magic states**, as a circuit with outputs: a factory for every
magic qubit, then the consumer. The input is on the leaves of the factories. -/
noncomputable def Consumer.distilled : InjCircuit (Rm × F.Lv) I (compW D.A D.M F).rk :=
  InjCircuit.ofMagic (compMagic D.A D.M F) (fun i => (Sum.inl (D.o i) : D.A.C.Q ⊕ (Rm × F.Q)))
    (Sum.inl_injective.comp D.oinj)
    ((compRegions D.A D.M F D.regs).preCat (MInj.waitPre (leafQ D.A D.M F)))
    (fun i _ h => gr_ne_inl D.A D.M F (fun r h' => D.sep i r h'.symm) h.symm)
    (fun κ i => D.plain (κ ∘ Sum.inr ∘ Sum.inr) i) fun s => D.cor (s ∘ Sum.inr ∘ Sum.inr)

/-- **The output state of the tower with distilled magic states.** Take the level `k` of the tower
over the factories and the consumer, with raw magic states injected at every level. If the locations
that fail contain no malignant set, then the output, corrected as the record says, is a mixture of
outputs of the consumer on **perfect** magic states, each with a Pauli error. The weights `c` are
those of the branches of the factories, with sum one. The error of the output `i` is zero unless
there is a fault next to it (`InjCircuit.hit`); this does not depend on the record. -/
theorem Consumer.distilled_out (k : ℕ)
    {Φ : Finset ((D.distilled F).tower k).C.L}
    {E : ((D.distilled F).tower k).C.L → Fault} (hF : ∀ s, s ∉ Φ → E s = 0)
    (hm : ∀ S ∈ malSet D.A D.M F, ¬ S ⊆ (D.distilled F).fail k Φ) :
    ∃ (c : (Rm × F.L → Bool) → ℝ)
      (e : (Rm × F.L → Bool) → (D.A.C.L → Bool) → (I → Bool) × (I → Bool)),
      (∀ mf, 0 ≤ c mf) ∧ ∑ mf, c mf = 1 ∧
      (∀ mf s i, ¬ (D.distilled F).hit i k Φ →
        (e mf s).1 i = false ∧ (e mf s).2 i = false) ∧
      ∀ a a' : I → Bool,
        ∑ r, ((D.distilled F).tower k).physVal sigmaT E a a' r =
          ∑ mf, (c mf : ℂ) * ∑ s, F2.sign ℂ (F2.ofBool (sgnI (e mf s + D.cor s) a a')) * D.ideal a
            a' s := by
  classical
  obtain ⟨G, e, h1, h0, h2, -, h3⟩ := (D.distilled F).tower_out
    isDensity_sigmaT k hF
  obtain ⟨E₀, hconst, hE, hB⟩ := faults_good D.A D.M F h1
    (fun κ κ' y => h0 κ κ' (.inl y) fun i hi => absurd hi (Nat.not_lt_zero _)) hm
  obtain ⟨c, h4, h5, h6⟩ := comp_out D.A D.M F D.oinj E₀ hE hB
  refine ⟨c, fun mf s => e (recOf D.A D.M F mf s), h4, h5, fun mf s i hi => h2 _ i hi,
    fun a a' => ?_⟩
  refine (h3 a a').trans (Eq.trans (sum_congr rfl fun κ _ => ?_) (h6 (fun κ =>
    F2.sign ℂ (F2.ofBool (sgnI (e κ + D.cor (κ ∘ Sum.inr ∘ Sum.inr)) a a'))) a a'))
  rw [hconst κ]
  refine (congrArg (F2.sign ℂ (F2.ofBool (sgnI (e κ) a a')) * ·) (sum_diag κ _ _)).trans ?_
  refine (mul_assoc _ _ _).symm.trans (congrArg (· * _) ?_)
  rw [sgnI_add, bf_add, F2.sign_add]
  rfl

end Tower

end DistillTower
