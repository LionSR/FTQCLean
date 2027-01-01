/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.ThresholdSurface
import FTQCLean.FT.Universal.IdealTail
import FTQCLean.FT.Universal.Program.ResetState
import FTQCLean.FT.Universal.Program.Translate

/-!
# The logical level: noise with two rates on the program of a distilled circuit

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Sections 13.4 and 13.5
(distillation of magic states prepared by noisy injections) and eq. (14.59).

On the program of a consumer circuit fed by distillation factories, noise of rate `q` at the
preparations of the raw magic states and of rate `δ` at every other location gives an outcome
distribution within `N δ + √X + X / 2` of the ideal law of the consumer on perfect magic states,
`N` the number of locations and `X = |R| 105 ^ (2 ^ r - 1) q ^ (2 ^ r)` the bound of `r` rounds
of distillation. The faults outside the injections are removed by a union bound; the faulty
injections leave raw magic states entangled with the environment, which the distillation
analysis `QDistill.comp_statDist_le_mix` covers. One persistent environment may be shared by all the
locations (Definition 14.1, `CMCircuit.noisySharedAny`); block-local faults are a case.

## Main statements

* `FProg.injKind_prog_iff`: the injections of the program are the resets of its magic qubits.
* `FProg.exists_out_eq_adaptLaw`: a realization with faults at injections only.
* `FProg.wgt_eq_zero_of_facT`: a leaf in `|T⟩` has no weight out of `|T⟩`.
* `FProg.statDist_prog_comp_le_of_confined`: the bound for noise confined to the injections, whose
  faults may act on several raw magic states.
* `FProg.statDist_prog_comp_le`: the bound.
* `FProg.statDist_prog_depth_le_shared`, `FProg.statDist_prog_depth_le`,
  `FProg.statDist_prog_of_profileReduces`: the bound with `r` rounds of distillation, for the noise
  on the program, with one shared environment or block-local, and for the noise on a circuit that
  reduces to it.
-/

open Finset Matrix
open scoped Kronecker

namespace HilbertMB

namespace MemTower

namespace FProg

open HilbertStrip CSSTower MTower MInj DistillTower

variable {Out : Type}

/-- **The body of the program has no injection.** -/
theorem not_isInj_bodyKs (B : FCircuit Out) : ∀ a ∈ bodyKs B, ¬ a.IsInj := by
  intro a ha
  obtain ⟨⟨l, op⟩, -, hx⟩ := List.mem_flatMap.mp ha
  cases op with
  | prep q =>
    obtain rfl : a = .prep (.inl q) := by simpa [trOp] using hx
    exact id
  | cnot c d h =>
    obtain rfl : a = .cx (.inl c) (.inl d) := by simpa [trOp] using hx
    exact id
  | meas q =>
    have ha' : a = .cx (.inl q) (.inr (some l)) ∨ a = .measZ (.inr (some l)) := by
      simpa [trOp] using hx
    rcases ha' with rfl | rfl <;> exact id
  | wait q =>
    simp only [trOp] at hx
    split_ifs at hx <;> obtain rfl := List.mem_singleton.mp hx <;> exact id

/-- **The injections of the list of the program** are the resets of the qubits of `J`. -/
theorem isInj_kindOfList_progKs_iff (B : FCircuit Out) (J : Finset B.C.Q) (n : ℕ) :
    (kindOfList (.inr none) (progKs B J) n).IsInj ↔
      ∃ q ∈ J, n = resetLoc (Sum.inl q : UQ B) := by
  set J' : Finset (UQ B) := J.map ⟨Sum.inl, Sum.inl_injective⟩ with hJ'
  have hp : progKs B J = resetKs J' ++ bodyKs B := rfl
  rw [kindOfList, hp]
  by_cases hj : n < Fintype.card (UQ B)
  · have hl : n < (resetKs J').length := by rw [length_resetKs]; exact hj
    rw [List.getD_eq_getElem _ _ (by rw [List.length_append]; omega),
      List.getElem_append_left hl]
    simp only [resetKs, List.getElem_map, resetK]
    constructor
    · intro h
      split_ifs at h with hm
      · obtain ⟨q, hq, e⟩ := Finset.mem_map.mp hm
        refine ⟨q, hq, ?_⟩
        rw [resetLoc, show (Sum.inl q : UQ B) = _ from e,
          @List.Nodup.idxOf_getElem _ instBEqOfDecidableEq _ _ (Finset.nodup_toList _)]
      · exact h.elim
    · rintro ⟨q, hq, rfl⟩
      have hl' : resetLoc (Sum.inl q : UQ B) < (Finset.univ : Finset (UQ B)).toList.length := by
        rw [Finset.length_toList, Finset.card_univ]; exact hj
      have : (Finset.univ : Finset (UQ B)).toList[resetLoc (Sum.inl q : UQ B)] = Sum.inl q :=
        @List.getElem_idxOf _ instBEqOfDecidableEq _ _ _ _
      rw [this]
      split_ifs with hm
      · trivial
      · exact hm (Finset.mem_map_of_mem _ hq)
  · constructor
    · intro h
      by_cases hb : n < (resetKs J' ++ bodyKs B).length
      · rw [List.getD_eq_getElem _ _ hb,
          List.getElem_append_right (by rw [length_resetKs]; omega)] at h
        exact (not_isInj_bodyKs B _ (List.getElem_mem _) h).elim
      · rw [List.getD_eq_default _ _ (not_lt.mp hb)] at h
        exact h.elim
    · rintro ⟨q, -, rfl⟩
      exact absurd (resetLoc_lt _) hj

/-- **The injections of the program** are the resets of the qubits of `J`. -/
theorem injKind_prog_iff (B : FCircuit Out) (J : Finset B.C.Q)
    (j : Fin ((progKs B J).length + 2)) :
    (prog B J).injKind j = true ↔ ∃ q ∈ J, (j : ℕ) = resetLoc (Sum.inl q : UQ B) := by
  rw [QSpec.injKind, decide_eq_true_iff]
  exact isInj_kindOfList_progKs_iff B J j

/-- **Distinct qubits have their resets at distinct positions.** -/
theorem resetLoc_injective {Q : Type} [Fintype Q] [DecidableEq Q] :
    Function.Injective (resetLoc : Q → ℕ) := fun a _ h =>
  (@List.idxOf_inj _ instBEqOfDecidableEq _ _ _ _ (Finset.mem_toList.mpr (mem_univ a))).1 h

/-- The reset of a qubit acts on this qubit only. -/
theorem blk_prog_resetLoc (B : FCircuit Out) (J : Finset B.C.Q) {x : UQ B}
    {j : Fin ((progKs B J).length + 2)} (hj : (j : ℕ) = resetLoc x) :
    (prog B J).layout.blk j = {x} := by
  have hl : (j : ℕ) < (univ : Finset (UQ B)).toList.length := by
    rw [hj]
    simpa using resetLoc_lt x
  have h1 : (kindOfList (.inr none) (progKs B J) j).supp = {(univ : Finset (UQ B)).toList[j.val]} :=
    (congrArg QK.supp (kindOfList_resetKs _ _ _ hl)).trans (supp_resetK _ _)
  refine Eq.trans h1 (congrArg _ ?_)
  simp only [hj, getElem_resetLoc]

/-- **The outcome distribution is additive** in the classical-quantum state. -/
theorem lawK_sum {Q : Type} [Fintype Q] [DecidableEq Q] [DecidableEq Out]
    (read : (Q → F2) → (Q → F2) → Out) {ι : Type*} (s : Finset ι)
    (ρ : ι → (Q → F2) → Matrix (Q → F2) (Q → F2) ℂ) :
    lawK read (∑ k ∈ s, ρ k) = ∑ k ∈ s, lawK read (ρ k) := by
  funext o
  simp only [lawK, Finset.sum_apply, Matrix.sum_apply, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_comm]

/-- A single-memory state of a sum is the sum of the single-memory states. -/
theorem pi_single_sum {X M : Type} [DecidableEq X] [AddCommMonoid M] {ι : Type*}
    (s : Finset ι) (x : X) (f : ι → M) :
    (Pi.single x (∑ k ∈ s, f k) : X → M) = ∑ k ∈ s, Pi.single x (f k) := by
  funext y
  simp only [Finset.sum_apply, Pi.single_apply]
  split_ifs <;> simp

/-- **Lifting a vector to the qubits of the program keeps its squared norm.** -/
theorem sum_norm_sq_liftQ (B : FCircuit Out) (ψ : (B.C.Q → F2) → ℂ) :
    ∑ τ, ‖liftQ B ψ τ‖ ^ 2 = ∑ σ, ‖ψ σ‖ ^ 2 := by
  rw [← (Equiv.sumArrowEquivProdArrow B.C.Q (Option B.C.L) F2).symm.sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_eq_single 0]
  · simp only [liftQ, Equiv.sumArrowEquivProdArrow, Function.comp_def]
    simp [Pi.zero_def]
  · intro c _ hc
    simp only [liftQ, Equiv.sumArrowEquivProdArrow, Function.comp_def]
    simp [hc]
  · simp

/-- **A realization of the program whose faults are all at injections**, with one environment shared
by all locations, the fault at the injection `j` acting on a set `S j` of qubits of `J`, has the
outcome distribution of the circuit on a mixture of vectors of total weight `1`, with every qubit
outside `J` in `|0⟩` and every qubit of `J` whose injection is not faulty and on which no fault acts
in the magic state. -/
theorem exists_out_eq_adaptLaw [DecidableEq Out] (B : FCircuit Out) (hB : Plain B)
    (J : Finset B.C.Q) {E : Type} [Fintype E] [DecidableEq E]
    {F : Finset (Fin ((progKs B J).length + 2))} (r : (prog B J).circuit.ViewRealization E F)
    {S : Fin ((progKs B J).length + 2) → Finset (UQ B)}
    (hr : ∀ j ∈ F, ∀ m k, ∀ u u' : E, Matrix.IsSupportedOn (X := fun _ : UQ B => F2)
      (fun σ τ => r.op j ((prog B J).circuit.gate j m) k (σ, u) (τ, u')) (S j))
    (hF : ∀ j ∈ F, (prog B J).injKind j = true)
    (hS : ∀ j ∈ F, S j ⊆ J.map ⟨Sum.inl, Sum.inl_injective⟩) :
    ∃ (n : ℕ) (ψ : Fin n → (B.C.Q → F2) → ℂ),
      r.out = B.adaptLaw (∑ k, vecMulVec (ψ k) (star (ψ k))) ∧
      ∑ k, ∑ τ, ‖ψ k τ‖ ^ 2 = 1 ∧
      (∀ q ∉ J, ∀ k, ZeroAt (ψ k) q) ∧
      ∀ q ∈ J, (∀ j ∈ F, (j : ℕ) ≠ resetLoc (Sum.inl q : UQ B) ∧ Sum.inl q ∉ S j) →
        ∀ k, FacT (ψ k) q := by
  set J' : Finset (UQ B) := J.map ⟨Sum.inl, Sum.inl_injective⟩ with hJ'
  obtain ⟨n, ψ', hst, hn, hψ'⟩ := exists_resetState_shared (Sum.inr none) J' (bodyKs B)
    (valid_progKs B J) (fun m _ => B.C.readout (recOf B m)) r hr
  have hfault : ∀ j ∈ F, ∃ q ∈ J, (j : ℕ) = resetLoc (Sum.inl q : UQ B) :=
    fun j hj => (injKind_prog_iff B J j).1 (hF j hj)
  have hfree : ∀ x : UQ B, x ∉ J' → ∀ j ∈ F, (j : ℕ) ≠ resetLoc x := by
    intro x hx j hj e
    obtain ⟨q, hq, e'⟩ := hfault j hj
    exact hx (resetLoc_injective (e.symm.trans e') ▸ Finset.mem_map_of_mem _ hq)
  have hzero : ∀ x : UQ B, x ∉ J' → ∀ k, ZeroAt (ψ' k) x := fun x hx =>
    (hψ' x (hfree x hx) fun j hj _ h => hx (hS j hj h)).1 hx
  let ψ : Fin n → (B.C.Q → F2) → ℂ := fun k σ => ψ' k (Sum.elim σ 0)
  have hlift : ∀ k, ψ' k = liftQ B (ψ k) := by
    intro k
    funext τ
    simp only [liftQ, ψ]
    split_ifs with h
    · congr 1
      funext x
      cases x with
      | inl a => rfl
      | inr b => exact congrFun h b
    · obtain ⟨b, hb⟩ : ∃ b, τ (Sum.inr b) ≠ 0 := by
        by_contra hc
        push Not at hc
        exact h (funext hc)
      exact hzero (Sum.inr b) (by simp [hJ']) k τ hb
  refine ⟨n, ψ, ?_, ?_, ?_, ?_⟩
  · have ht := QSpec.out_ofList_of_tail (Sum.inr none) (progKs B J) (valid_progKs B J)
      (fun m _ => B.C.readout (recOf B m)) r (Fintype.card (UQ B)) (by
        intro j hj
        obtain ⟨q, -, e⟩ := hfault j hj
        rw [e]
        exact resetLoc_lt _)
    have hd : (progKs B J).drop (Fintype.card (UQ B)) = bodyKs B :=
      List.drop_left' (length_resetKs J')
    obtain ⟨f, hf, hout⟩ : ∃ f, f = Pi.single (0 : UQ B → F2) (∑ k, pureProj (ψ' k)) ∧
        r.out =
          lawK (fun m _ => B.C.readout (recOf B m))
            (runK ((progKs B J).drop (Fintype.card (UQ B))) f) :=
      ⟨_, hst, ht⟩
    rw [hout, hf, hd]
    simp only [hlift]
    rw [pi_single_sum, runK_sum, lawK_sum]
    funext o
    rw [Finset.sum_apply, QDistill.adaptLaw_sum]
    exact Finset.sum_congr rfl fun k _ => congrFun (lawK_runK_bodyKs B hB (ψ k)) o
  · rw [← hn]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hlift k, sum_norm_sq_liftQ]
  · intro q hq k τ hτ
    exact hzero (Sum.inl q) (by simpa [hJ'] using hq) k _ hτ
  · intro q hq hnf k τ
    have h := (hψ' (Sum.inl q) (fun j hj => (hnf j hj).1) fun j hj _ => (hnf j hj).2).2
      (Finset.mem_map_of_mem _ hq) k (Sum.elim τ 0)
    simpa only [ψ, Sum.update_elim_inl] using h

/-- **Updating a leaf of an extension** is extending the updated leaf values. -/
theorem extend_update_leaf {Q Y : Type} [DecidableEq Q] [DecidableEq Y] {ℓ : Y → Q}
    (hℓ : Function.Injective ℓ) (x : Y → F2) (σ : Q → F2) (y : Y) (a : F2) :
    Function.update (Function.extend ℓ x σ) (ℓ y) a =
      Function.extend ℓ (Function.update x y a) σ := by
  funext q
  by_cases hq : ∃ y', ℓ y' = q
  · obtain ⟨y', rfl⟩ := hq
    rw [hℓ.extend_apply]
    by_cases e : y' = y
    · subst e; simp
    · rw [Function.update_of_ne (hℓ.ne e), Function.update_of_ne e, hℓ.extend_apply]
  · rw [Function.extend_apply' _ _ _ hq, Function.update_of_ne fun e => hq ⟨y, e.symm⟩,
      Function.extend_apply' _ _ _ hq]

open GateTeleportation MagicTwirl in
/-- **A leaf in `|T⟩` has no weight out of `|T⟩`.** -/
theorem wgt_eq_zero_of_facT {Q Y : Type} [Fintype Q] [DecidableEq Q] [Fintype Y]
    [DecidableEq Y] {ℓ : Y → Q} (hℓ : Function.Injective ℓ) {v : (Q → F2) → ℂ} {y : Y}
    (h : FacT v (ℓ y)) {β : Y → Bool} (hβ : β y = true) : QDistill.wgt ℓ v β = 0 := by
  have hc : ∀ σ, QDistill.coef ℓ v β σ = 0 := by
    intro σ
    refine (mul_left_inj' (GateTeleportation.magicStateT_ne_zero 0)).1 ?_
    rw [zero_mul, QDistill.coef, Finset.sum_mul]
    let C : ({ j // j ≠ y } → F2) → ℂ := fun z =>
      (∏ y' ∈ univ.erase y, star (tBasis (β y') ((Equiv.funSplitAt y F2).symm (0, z) y'))) *
        v (Function.extend ℓ ((Equiv.funSplitAt y F2).symm (0, z)) σ)
    have key : ∀ x : Y → F2, (∏ y', star (tBasis (β y') (x y'))) *
        v (Function.extend ℓ x σ) * magicStateT 0 =
        (star (tBasis true (x y)) * magicStateT (x y)) *
          C (Equiv.funSplitAt y F2 x).2 := by
      intro x
      have hx : (Equiv.funSplitAt y F2).symm (0, (Equiv.funSplitAt y F2 x).2) =
          Function.update x y 0 := by
        funext j
        by_cases e : j = y
        · subst e; simp
        · simp [Equiv.funSplitAt, e]
      have hf := h.gen (Function.extend ℓ x σ) (x y) 0
      rw [extend_update_leaf hℓ, extend_update_leaf hℓ, Function.update_eq_self] at hf
      simp only [C, hx]
      rw [← Finset.mul_prod_erase univ _ (mem_univ y), hβ, mul_assoc, hf]
      have hp : ∏ y' ∈ univ.erase y, star (tBasis (β y') (Function.update x y 0 y')) =
          ∏ y' ∈ univ.erase y, star (tBasis (β y') (x y')) :=
        Finset.prod_congr rfl fun y' hy' => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hy')]
      rw [hp]
      ring
    simp only [key]
    rw [← (Equiv.funSplitAt y F2).symm.sum_comp, Fintype.sum_prod_type]
    simp only [Equiv.apply_symm_apply]
    have hy : ∀ a z, (Equiv.funSplitAt y F2).symm (a, z) y = a := fun a z => by
      simp [Equiv.funSplitAt]
    simp only [hy, ← Finset.mul_sum, ← Finset.sum_mul]
    have ho := congrArg star (QDistill.tBasis_orth_apply true false)
    simp only [star_sum, star_mul', star_star, Bool.true_eq_false, ite_false, star_zero] at ho
    rw [show ∑ a, star (tBasis true a) * magicStateT a = 0 by
      rw [← ho]; exact Finset.sum_congr rfl fun a _ => rfl, zero_mul]
  simp [QDistill.wgt, hc]

variable {Rm : Type} [Fintype Rm] [DecidableEq Rm] [Fintype Out] [DecidableEq Out]

/-- **The logical bridge for noise confined to the preparations of the raw magic states**
(Gottesman, Sections 13.4 and 13.5): on the program of the consumer `A` with a factory `F` on every
magic qubit, let the fault paths consist of preparations of raw magic states, a fault at the
preparation `j` acting on a set `S j` of raw magic states and on one environment shared by all
locations. If the probability that faults act on all raw magic states of a set is at most `q` to the
number of its elements, the outcome distribution is within `√X + X / 2` of the law of `A` on perfect
magic states, `X = |R| 105 ^ (2 ^ r - 1) q ^ (2 ^ r)`, `r = F.dep`. -/
theorem statDist_prog_comp_le_of_confined (A : FCircuit Out) (M : MagicIn A Rm) (F : Fac)
    (hP : Plain (comp A M F)) {I : Type} [Fintype I] {q : ℝ} (hq : 0 ≤ q)
    {S : Fin ((progKs (comp A M F) (leafSet A M F)).length + 2) → Finset (UQ (comp A M F))}
    (hS : ∀ j, (prog (comp A M F) (leafSet A M F)).injKind j = true →
      S j ⊆ (leafSet A M F).map ⟨Sum.inl, Sum.inl_injective⟩)
    (ν : AdvNoise ((prog (comp A M F) (leafSet A M F)).circuit.noisySharedAny S) I)
    (hpath : ∀ i, ∀ j ∈ ν.path i, (prog (comp A M F) (leafSet A M F)).injKind j = true)
    (hν : ∀ (T : Finset (Rm × F.Lv)) (G : Finset I), (∀ i ∈ G, ∀ y ∈ T, ∃ j ∈ ν.path i,
      (j : ℕ) = resetLoc (Sum.inl (leafQ A M F y) : UQ (comp A M F)) ∨
        Sum.inl (leafQ A M F y) ∈ S j) → ∑ i ∈ G, ν.w i ≤ q ^ T.card) :
    statDist ν.out (A.adaptLaw (embed M.ι sigmaT)) ≤
      √(Fintype.card Rm * (105 ^ (2 ^ F.dep - 1) * q ^ 2 ^ F.dep)) +
        Fintype.card Rm * (105 ^ (2 ^ F.dep - 1) * q ^ 2 ^ F.dep) / 2 := by
  have hex := fun i => @exists_out_eq_adaptLaw Out _ (comp A M F) hP (leafSet A M F)
    (ν.real i).1.1 _ _ _ ((ν.real i).2.val.ofMeets (ν.real i).2.property) S
    (fun j _ m k => (ν.real i).2.property.2 j m k) (hpath i) fun j hj => hS j (hpath i j hj)
  choose n ψ hout hnorm hzero hfac using hex
  let e := Fintype.equivFin (Σ i, Fin (n i))
  let Ψ : Fin (Fintype.card (Σ i, Fin (n i))) → ((comp A M F).C.Q → F2) → ℂ := fun t =>
    ((√(ν.w (e.symm t).1) : ℝ) : ℂ) • ψ (e.symm t).1 (e.symm t).2
  have hsum : ∀ {X : Type} [AddCommMonoid X] (f : (Σ i, Fin (n i)) → X),
      ∑ t, f (e.symm t) = ∑ i, ∑ k, f ⟨i, k⟩ := fun f => by
    rw [e.symm.sum_comp, Fintype.sum_sigma]
  have hc : ∀ i, ‖((√(ν.w i) : ℝ) : ℂ)‖ ^ 2 = ν.w i := fun i => by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (ν.w_nonneg i)]
  have hO : ν.out = (comp A M F).adaptLaw (∑ t, vecMulVec (Ψ t) (star (Ψ t))) := by
    funext x
    rw [QDistill.adaptLaw_sum]
    simp only [Ψ]
    rw [hsum (fun p => (comp A M F).adaptLaw (vecMulVec
      (((√(ν.w p.1) : ℝ) : ℂ) • ψ p.1 p.2) (star (((√(ν.w p.1) : ℝ) : ℂ) • ψ p.1 p.2))) x)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_congr rfl fun k _ => QDistill.adaptLaw_smul_pure _ _ _ _]
    dsimp only
    rw [hc, ← Finset.mul_sum, ← QDistill.adaptLaw_sum]
    exact congrArg (ν.w i * ·) (congrFun (hout i) x)
  have hn : ∑ t, ∑ τ, ‖Ψ t τ‖ ^ 2 = 1 := by
    simp only [Ψ]
    rw [hsum (fun p => ∑ τ, ‖(((√(ν.w p.1) : ℝ) : ℂ) • ψ p.1 p.2) τ‖ ^ 2)]
    dsimp only
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, hc, ← Finset.mul_sum, hnorm,
      mul_one]
    exact ν.w_sum
  have hz : ∀ t q', (∀ r, M.ι r ≠ q') → ZeroAt (Ψ t) (.inl q') := by
    intro t q' hq' τ hτ
    have hnot : (Sum.inl q' : (comp A M F).C.Q) ∉ leafSet A M F := by
      intro hm
      obtain ⟨⟨r, y⟩, -, hy⟩ := Finset.mem_image.mp hm
      simp only [leafQ, gr] at hy
      split_ifs at hy
      exact hq' r (Sum.inl_injective hy)
    simp only [Ψ, Pi.smul_apply, hzero _ _ hnot _ τ hτ, smul_zero]
  have hL : QDistill.LeafStochMix (leafQ A M F) Ψ q := by
    classical
    intro S'
    have hW : ∀ β : Rm × F.Lv → Bool, ∑ t, QDistill.wgt (leafQ A M F) (Ψ t) β =
        ∑ i, ν.w i * ∑ k, QDistill.wgt (leafQ A M F) (ψ i k) β := by
      intro β
      simp only [Ψ]
      rw [hsum (fun p => QDistill.wgt (leafQ A M F) ((((√(ν.w p.1) : ℝ) : ℂ)) • ψ p.1 p.2) β)]
      dsimp only
      simp only [QEnt.wgt_smul, hc, ← Finset.mul_sum]
    have hvan : ∀ i, (¬ ∀ y ∈ S', ∃ j ∈ ν.path i,
        (j : ℕ) = resetLoc (Sum.inl (leafQ A M F y) : UQ (comp A M F)) ∨
          Sum.inl (leafQ A M F y) ∈ S j) → ∀ β : Rm × F.Lv → Bool, (∀ y ∈ S', β y = true) →
        ∑ k, QDistill.wgt (leafQ A M F) (ψ i k) β = 0 := by
      intro i hi β hβ
      push Not at hi
      obtain ⟨y, hy, hfree⟩ := hi
      refine Finset.sum_eq_zero fun k _ => ?_
      exact wgt_eq_zero_of_facT (leafQ_injective A M F)
        (hfac i _ (Finset.mem_image_of_mem _ (mem_univ y)) hfree k) (hβ y hy)
    calc ∑ β with ∀ y ∈ S', β y = true, ∑ t, QDistill.wgt (leafQ A M F) (Ψ t) β
        = ∑ β with ∀ y ∈ S', β y = true, ∑ i with ∀ y ∈ S', ∃ j ∈ ν.path i,
            (j : ℕ) = resetLoc (Sum.inl (leafQ A M F y) : UQ (comp A M F)) ∨
              Sum.inl (leafQ A M F y) ∈ S j,
            ν.w i * ∑ k, QDistill.wgt (leafQ A M F) (ψ i k) β := by
          refine Finset.sum_congr rfl fun β hβ => ?_
          rw [hW, Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs with h
          · rfl
          · rw [hvan i h β (Finset.mem_filter.mp hβ).2, mul_zero]
      _ ≤ ∑ β, ∑ i with ∀ y ∈ S', ∃ j ∈ ν.path i,
            (j : ℕ) = resetLoc (Sum.inl (leafQ A M F y) : UQ (comp A M F)) ∨
              Sum.inl (leafQ A M F y) ∈ S j,
            ν.w i * ∑ k, QDistill.wgt (leafQ A M F) (ψ i k) β :=
          Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun β _ _ =>
            Finset.sum_nonneg fun i _ => mul_nonneg (ν.w_nonneg i)
              (Finset.sum_nonneg fun k _ => QDistill.wgt_nonneg _ _)
      _ = ∑ i with ∀ y ∈ S', ∃ j ∈ ν.path i,
            (j : ℕ) = resetLoc (Sum.inl (leafQ A M F y) : UQ (comp A M F)) ∨
              Sum.inl (leafQ A M F y) ∈ S j, ν.w i := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.mul_sum, Finset.sum_comm]
          simp only [← QDistill.sum_norm_sq_eq_sum_wgt (leafQ_injective A M F), hnorm, mul_one]
      _ ≤ q ^ S'.card := hν S' _ fun i hi => (Finset.mem_filter.1 hi).2
  rw [hO]
  exact QDistill.comp_statDist_le_mix A M F Ψ hn hz hq hL

/-- **The logical bridge** (Gottesman, Sections 13.4, 13.5 and eq. (14.59)): on the program of
the consumer `A` with a factory `F` on every magic qubit, adversarial noise of rate at most `q`
at the preparations of the raw magic states and at most `δ` at the other locations gives an
outcome distribution within `N δ + √X + X / 2` of the law of `A` on perfect magic states, `N`
the number of locations and `X = |R| 105 ^ (2 ^ r - 1) q ^ (2 ^ r)`, `r = F.dep`. The faults act on
one environment shared by all locations (Definition 14.1). -/
theorem statDist_prog_comp_le (A : FCircuit Out) (M : MagicIn A Rm) (F : Fac)
    (hP : Plain (comp A M F)) {I : Type} [Fintype I] {q δ : ℝ} (hq : 0 ≤ q) (hδ : 0 ≤ δ)
    (ν : AdvNoise ((prog (comp A M F) (leafSet A M F)).circuit.noisySharedAny
      (prog (comp A M F) (leafSet A M F)).layout.blk) I)
    (hν : ∀ L, ν.rate L ≤
      if (prog (comp A M F) (leafSet A M F)).injKind L = true then q else δ) :
    statDist ν.out (A.adaptLaw (embed M.ι sigmaT)) ≤
      (((progKs (comp A M F) (leafSet A M F)).length + 2 : ℕ) : ℝ) * δ +
        (√(Fintype.card Rm * (105 ^ (2 ^ F.dep - 1) * q ^ 2 ^ F.dep)) +
          Fintype.card Rm * (105 ^ (2 ^ F.dep - 1) * q ^ 2 ^ F.dep) / 2) := by
  let S : Finset (Fin ((progKs (comp A M F) (leafSet A M F)).length + 2)) :=
    univ.filter fun L => (prog (comp A M F) (leafSet A M F)).injKind L = true
  obtain ⟨r₀, -⟩ := CMCircuit.noisyViewAny_realizedIn_noisySharedAny
    (prog (comp A M F) (leafSet A M F)).circuit (prog (comp A M F) (leafSet A M F)).layout.blk
    ⟨Unit, CMCircuit.trivialViewLocalRealization (prog (comp A M F) (leafSet A M F)).gateLocal
      Unit fun _ => ()⟩
  obtain ⟨ν', hpath, hrate, hd⟩ := AdvNoise.exists_confined ν S r₀
  have h1 : statDist ν.out ν'.out ≤
      (((progKs (comp A M F) (leafSet A M F)).length + 2 : ℕ) : ℝ) * δ := by
    refine hd.trans ?_
    calc ∑ L ∈ Sᶜ, ν.rate L ≤ ∑ L ∈ Sᶜ, δ := by
          refine Finset.sum_le_sum fun L hL => ?_
          have h := hν L
          have : (prog (comp A M F) (leafSet A M F)).injKind L ≠ true := by simpa [S] using hL
          simpa [this] using h
      _ ≤ ∑ _L : Fin ((progKs (comp A M F) (leafSet A M F)).length + 2), δ :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => hδ
      _ = _ := by simp
  have hinj : ∀ i, ∀ j ∈ ν'.path i, (prog (comp A M F) (leafSet A M F)).injKind j = true :=
    fun i j hj => by simpa [S] using hpath i hj
  have hlt : ∀ x : UQ (comp A M F),
      resetLoc x < (progKs (comp A M F) (leafSet A M F)).length + 2 := by
    intro x
    have h1 := resetLoc_lt x
    have h2 : Fintype.card (UQ (comp A M F)) ≤ (progKs (comp A M F) (leafSet A M F)).length := by
      rw [progKs, List.length_append, length_resetKs]
      exact Nat.le_add_right _ _
    omega
  let g : Rm × F.Lv → Fin ((progKs (comp A M F) (leafSet A M F)).length + 2) := fun y =>
    ⟨resetLoc (Sum.inl (leafQ A M F y) : UQ (comp A M F)), hlt _⟩
  have hg : Function.Injective g := fun y y' h =>
    leafQ_injective A M F (Sum.inl_injective (resetLoc_injective (Fin.mk.inj_iff.mp h)))
  refine (statDist_triangle _ ν'.out _).trans (add_le_add h1
    (statDist_prog_comp_le_of_confined A M F hP hq (fun j hj => ?_) ν' hinj fun T G hG => ?_))
  · obtain ⟨x, hx, hjx⟩ := (injKind_prog_iff _ _ j).1 hj
    rw [blk_prog_resetLoc _ _ hjx, Finset.singleton_subset_iff]
    exact Finset.mem_map_of_mem _ hx
  · calc _ ≤ ∑ i with T.image g ⊆ ν'.path i, ν'.w i := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i _ _ => ν'.w_nonneg i
          refine Finset.mem_filter.2 ⟨mem_univ i, fun L hL => ?_⟩
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hL
          obtain ⟨j, hj, h⟩ := hG i hi y hy
          have h3 : g y = j := by
            refine Fin.ext (h.elim Eq.symm fun h => ?_)
            obtain ⟨x, -, hjx⟩ := (injKind_prog_iff _ _ j).1 (hinj i j hj)
            rw [blk_prog_resetLoc _ _ hjx, Finset.mem_singleton] at h
            exact (congrArg resetLoc h).trans hjx.symm
          exact h3 ▸ hj
      _ ≤ ∏ L ∈ T.image g, ν'.rate L := ν'.sum_superset_le _
      _ ≤ ∏ _L ∈ T.image g, q := Finset.prod_le_prod₀ (fun L _ => ν'.rate_nonneg L) fun L hL => by
          obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hL
          have hinj : (prog (comp A M F) (leafSet A M F)).injKind (g y) = true :=
            (injKind_prog_iff _ _ _).2 ⟨_, Finset.mem_image_of_mem _ (mem_univ y), rfl⟩
          simpa [hrate, hinj] using hν (g y)
      _ = q ^ T.card := by rw [Finset.prod_const, Finset.card_image_of_injective _ hg]

/-- **The bound with `r` rounds of distillation**, for a consumer with at most `k` magic qubits
whose law on perfect magic states is `D`: noise of rate at most `q` at the preparations of the raw
magic states and at most `δ` at the other locations of the program gives an outcome distribution
within `N δ + √X + X / 2` of `D`, `N` the number of locations and
`X = k 105 ^ (2 ^ r - 1) q ^ (2 ^ r)`. The faults act on one environment shared by all locations
(Definition 14.1). -/
theorem statDist_prog_depth_le_shared (A : FCircuit Out) (M : MagicIn A Rm) (r : ℕ)
    (hP : Plain (comp A M (Fac.depth r))) {D : Out → ℝ}
    (hD : A.adaptLaw (embed M.ι sigmaT) = D) {k : ℕ} (hk : Fintype.card Rm ≤ k)
    {I : Type} [Fintype I] {q δ : ℝ} (hq : 0 ≤ q) (hδ : 0 ≤ δ)
    (ν : AdvNoise
      ((prog (comp A M (Fac.depth r)) (leafSet A M (Fac.depth r))).circuit.noisySharedAny
        (prog (comp A M (Fac.depth r)) (leafSet A M (Fac.depth r))).layout.blk) I)
    (hν : ∀ L, ν.rate L ≤
      if (prog (comp A M (Fac.depth r)) (leafSet A M (Fac.depth r))).injKind L = true then q
        else δ) :
    statDist ν.out D ≤
      (((progKs (comp A M (Fac.depth r)) (leafSet A M (Fac.depth r))).length + 2 : ℕ) : ℝ) * δ +
        (√(k * (105 ^ (2 ^ r - 1) * q ^ 2 ^ r)) + k * (105 ^ (2 ^ r - 1) * q ^ 2 ^ r) / 2) := by
  have h := statDist_prog_comp_le A M (Fac.depth r) hP hq hδ ν hν
  rw [Fac.dep_depth, hD] at h
  have hk' : (Fintype.card Rm : ℝ) ≤ k := Nat.cast_le.2 hk
  have hc : (0 : ℝ) ≤ 105 ^ (2 ^ r - 1) * q ^ 2 ^ r := by positivity
  refine h.trans (add_le_add le_rfl (add_le_add
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hk' hc)) ?_))
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hk' hc) zero_le_two

/-- **The bound with `r` rounds of distillation, block-local faults**, for a consumer with at most
`k` magic qubits whose law on perfect magic states is `D`: noise of rate at most `q` at the
preparations of the raw magic states and at most `δ` at the other locations of the program gives an
outcome distribution within `N δ + √X + X / 2` of `D`, `N` the number of locations and
`X = k 105 ^ (2 ^ r - 1) q ^ (2 ^ r)`. -/
theorem statDist_prog_depth_le (A : FCircuit Out) (M : MagicIn A Rm) (r : ℕ)
    (hP : Plain (comp A M (Fac.depth r))) {D : Out → ℝ}
    (hD : A.adaptLaw (embed M.ι sigmaT) = D) {k : ℕ} (hk : Fintype.card Rm ≤ k)
    {I : Type} [Fintype I] {q δ : ℝ} (hq : 0 ≤ q) (hδ : 0 ≤ δ)
    (ν : AdvNoise ((prog (comp A M (Fac.depth r)) (leafSet A M (Fac.depth r))).circuit.noisyViewAny
      (prog (comp A M (Fac.depth r)) (leafSet A M (Fac.depth r))).layout.blk) I)
    (hν : ∀ L, ν.rate L ≤
      if (prog (comp A M (Fac.depth r)) (leafSet A M (Fac.depth r))).injKind L = true then q
        else δ) :
    statDist ν.out D ≤
      (((progKs (comp A M (Fac.depth r)) (leafSet A M (Fac.depth r))).length + 2 : ℕ) : ℝ) * δ +
        (√(k * (105 ^ (2 ^ r - 1) * q ^ 2 ^ r)) + k * (105 ^ (2 ^ r - 1) * q ^ 2 ^ r) / 2) := by
  obtain ⟨ν', ho, hr⟩ := (CMCircuit.noisyViewAny_realizedIn_noisySharedAny _ _).exists_advNoise ν
  rw [← ho]
  exact statDist_prog_depth_le_shared A M r hP hD hk hq hδ ν' fun L => by
    rw [hr]
    exact hν L

/-- **The bound for a circuit that reduces to the program**, for instance the program with wait
locations, or its routed form: if noise on `N₀` is noise on the program with the same rate at the
injections and at most `m` times the rate at the other locations, noise on `N₀` of rate at most `q`
at the injections and at most `δ` elsewhere gives an outcome distribution within
`c δ + √X + X / 2` of `D`, `c` a bound on `m` times the number of locations of the program. -/
theorem statDist_prog_of_profileReduces (A : FCircuit Out) (M : MagicIn A Rm) (r : ℕ)
    (hP : Plain (comp A M (Fac.depth r))) {D : Out → ℝ}
    (hD : A.adaptLaw (embed M.ι sigmaT) = D) {k : ℕ} (hk : Fintype.card Rm ≤ k)
    {Loc₀ : Type*} [DecidableEq Loc₀] {N₀ : NoisyCircuit Loc₀ Out} {kind : Loc₀ → Bool}
    {I : Type} [Fintype I] {m : ℕ}
    (hred : ∀ {x : Bool → ℝ}, 0 ≤ x → ProfileReduces I N₀
      ((prog (comp A M (Fac.depth r)) (leafSet A M (Fac.depth r))).circuit.noisyViewAny
        (prog (comp A M (Fac.depth r)) (leafSet A M (Fac.depth r))).layout.blk) kind
      (prog (comp A M (Fac.depth r)) (leafSet A M (Fac.depth r))).injKind x
      fun b => if b then x true else m * x false)
    {c : ℝ} (hc : ((((progKs (comp A M (Fac.depth r)) (leafSet A M (Fac.depth r))).length + 2) *
      m : ℕ) : ℝ) ≤ c)
    {q δ : ℝ} (hq : 0 ≤ q) (hδ : 0 ≤ δ) (ν : AdvNoise N₀ I)
    (hν : ∀ L, ν.rate L ≤ if kind L = true then q else δ) :
    statDist ν.out D ≤ c * δ +
      (√(k * (105 ^ (2 ^ r - 1) * q ^ 2 ^ r)) + k * (105 ^ (2 ^ r - 1) * q ^ 2 ^ r) / 2) := by
  have hx : (0 : Bool → ℝ) ≤ fun b => if b then q else δ := fun b => by
    cases b <;> simp [hq, hδ]
  obtain ⟨ν₁, ho, hr⟩ := hred hx ν hν
  rw [← ho]
  refine (statDist_prog_depth_le A M r hP hD hk hq (mul_nonneg m.cast_nonneg hδ) ν₁ fun L =>
    (hr L).trans_eq (by simp)).trans (add_le_add ?_ le_rfl)
  rw [← mul_assoc, ← Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right hc hδ

end FProg

end MemTower

end HilbertMB
