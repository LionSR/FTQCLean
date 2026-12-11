/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FTQCSkel.FT.Universal.IdealTail
import FTQCSkel.FT.Universal.ResetState
import FTQCSkel.FT.Universal.Translate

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
analysis `QEnt.comp_statDist_le_mix` covers.

## Main statements

* `FProg.injKind_prog_iff`: the injections of the program are the resets of its magic qubits.
* `FProg.exists_out_eq_adaptLaw`: a realization with faults at injections only.
* `FProg.wgt_eq_zero_of_facT`: a leaf in `|T⟩` has no weight out of `|T⟩`.
* `FProg.statDist_prog_comp_le`: the bound.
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

/-- **A realization of the program whose faults are all at injections** has the outcome
distribution of the circuit on a mixture of vectors of total weight `1`, with every qubit
outside `J` in `|0⟩` and every qubit of `J` whose injection is not faulty in the magic state. -/
theorem exists_out_eq_adaptLaw [DecidableEq Out] (B : FCircuit Out) (hB : Plain B)
    (J : Finset B.C.Q) {Eb : Type} [Fintype Eb] [DecidableEq Eb]
    {F : Finset (Fin ((progKs B J).length + 2))}
    (r : (prog B J).circuit.ViewLocalRealization (prog B J).layout.blk Eb F)
    (hF : ∀ j ∈ F, (prog B J).injKind j = true) :
    ∃ (n : ℕ) (ψ : Fin n → (B.C.Q → F2) → ℂ),
      r.toViewRealization.out = B.adaptLaw (∑ k, vecMulVec (ψ k) (star (ψ k))) ∧
      ∑ k, ∑ τ, ‖ψ k τ‖ ^ 2 = 1 ∧
      (∀ q ∉ J, ∀ k, ZeroAt (ψ k) q) ∧
      ∀ q ∈ J, (∀ j ∈ F, (j : ℕ) ≠ resetLoc (Sum.inl q : UQ B)) → ∀ k, FacT (ψ k) q := by
  set J' : Finset (UQ B) := J.map ⟨Sum.inl, Sum.inl_injective⟩ with hJ'
  obtain ⟨n, ψ', hst, hn, hψ'⟩ := exists_resetState (Sum.inr none) J' (bodyKs B)
    (valid_progKs B J) (fun m _ => B.C.readout (recOf B m)) r
  have hfault : ∀ j ∈ F, ∃ q ∈ J, (j : ℕ) = resetLoc (Sum.inl q : UQ B) :=
    fun j hj => (injKind_prog_iff B J j).1 (hF j hj)
  have hfree : ∀ x : UQ B, x ∉ J' → ∀ j ∈ F, (j : ℕ) ≠ resetLoc x := by
    intro x hx j hj e
    obtain ⟨q, hq, e'⟩ := hfault j hj
    exact hx (resetLoc_injective (e.symm.trans e') ▸ Finset.mem_map_of_mem _ hq)
  have hzero : ∀ x : UQ B, x ∉ J' → ∀ k, ZeroAt (ψ' k) x := fun x hx =>
    (hψ' x (hfree x hx)).1 hx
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
      (fun m _ => B.C.readout (recOf B m)) r.toViewRealization (Fintype.card (UQ B)) (by
        intro j hj
        obtain ⟨q, -, e⟩ := hfault j hj
        rw [e]
        exact resetLoc_lt _)
    have hd : (progKs B J).drop (Fintype.card (UQ B)) = bodyKs B :=
      List.drop_left' (length_resetKs J')
    obtain ⟨f, hf, hout⟩ : ∃ f, f = Pi.single (0 : UQ B → F2) (∑ k, pureM (ψ' k)) ∧
        r.toViewRealization.out =
          lawK (fun m _ => B.C.readout (recOf B m))
            (runK ((progKs B J).drop (Fintype.card (UQ B))) f) :=
      ⟨_, hst, ht⟩
    rw [hout, hf, hd]
    simp only [hlift]
    rw [pi_single_sum, runK_sum, lawK_sum]
    funext o
    rw [Finset.sum_apply, QEnt.adaptLaw_sum]
    exact Finset.sum_congr rfl fun k _ => congrFun (lawK_runK_bodyKs B hB (ψ k)) o
  · rw [← hn]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hlift k, sum_norm_sq_liftQ]
  · intro q hq k τ hτ
    exact hzero (Sum.inl q) (by simpa [hJ'] using hq) k _ hτ
  · intro q hq hnf k τ
    have h := (hψ' (Sum.inl q) hnf).2 (Finset.mem_map_of_mem _ hq) k (Sum.elim τ 0)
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
    refine (mul_left_inj' (magicStateT_ne_zero 0)).1 ?_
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

-- SKEL unit=g10.cp_logical_bridge size=L route=exists_confined on injections, then mix bound
/-- **The logical bridge** (Gottesman, Sections 13.4, 13.5 and eq. (14.59)): on the program of
the consumer `A` with a factory `F` on every magic qubit, adversarial noise of rate at most `q`
at the preparations of the raw magic states and at most `δ` at the other locations gives an
outcome distribution within `N δ + √X + X / 2` of the law of `A` on perfect magic states, `N`
the number of locations and `X = |R| 105 ^ (2 ^ r - 1) q ^ (2 ^ r)`, `r = F.dep`. -/
theorem statDist_prog_comp_le (A : FCircuit Out) (M : MagicIn A Rm) (F : Fac)
    (hP : Plain (comp A M F)) {I : Type} [Fintype I] {q δ : ℝ} (hq : 0 ≤ q) (hδ : 0 ≤ δ)
    (ν : AdvNoise ((prog (comp A M F) (leafSet A M F)).circuit.noisyViewAny
      (prog (comp A M F) (leafSet A M F)).layout.blk) I)
    (hν : ∀ L, ν.rate L ≤
      if (prog (comp A M F) (leafSet A M F)).injKind L = true then q else δ) :
    statDist ν.out (A.adaptLaw (embed M.ι sigmaT)) ≤
      (((progKs (comp A M F) (leafSet A M F)).length + 2 : ℕ) : ℝ) * δ +
        (√(Fintype.card Rm * (105 ^ (2 ^ F.dep - 1) * q ^ 2 ^ F.dep)) +
          Fintype.card Rm * (105 ^ (2 ^ F.dep - 1) * q ^ 2 ^ F.dep) / 2) := by
  sorry

end FProg

end MemTower

end HilbertMB
