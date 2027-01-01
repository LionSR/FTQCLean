/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Stabilizer.AdaptSupp

/-!
# One step of an adaptive word: the classes of the records and the bad fault paths

Gottesman, Section 15.8.3, with the proof of Theorem 15.5 and Section 13.4. The causal argument
for the program of an adaptive word on registers runs over the steps of the consumer. At the step
`i` it compares the class of the records up to `i + 1` with the class before `i`. This file supplies
three hypotheses of `Kit.sum_abs_step_levSeq_sched` for one step: the class before `i` is a function
of the class up to `i + 1`; the class before `i` depends only on the records before the cut; and the
fault paths outside the good ones have a small total amplitude.

## Main statements

* `StabKit.adaptCls_eq_adaptTr`: the class before `i` from the class up to `i + 1`.
* `StabKit.adaptCls_congr`: the class before `i` depends only on the records before the cut.
* `StabKit.ampLE_adaptGood`: **the total amplitude of the bad fault paths** of the program on
  registers.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 13.4 and 15.8.3, Theorem 15.5.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip CMCircuit KitMeas MemEC MemTower FProg Kit CRec CSSTower MTower MInj DistillTower
  CausalLaw

namespace StabKit

open SteaneKit

universe w

variable {N L : ℕ}

/-- **A coordinate of a family transported along an equivalence** depends only on the coordinate
of the family it comes from. -/
theorem piCongrLeft_congr {α β : Type*} {P : β → Sort*} (e : α ≃ β) {f f' : ∀ a, P (e a)}
    {b : β} (h : f (e.symm b) = f' (e.symm b)) :
    Equiv.piCongrLeft P e f b = Equiv.piCongrLeft P e f' b := by
  obtain ⟨a, rfl⟩ := e.surjective b
  rw [Equiv.symm_apply_apply] at h
  rw [Equiv.piCongrLeft_apply_apply, Equiv.piCongrLeft_apply_apply, h]

section Programs

variable {κ R : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ] [Fintype R] [DecidableEq R] {k : ℕ}
  {g : Fin k → ALetter κ R} {Out : Type} [Fintype Out] [DecidableEq Out]
  (rd : (κ → F2) → (R → F2) → Out) {σ : Fin k → ℕ}

/-! ### The classes of the records -/

variable (g σ) in
/-- **The branch before the step `i` of a branch up to a later step**: the outcomes of the
measurements before `i`. -/
noncomputable def adaptTr (r i : ℕ) (v : (accirc g rd).C.L → Bool) : (accirc g rd).C.L → Bool :=
  fun l => v l && Decidable.decide (awLabTime g rd σ r (.inr l) < i)

omit [Nonempty κ] [Fintype R] [Fintype Out] [DecidableEq Out] in
/-- **The class of the records before the step `i` is the branch before `i` of their class up to
`i + 1`.** -/
theorem adaptCls_eq_adaptTr (r L : ℕ) (j₀ : Lam N L) (i : ℕ)
    (o : (adaptStretch g rd σ r L j₀).circ.Rec) :
    adaptCls g rd σ r L j₀ i o = adaptTr g rd σ r i (adaptCls g rd σ r L j₀ (i + 1) o) := by
  funext l
  unfold adaptTr adaptCls consV
  by_cases h : awLabTime g rd σ r (.inr l) < i
  · have h' : awLabTime g rd σ r (.inr l) < i + 1 := by omega
    simp [h, h']
  · simp [h]

omit [Nonempty κ] [Fintype R] [Fintype Out] [DecidableEq Out] in
/-- The bits of the records at a location of the program depend only on the record there. -/
theorem adaptBits_congr (r L : ℕ) (j₀ : Lam N L) {o o' : (adaptStretch g rd σ r L j₀).circ.Rec}
    {y : Fin ((adaptMem g rd σ r).n + 2)}
    (h : o ((adaptEnum g rd σ r L j₀).symm (.inr y)) =
      o' ((adaptEnum g rd σ r L j₀).symm (.inr y))) :
    adaptBits g rd σ r L j₀ o y = adaptBits g rd σ r L j₀ o' y := by
  unfold adaptBits
  congr 1
  refine piCongrLeft_congr _ ?_
  unfold ACircuit.visR
  rw [h]

omit [Nonempty κ] [Fintype R] [Fintype Out] [DecidableEq Out] in
/-- **The class of the records before the step `i` depends only on the records before the cut
before `i`**: the measurements of the records of the consumer before `i` lie before the cut. -/
theorem adaptCls_congr (r L : ℕ) (j₀ : Lam N L) (i : ℕ)
    {o o' : (adaptStretch g rd σ r L j₀).circ.Rec}
    (h : ∀ j : Fin ((adaptStretch g rd σ r L j₀).n + 2),
      j.val < adaptCut g rd σ r L j₀ (2 * (2 * i + 2)) → o j = o' j) :
    adaptCls g rd σ r L j₀ i o = adaptCls g rd σ r L j₀ i o' := by
  funext l
  unfold adaptCls consV
  by_cases hθ : awLabTime g rd σ r (.inr l) < i
  swap
  · simp [hθ]
  by_cases ha : (accirc g rd).C.prog.any
      (fun x => Decidable.decide (x.1 = l) && HTower.isMeas x.2) = true
  swap
  · simp only [Bool.not_eq_true] at ha
    simp [ha]
  obtain ⟨⟨l', op⟩, hx, hb⟩ := List.any_eq_true.1 ha
  rw [Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨hl', hm⟩ := hb
  change l' = l at hl'
  rw [hl'] at hx
  cases op
  case meas q =>
    have hmem' : ((.inr l, .meas (.inl q)) : (awCirc g rd r).C.L × Op (awCirc g rd r).C.Q) ∈
        (awCirc g rd r).C.prog := mem_consBlk (accirc g rd) (amag g rd) (Fac.depth r) hx
    have hr : recBit (awCirc g rd r) (leafSet (accirc g rd) (amag g rd) (Fac.depth r))
          (adaptBits g rd σ r L j₀ o ∘ (auProg g rd r).wpos (awordTime g rd σ r)) (.inr l) =
        recBit (awCirc g rd r) (leafSet (accirc g rd) (amag g rd) (Fac.depth r))
          (adaptBits g rd σ r L j₀ o' ∘ (auProg g rd r).wpos (awordTime g rd σ r)) (.inr l) := by
      unfold recBit
      split_ifs with hz
      · change adaptBits g rd σ r L j₀ o ((auProg g rd r).wpos (awordTime g rd σ r) hz.choose) =
          adaptBits g rd σ r L j₀ o' ((auProg g rd r).wpos (awordTime g rd σ r) hz.choose)
        refine adaptBits_congr rd r L j₀ (h _ ((lt_adaptCut_iff rd r L j₀ _ _).2 ?_))
        have ht := progTime_of_kind_measZ (awCirc g rd r)
          (leafSet (accirc g rd) (amag g rd) (Fac.depth r)) (awLabTime g rd σ r) hmem'
          hz.choose_spec
        have hT := stretchTime_wpos (σ := σ) rd r L j₀ hz.choose
        change (towSpec (adaptMem g rd σ r) L j₀).stretchTime (alinSched g rd σ r).time
          ((adaptEnum g rd σ r L j₀) ((adaptEnum g rd σ r L j₀).symm (.inr _))) < _
        rw [Equiv.apply_symm_apply, hT, ht]
        omega
      · rfl
    rw [hr]
  all_goals simp [HTower.isMeas] at hm

/-! ### The bad fault paths -/

omit [Nonempty κ] [Fintype R] [Fintype Out] [DecidableEq Out] in
/-- A wait location of the program on registers is not fragile. -/
theorem towInj_sh_adaptStretch_inl (r L : ℕ) (j₀ : Lam N L)
    (y : (towSpec (adaptMem g rd σ r) L j₀).SWait) :
    towInj N True (L + 1) ((adaptStretch g rd σ r L j₀).circ.prog.sh
      ((adaptEnum g rd σ r L j₀).symm (.inl y))) = false := by
  change towInj N True (L + 1) (((towSpec (adaptMem g rd σ r) L j₀).stretchData (pauliWait j₀)).sh
    ((adaptEnum g rd σ r L j₀) ((adaptEnum g rd σ r L j₀).symm (.inl y)))) = false
  rw [Equiv.apply_symm_apply]
  exact congrArg isInj (towPauli_pauliWait (u := True) j₀ y.2.val)

omit [Nonempty κ] [Fintype R] [Fintype Out] [DecidableEq Out] in
/-- A location of the program in time steps is fragile on registers if it is an injection. -/
theorem towInj_sh_adaptStretch_inr (r L : ℕ) (j₀ : Lam N L) (y : Fin ((adaptMem g rd σ r).n + 2)) :
    towInj N True (L + 1) ((adaptStretch g rd σ r L j₀).circ.prog.sh
      ((adaptEnum g rd σ r L j₀).symm (.inr y))) = true ↔
      ((alinSched g rd σ r).spec.kind y).IsInj := by
  change towInj N True (L + 1) (((towSpec (adaptMem g rd σ r) L j₀).stretchData (pauliWait j₀)).sh
    ((adaptEnum g rd σ r L j₀) ((adaptEnum g rd σ r L j₀).symm (.inr y)))) = true ↔ _
  rw [Equiv.apply_symm_apply]
  exact (Eq.congr_left (isInj_sh_ofQSpec (alinSched g rd σ r).spec y)).trans decide_eq_true_iff

variable (g σ) in
/-- **The locations of the program on qubits among those of the program on registers.** -/
noncomputable def adaptPos (r L : ℕ) (j₀ : Lam N L) :
    Fin ((progKs (awCirc g rd r) (leafSet (accirc g rd) (amag g rd) (Fac.depth r))).length + 2) ↪
      Fin ((adaptStretch g rd σ r L j₀).n + 2) :=
  ⟨fun j => (adaptEnum g rd σ r L j₀).symm (.inr ((auProg g rd r).wpos (awordTime g rd σ r) j)),
    fun _ _ h => ((auProg g rd r).wpos_strictMono (awordTime g rd σ r)).injective
      (Sum.inr_injective ((adaptEnum g rd σ r L j₀).symm.injective h))⟩

omit [Nonempty κ] [Fintype R] [Fintype Out] [DecidableEq Out] in
/-- The fragile locations of the program on registers among those of the program on qubits are
its injections. -/
theorem towInj_adaptPos (r L : ℕ) (j₀ : Lam N L) (j) :
    towInj N True (L + 1)
        ((adaptStretch g rd σ r L j₀).circ.prog.sh (adaptPos g rd σ r L j₀ j)) = true ↔
      (kindOfList (.inr none)
        (progKs (awCirc g rd r) (leafSet (accirc g rd) (amag g rd) (Fac.depth r))) j).IsInj :=
  (towInj_sh_adaptStretch_inr rd r L j₀ _).trans
    (congrArg QK.IsInj (kind_wpos (σ := σ) rd r j)).to_iff

omit [Nonempty κ] [Fintype R] [Fintype Out] [DecidableEq Out] in
/-- **The good fault paths of the program on registers** are the fault paths without fault off the
locations of the program on qubits whose part there is a good fault path of that program. -/
theorem adaptGood_eq (r L : ℕ) (j₀ : Lam N L) :
    adaptGood g rd σ r L j₀ =
      {Φ | Disjoint Φ (univ.filter fun x => ∀ j, adaptPos g rd σ r L j₀ j ≠ x) ∧
          (univ.filter fun l => adaptPos g rd σ r L j₀ l ∈ Φ) ∈
          goodPaths (accirc g rd) (amag g rd) (Fac.depth r)} := by
  ext Φ
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨disjoint_left.2 fun x hx hxX => ?_, fun j hj => ?_, fun i S hS hsub => ?_⟩
    · obtain ⟨y, hy, hi⟩ := h1 x hx
      obtain ⟨j, rfl⟩ := QSpec.exists_wpos_of_isInj (auProg g rd r) (awordTime g rd σ r) hi
      exact (mem_filter.1 hxX).2 j ((Equiv.symm_apply_eq _).2 hy.symm)
    · obtain ⟨y, hy, hi⟩ := h1 _ (mem_filter.1 hj).2
      have hy' : y = (auProg g rd r).wpos (awordTime g rd σ r) j :=
        (Sum.inr_injective ((Equiv.apply_symm_apply (adaptEnum g rd σ r L j₀)
          (.inr ((auProg g rd r).wpos (awordTime g rd σ r) j))).symm.trans hy)).symm
      subst hy'
      exact (congrArg QK.IsInj (kind_wpos (σ := σ) rd r j)).to_iff.1 hi
    · exact h2 i S hS fun x hx => (mem_filter.1 (hsub (mem_map_of_mem _ hx))).2
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun x hx => ?_, fun i S hS hall => h3 i S hS fun z hz => ?_⟩
    · have hxX : ∃ j, adaptPos g rd σ r L j₀ j = x := by
        by_contra hn
        push Not at hn
        exact disjoint_left.1 h1 hx (mem_filter.2 ⟨mem_univ _, hn⟩)
      obtain ⟨j, rfl⟩ := hxX
      refine ⟨(auProg g rd r).wpos (awordTime g rd σ r) j,
        Equiv.apply_symm_apply (adaptEnum g rd σ r L j₀) _, ?_⟩
      exact (congrArg QK.IsInj (kind_wpos (σ := σ) rd r j)).to_iff.2
        (h2 j (mem_filter.2 ⟨mem_univ _, hx⟩))
    · obtain ⟨x, hx, rfl⟩ := mem_map.1 hz
      exact mem_filter.2 ⟨mem_univ _, hall x hx⟩

omit [Nonempty κ] [Fintype R] [Fintype Out] [DecidableEq Out] in
/-- **The total amplitude of the bad fault paths of the program on registers** (Gottesman,
Sections 13.4 and 15.8.3, for coherent faults): with the rate `ω` at the injections and `q` at the
other locations, the wait locations included, it is at most `(1 + q) ^ N (1 + malCost r ω) ^ K - 1`,
`N` the number of locations and `K` the number of magic qubits. -/
theorem ampLE_adaptGood (r L : ℕ) (j₀ : Lam N L) {q ω : ℝ} (hq : 0 ≤ q) (hω : 0 ≤ ω) :
    AmpLE.{w} (adaptGood g rd σ r L j₀)
      (fun j => if towInj N True (L + 1) ((adaptStretch g rd σ r L j₀).circ.prog.sh j) = true
        then ω else q)
      ((1 + q) ^ ((adaptStretch g rd σ r L j₀).n + 2) *
        (1 + QHam.malCost r ω) ^ Fintype.card (CDist.TIdx (sh g)) - 1) := by
  classical
  set f := adaptPos g rd σ r L j₀ with hf
  set X : Finset (Fin ((adaptStretch g rd σ r L j₀).n + 2)) := univ.filter fun x => ∀ j, f j ≠ x
    with hX
  have hXf : ∀ x ∈ X, ∀ l, f l ≠ x := fun x hx => (mem_filter.1 hx).2
  have hρ0 : ∀ j, 0 ≤ if towInj N True (L + 1) ((adaptStretch g rd σ r L j₀).circ.prog.sh j) = true
      then ω else q := fun j => by
    split_ifs
    · exact hω
    · exact hq
  have hA := (ampLE_goodPaths.{w} (accirc g rd) (amag g rd) r hq hω).extend f hXf hρ0
    fun l => if_congr (towInj_adaptPos rd r L j₀ l) rfl rfl
  have hXq : ∀ x ∈ X, (1 + if towInj N True (L + 1)
      ((adaptStretch g rd σ r L j₀).circ.prog.sh x) = true then ω else q) = 1 + q := fun x hx => by
    obtain ⟨z, rfl⟩ := (adaptEnum g rd σ r L j₀).symm.surjective x
    have h1 : towInj N True (L + 1)
        ((adaptStretch g rd σ r L j₀).circ.prog.sh ((adaptEnum g rd σ r L j₀).symm z)) = false := by
      rcases z with y | y
      · exact towInj_sh_adaptStretch_inl rd r L j₀ y
      · refine Bool.eq_false_iff.2 fun h => ?_
        have hy : ∀ j, (auProg g rd r).wpos (awordTime g rd σ r) j ≠ y := fun j e =>
          hXf _ hx j (congrArg (fun t => (adaptEnum g rd σ r L j₀).symm (.inr t)) e)
        obtain ⟨b, hb⟩ := QSpec.exists_idle_of_ne_wpos (auProg g rd r) (awordTime g rd σ r) y hy
        have h2 := (towInj_sh_adaptStretch_inr rd r L j₀ y).1 h
        rw [show (alinSched g rd σ r).spec.kind y = QK.idle b from hb] at h2
        exact h2
    rw [h1]
    rfl
  have hcard : #X + ((progKs (awCirc g rd r)
      (leafSet (accirc g rd) (amag g rd) (Fac.depth r))).length + 2) ≤
        (adaptStretch g rd σ r L j₀).n + 2 := by
    have hd : Disjoint X (univ.map f) := disjoint_left.2 fun x hx hm => by
      obtain ⟨l, -, e⟩ := mem_map.1 hm
      exact hXf x hx l e
    have h1 := card_le_univ (X ∪ univ.map f)
    simp only [card_union_of_disjoint hd, card_map, card_univ, Fintype.card_fin] at h1
    exact h1
  rw [adaptGood_eq]
  intro V _ _ W hW
  have h0 := QHam.malCost_nonneg r hω
  refine (hA V W hW).trans ?_
  rw [prod_congr rfl hXq, prod_const, add_sub_cancel, ← mul_assoc, ← pow_add]
  exact sub_le_sub_right (mul_le_mul (pow_le_pow_right₀ (by linarith) hcard) le_rfl
    (by positivity) (by positivity)) _

end Programs

end StabKit

end HilbertMB
