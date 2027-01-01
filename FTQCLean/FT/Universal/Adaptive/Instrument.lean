/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Universal.Adaptive.Model
import QICLean.Algebra.Unitary.MatrixGramUnitary
import QICLean.Channel.KrausMap.KrausFamily

/-!
# Circuits whose locations are instruments chosen by the records

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Definition 10.1 (L8054–8083):
a location is a preparation, a gate (possibly a general quantum channel), a wait, or a measurement
(possibly in another basis or of several qubits), and the outcomes of flawless classical
computations on earlier outcomes control any later location.

A location of the kind `k` acts on the qubits `e`, its outcome is written into the record slots
`s`, and its operation is the instrument `J k a` (a trace preserving Kraus family, with an outcome
for every Kraus operator) whose parameter `a = f ρ` is an arbitrary function of the records. With a
finite set of parameters the records choose whether a location is a preparation, a gate, a channel
or a measurement. The run of such a circuit on classical-quantum states is that of memory-controlled
instruments (`HilbertStrip.CKFam`).

Every instrument has a unitary dilation on fresh qubits in `|0⟩`, followed by the `Z` measurement of
the qubits of its outcome. This file proves the law of one location: the reduced state of the
dilated run is the run of the instruments.

## Main definitions

* `CRec.ILoc`, `CRec.ILoc.toCK`, `CRec.iRun`, `CRec.iLaw`: locations with instruments, runs, laws.
* `CRec.IsDilation`: unitaries whose reduced action is that of the instruments.
* `CRec.Reduces`: the reduced states of the branches of a run on a larger register.

## Main statements

* `CRec.exists_isDilation`: **every finite table of instruments has a unitary dilation.**
* `CRec.reduces_dilation`: the dilated location acts on the reduced states as the instrument.
-/

open Finset Matrix

namespace CRec

open HilbertStrip CompilingEmbedded

variable {K : Type} {κ O A : K → Type} {ι R : Type}

/-! ### The model -/

/-- **A location whose operation is chosen by the records** (Definition 10.1): the kind `k`, the
qubits `e`, the record slots `s` of its outcome and the controller `f`. Its operation is the
instrument `J k (f ρ)`, `ρ` the records. -/
abbrev ILoc (κ O A : K → Type) (ι R : Type) : Type :=
  Σ k, (κ k ↪ ι) × (O k ↪ R) × ((R → F2) → A k)

namespace ILoc

/-- The qubits of a location. -/
def foot [∀ k, Fintype (κ k)] [DecidableEq ι] (a : ILoc κ O A ι R) : Finset ι :=
  univ.map a.2.1

/-- The record slots of the outcome of a location. -/
noncomputable def slots [∀ k, Fintype (O k)] (a : ILoc κ O A ι R) : List R :=
  (univ : Finset (O a.1)).toList.map a.2.2.1

variable [∀ k, Fintype (κ k)] [Fintype ι] [DecidableEq ι]

/-- **A location as a memory-controlled instrument** on the register with the records as memory:
the Kraus operators of the instrument chosen by the records on the qubits of the location, and
their outcomes written into its record slots. -/
noncomputable def toCK (J : ∀ k, A k → KrausFamily (κ k → F2) (κ k → F2))
    (out : ∀ k a, (J k a).Index → O k → F2) (a : ILoc κ O A ι R) : CKFam (ι → F2) (R → F2) where
  fam ρ := ⟨(J a.1 (a.2.2.2 ρ)).Index, fun i => embMat a.2.1 ((J a.1 (a.2.2.2 ρ)).op i)⟩
  nxt ρ i := Function.extend a.2.2.1 (out a.1 _ i) ρ

end ILoc

section Run

variable [∀ k, Fintype (κ k)] [Fintype ι] [DecidableEq ι] [Fintype R] [DecidableEq R]

/-- **The run of a circuit of instruments** on classical-quantum states, from `|0…0⟩` with every
record `0`: the unnormalised state of the register for every value of the records. -/
noncomputable def iRun (J : ∀ k, A k → KrausFamily (κ k → F2) (κ k → F2))
    (out : ∀ k a, (J k a).Index → O k → F2) (c : List (ILoc κ O A ι R)) :
    (R → F2) → Matrix (ι → F2) (ι → F2) ℂ :=
  c.foldl (fun σ a => (a.toCK J out).step σ) fun ρ => if ρ = 0 then single 0 0 1 else 0

/-- **The outcome law of a circuit of instruments**: the final `Z` measurement of every qubit
together with all records. -/
noncomputable def iLaw (J : ∀ k, A k → KrausFamily (κ k → F2) (κ k → F2))
    (out : ∀ k a, (J k a).Index → O k → F2) (c : List (ILoc κ O A ι R)) (y : ι ⊕ R → F2) : ℝ :=
  (iRun J out c (y ∘ Sum.inr) (y ∘ Sum.inl) (y ∘ Sum.inl)).re

end Run

/-! ### Dilations -/

variable {m : K → ℕ}

/-- The block of a matrix on `κ` and ancillas that maps the ancillas from `|0…0⟩` to `|w⟩`. -/
def ablock {Q W : Type} (U : Matrix (Q ⊕ W → F2) (Q ⊕ W → F2) ℂ) (w : W → F2) :
    Matrix (Q → F2) (Q → F2) ℂ :=
  of fun x x' => U (Sum.elim x w) (Sum.elim x' 0)

/-- **Unitary dilations of the instruments of a table**: on ancillas in `|0…0⟩`, one for every bit
of the outcome and `m k` more, the unitary `V k a` followed by the `Z` measurement of the first
ancillas and the loss of the others is the instrument `J k a`. -/
def IsDilation [∀ k, Fintype (κ k)] [∀ k, DecidableEq (κ k)] [∀ k, Fintype (O k)]
    [∀ k, DecidableEq (O k)] (J : ∀ k, A k → KrausFamily (κ k → F2) (κ k → F2))
    (out : ∀ k a, (J k a).Index → O k → F2)
    (V : ∀ k, A k → Matrix.unitaryGroup (κ k ⊕ (O k ⊕ Fin (m k)) → F2) ℂ) : Prop :=
  ∀ k a (o : O k → F2) x x' y y',
    ∑ w : Fin (m k) → F2, ablock (V k a).val (Sum.elim o w) x x' *
        star (ablock (V k a).val (Sum.elim o w) y y') =
      ∑ i with out k a i = o, (J k a).op i x x' * star ((J k a).op i y y')

/-- Families supported on the values of an injective map are orthogonal. -/
theorem sum_ite_mul_star {I W : Type} [Fintype I] [Fintype W] [DecidableEq W] {φ : I → W}
    (hφ : Function.Injective φ) (a b : I → ℂ) :
    ∑ w, (∑ i, if w = φ i then a i else 0) * star (∑ i, if w = φ i then b i else 0) =
      ∑ i, a i * star (b i) := by
  classical
  have h : ∀ w, (∑ i, if w = φ i then a i else 0) * star (∑ i, if w = φ i then b i else 0) =
      ∑ i, if w = φ i then a i * star (b i) else 0 := fun w => by
    by_cases hw : ∃ i, w = φ i
    · obtain ⟨i, rfl⟩ := hw
      simp [hφ.eq_iff]
    · push Not at hw
      simp [hw]
  simp only [h]
  rw [Finset.sum_comm]
  simp

/-- **An instrument has a unitary dilation** (Stinespring), with at least as many further ancilla
values as Kraus operators. -/
theorem exists_dilation {Q P W : Type} [Fintype Q] [DecidableEq Q] [Fintype P] [DecidableEq P]
    [Fintype W] [DecidableEq W] (F : KrausFamily (Q → F2) (Q → F2)) (hF : F.IsTP)
    (out : F.Index → P → F2) (hc : Fintype.card F.Index ≤ Fintype.card (W → F2)) :
    ∃ U : Matrix.unitaryGroup (Q ⊕ (P ⊕ W) → F2) ℂ, ∀ (o : P → F2) x x' y y',
      ∑ w : W → F2, ablock U.val (Sum.elim o w) x x' * star (ablock U.val (Sum.elim o w) y y') =
        ∑ i with out i = o, F.op i x x' * star (F.op i y y') := by
  classical
  obtain ⟨enc⟩ := Function.Embedding.nonempty_of_card_le hc
  -- the isometry `x' ↦ ∑ i, K i x' ⊗ |out i, enc i⟩`
  let B : Matrix (Q ⊕ (P ⊕ W) → F2) (Q → F2) ℂ := of fun t x' =>
    ∑ i, if t ∘ Sum.inr = Sum.elim (out i) (enc i) then F.op i (t ∘ Sum.inl) x' else 0
  let Z : Matrix (Q ⊕ (P ⊕ W) → F2) (Q → F2) ℂ := of fun t x' =>
    if t = Sum.elim x' 0 then 1 else 0
  have hB : ∀ x (v : P ⊕ W → F2) x', B (Sum.elim x v) x' =
      ∑ i, if v = Sum.elim (out i) (enc i) then F.op i x x' else 0 := fun x v x' => rfl
  have hφ : Function.Injective fun i => Sum.elim (out i) (enc i) := fun i j h =>
    enc.injective (funext fun w => congrFun h (.inr w))
  have hsum : ∀ f : (Q ⊕ (P ⊕ W) → F2) → ℂ, ∑ t, f t = ∑ x, ∑ v, f (Sum.elim x v) := fun f => by
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow Q (P ⊕ W) F2) _ _ fun t => by
      simp [Equiv.sumArrowEquivProdArrow, Sum.elim_comp_inl_inr]
  have hBB : Bᴴ * B = 1 := by
    have h1 : ∑ i, (F.op i)ᴴ * F.op i = 1 := hF
    rw [← h1]
    ext x' y'
    rw [Matrix.mul_apply, hsum, Matrix.sum_apply]
    simp only [conjTranspose_apply, hB, Matrix.mul_apply]
    rw [Finset.sum_comm (s := univ (α := F.Index))]
    refine Finset.sum_congr rfl fun x _ => ?_
    refine (Finset.sum_congr rfl fun v _ => mul_comm _ _).trans
      ((sum_ite_mul_star hφ _ _).trans (Finset.sum_congr rfl fun i _ => mul_comm _ _))
  have hZZ : Zᴴ * Z = 1 := by
    ext x' y'
    have e : ∀ x' y' : Q → F2, (Sum.elim x' (0 : P ⊕ W → F2) = Sum.elim y' 0) ↔ x' = y' :=
      fun x' y' => ⟨fun h => funext fun q => congrFun h (.inl q), fun h => by rw [h]⟩
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [conjTranspose_apply, Z, of_apply, apply_ite star, star_one, star_zero, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, e]
  obtain ⟨U, hU⟩ := Matrix.exists_unitary_mul_eq_of_conjTranspose_mul_eq B Z (hBB.trans hZZ.symm)
  have hUB : ∀ v x x', ablock U.val v x x' =
      ∑ i, if v = Sum.elim (out i) (enc i) then F.op i x x' else 0 := fun v x x' => by
    rw [← hB, hU, Matrix.mul_apply]
    simp [Z, ablock]
  refine ⟨U, fun o x x' y y' => ?_⟩
  have h2 : ∀ w x x', ablock U.val (Sum.elim o w) x x' =
      ∑ i, if w = enc i then (if out i = o then F.op i x x' else 0) else 0 := fun w x x' => by
    rw [hUB]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : out i = o
    · subst h
      have : (Sum.elim (out i) w = Sum.elim (out i) (enc i)) ↔ w = enc i :=
        ⟨fun h => funext fun q => congrFun h (.inr q), fun h => by rw [h]⟩
      simp [this]
    · have : Sum.elim o w ≠ Sum.elim (out i) (enc i) := fun h' =>
        h (funext fun q => (congrFun h' (.inl q)).symm)
      simp [this, h]
  simp only [h2]
  rw [sum_ite_mul_star enc.injective, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

/-- **Every finite table of instruments has a unitary dilation.** -/
theorem exists_isDilation [∀ k, Fintype (κ k)] [∀ k, DecidableEq (κ k)] [∀ k, Fintype (O k)]
    [∀ k, DecidableEq (O k)] [∀ k, Finite (A k)] (J : ∀ k, A k → KrausFamily (κ k → F2) (κ k → F2))
    (hJ : ∀ k a, (J k a).IsTP) (out : ∀ k a, (J k a).Index → O k → F2) :
    ∃ (m : K → ℕ) (V : ∀ k, A k → Matrix.unitaryGroup (κ k ⊕ (O k ⊕ Fin (m k)) → F2) ℂ),
      IsDilation J out V := by
  have h1 : ∀ k, ∃ m : ℕ, ∀ a, Fintype.card (J k a).Index ≤ Fintype.card (Fin m → F2) := fun k => by
    obtain ⟨M, hM⟩ := (Set.finite_range fun a => Fintype.card (J k a).Index).bddAbove
    refine ⟨M, fun a => (hM ⟨a, rfl⟩).trans ?_⟩
    have h2 : Fintype.card F2 = 2 := rfl
    rw [Fintype.card_fun, h2, Fintype.card_fin]
    exact Nat.lt_two_pow_self.le
  choose m hm using h1
  choose V hV using fun k a => exists_dilation (J k a) (hJ k a) (out k a) (hm k a)
  exact ⟨m, V, hV⟩

/-! ### The reduced states of the branches -/

section Reduce

variable [Fintype ι] [DecidableEq ι] [Fintype R] [DecidableEq R] {Z : Type} [Fintype Z]
  [DecidableEq Z]

/-- **The reduced states of the branches** of a run on the register `ι ⊕ Z`: the partial trace
over `Z` of the unnormalised pure state of every branch. -/
def Reduces (Ψ : (R → F2) → (ι ⊕ Z → F2) → ℂ) (σ : (R → F2) → Matrix (ι → F2) (ι → F2) ℂ) : Prop :=
  ∀ ρ x y, σ ρ x y = ∑ z : Z → F2, Ψ ρ (Sum.elim x z) * star (Ψ ρ (Sum.elim y z))

/-- A sum over the vectors on a register is a sum over its two parts. -/
theorem sum_sumElim {M : Type} [AddCommMonoid M] (f : (ι ⊕ Z → F2) → M) :
    ∑ t, f t = ∑ x : ι → F2, ∑ z : Z → F2, f (Sum.elim x z) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow ι Z F2) _ _ fun t => by
    simp [Equiv.sumArrowEquivProdArrow, Sum.elim_comp_inl_inr]

omit [Fintype R] in
/-- **The measurements of an outcome**: the `Z` measurements of the qubits `q o` into the slots
`s o` keep the part of the state on which every qubit agrees with its record. -/
theorem foldl_bStep_meas {P Q : Type} [Fintype Q] [DecidableEq Q] (q : P → Q) (s : P ↪ R)
    {l : List P} (hl : l.Nodup) (Ψ : (R → F2) → (Q → F2) → ℂ) (ρ : R → F2) (x : Q → F2) :
    open scoped Classical in
    (l.map fun o => BStep.meas (q o) (s o)).foldl (fun Ψ a => bStep a Ψ) Ψ ρ x =
      if ∀ o ∈ l, x (q o) = ρ (s o) then Ψ (fun r => if ∃ o ∈ l, s o = r then 0 else ρ r) x
        else 0 := by
  classical
  induction l generalizing Ψ with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.foldl_cons, ih hl.of_cons]
    have ha : ¬ ∃ o ∈ l, s o = s a := fun ⟨o, ho, h⟩ =>
      (List.nodup_cons.mp hl).1 (s.injective h ▸ ho)
    simp only [bStep, ite_eq_right ha, List.forall_mem_cons]
    have e : Function.update (fun r => if ∃ o ∈ l, s o = r then 0 else ρ r) (s a) 0 =
        fun r => if ∃ o ∈ a :: l, s o = r then 0 else ρ r := by
      funext r
      by_cases hr : r = s a
      · subst hr
        simp
      · simp [Function.update_of_ne hr, Ne.symm hr]
    rw [e]
    by_cases h1 : x (q a) = ρ (s a) <;> by_cases h2 : ∀ o ∈ l, x (q o) = ρ (s o) <;> simp [h1, h2]

/-- **A gate on qubits and ancillas in `|0…0⟩`**: on the ancilla values `z` it is the block of
the gate from `|0…0⟩` to `z` on the qubits. -/
theorem embMat_sumMap_mulVec {Q W : Type} [Fintype Q] [Fintype W] (e : Q ↪ ι) (j : W ↪ Z)
    (U : Matrix (Q ⊕ W → F2) (Q ⊕ W → F2) ℂ) {Φ : (ι ⊕ Z → F2) → ℂ}
    (hΦ : ∀ t, Φ t ≠ 0 → ∀ w, t (.inr (j w)) = 0) (x : ι → F2) (z : Z → F2) :
    (embMat (e.sumMap j) U *ᵥ Φ) (Sum.elim x z) =
      (embMat e (ablock U (z ∘ j)) *ᵥ fun x₀ => Φ (Sum.elim x₀ (Function.extend j 0 z))) x := by
  have hz : (Function.extend j (0 : W → F2) z) ∘ j = 0 :=
    funext fun w => j.injective.extend_apply _ _ w
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_sumElim]
  refine Finset.sum_congr rfl fun x₀ _ => ?_
  rw [Finset.sum_eq_single (Function.extend j 0 z)]
  · congr 1
    simp only [embMat_apply, ablock, of_apply]
    have e1 : (∀ i, (∀ k, (e.sumMap j) k ≠ i) →
        (Sum.elim x z : ι ⊕ Z → F2) i = Sum.elim x₀ (Function.extend j 0 z) i) ↔
          ∀ i, (∀ k, e k ≠ i) → x i = x₀ i := by
      refine ⟨fun h i hi => h (.inl i) ?_, fun h i hi => ?_⟩
      · rintro (k | w) hk
        · exact hi k (Sum.inl_injective hk)
        · exact absurd hk (by simp)
      · rcases i with i | i
        · exact h i fun k hk => hi (.inl k) (congrArg Sum.inl hk)
        · exact (Function.extend_apply' _ _ _ fun ⟨w, hw⟩ =>
            hi (.inr w) (congrArg Sum.inr hw)).symm
    have e2 : (Sum.elim x z : ι ⊕ Z → F2) ∘ (e.sumMap j) = Sum.elim (x ∘ e) (z ∘ j) := by
      funext k
      rcases k with k | k <;> rfl
    have e3 : (Sum.elim x₀ (Function.extend j 0 z) : ι ⊕ Z → F2) ∘ (e.sumMap j) =
        Sum.elim (x₀ ∘ e) 0 := by
      funext k
      rcases k with k | k
      · rfl
      · exact congrFun hz k
    rw [e2, e3]
    simp only [e1]
  · intro z₀ _ hz₀
    by_cases h0 : Φ (Sum.elim x₀ z₀) = 0
    · rw [h0, mul_zero]
    · rw [embMat_apply, ite_eq_right, zero_mul]
      refine fun h => hz₀ (funext fun i => ?_)
      by_cases hi : ∃ w, j w = i
      · obtain ⟨w, rfl⟩ := hi
        exact (hΦ _ h0 w).trans (congrFun hz w).symm
      · rw [Function.extend_apply' _ _ _ hi]
        refine (h (.inr i) ?_).symm
        rintro (k | w) hk
        · exact absurd hk (by simp)
        · exact hi ⟨w, Sum.inr_injective hk⟩
  · exact fun h => absurd (mem_univ _) h

/-- Splitting the values of the ancillas of a location from those of the others, when the others
come with the ancillas in `0`. -/
theorem sum_comp_extend {W M : Type} [Fintype W] [DecidableEq W] [AddCommMonoid M] (j : W ↪ Z)
    (F : (W → F2) → (Z → F2) → M) (hF : ∀ w z, z ∘ j ≠ 0 → F w z = 0) :
    ∑ z, F (z ∘ j) (Function.extend j 0 z) = ∑ w, ∑ z, F w z := by
  classical
  rw [← Fintype.sum_prod_type']
  refine (Finset.sum_subset (Finset.subset_univ (univ.filter fun p : (W → F2) × (Z → F2) =>
    p.2 ∘ j = 0)) fun p _ hp => hF _ _ (by simpa using hp)).symm.trans ?_ |>.symm
  symm
  refine Finset.sum_nbij' (fun z => (z ∘ j, Function.extend j 0 z))
    (fun p => Function.extend j p.1 p.2) ?_ ?_ ?_ ?_ ?_
  · intro z _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact funext fun w => j.injective.extend_apply _ _ w
  · intro p _
    exact Finset.mem_univ _
  · intro z _
    funext i
    by_cases hi : ∃ w, j w = i
    · obtain ⟨w, rfl⟩ := hi
      simp [j.injective.extend_apply]
    · simp [Function.extend_apply' _ _ _ hi]
  · rintro ⟨w, z⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    refine Prod.ext (funext fun v => j.injective.extend_apply _ _ v) (funext fun i => ?_)
    by_cases hi : ∃ v, j v = i
    · obtain ⟨v, rfl⟩ := hi
      simp only [j.injective.extend_apply]
      exact (congrFun hp v).symm
    · simp [Function.extend_apply' _ _ _ hi]
  · intro z _
    rfl

/-- **Families with the same products have the same action**, also placed on some qubits of a
register. -/
theorem sum_embMat_conj {Q I I' : Type} [Fintype Q] (e : Q ↪ ι) (s : Finset I) (s' : Finset I')
    (B : I → Matrix (Q → F2) (Q → F2) ℂ) (B' : I' → Matrix (Q → F2) (Q → F2) ℂ)
    (h : ∀ x x' y y', ∑ w ∈ s, B w x x' * star (B w y y') = ∑ i ∈ s', B' i x x' * star (B' i y y'))
    (σ : Matrix (ι → F2) (ι → F2) ℂ) :
    ∑ w ∈ s, embMat e (B w) * σ * (embMat e (B w))ᴴ =
      ∑ i ∈ s', embMat e (B' i) * σ * (embMat e (B' i))ᴴ := by
  have key : ∀ {I : Type} (s : Finset I) (B : I → Matrix (Q → F2) (Q → F2) ℂ) x y,
      (∑ w ∈ s, embMat e (B w) * σ * (embMat e (B w))ᴴ) x y =
        ∑ v, ∑ u, (if (∀ i, (∀ k, e k ≠ i) → x i = u i) ∧ (∀ i, (∀ k, e k ≠ i) → y i = v i) then
          ∑ w ∈ s, B w (x ∘ e) (u ∘ e) * star (B w (y ∘ e) (v ∘ e)) else 0) * σ u v := by
    intro I s B x y
    simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [embMat_apply]
    split_ifs with h1 h2 h3 h3 h4 h5 h5 <;> simp_all [Finset.sum_mul, mul_right_comm]
  ext x y
  rw [key, key]
  simp only [h]

variable [∀ k, Fintype (κ k)] [∀ k, DecidableEq (κ k)] [∀ k, Fintype (O k)] [∀ k, DecidableEq (O k)]
  {J : ∀ k, A k → KrausFamily (κ k → F2) (κ k → F2)} {out : ∀ k a, (J k a).Index → O k → F2}
  {V : ∀ k, A k → Matrix.unitaryGroup (κ k ⊕ (O k ⊕ Fin (m k)) → F2) ℂ}

/-- **The steps of the dilation of a location** on the ancillas `j`: the unitary selected by the
records, and the `Z` measurements of the ancillas of the outcome into its record slots. -/
noncomputable def dsteps (V : ∀ k, A k → Matrix.unitaryGroup (κ k ⊕ (O k ⊕ Fin (m k)) → F2) ℂ)
    (a : ILoc κ O A ι R) (j : O a.1 ⊕ Fin (m a.1) ↪ Z) : List (BStep (ι ⊕ Z) R) :=
  .unit (fun ρ => embMat (a.2.1.sumMap j) (V a.1 (a.2.2.2 ρ)).val) ::
    (univ : Finset (O a.1)).toList.map fun o => .meas (.inr (j (.inl o))) (a.2.2.1 o)

omit [Fintype R] in
/-- **The branches after the dilation of a location**, its ancillas being in `|0…0⟩` before. -/
theorem foldl_dsteps (a : ILoc κ O A ι R) (j : O a.1 ⊕ Fin (m a.1) ↪ Z)
    {Ψ : (R → F2) → (ι ⊕ Z → F2) → ℂ} (h0 : ∀ ρ t, Ψ ρ t ≠ 0 → ∀ w, t (.inr (j w)) = 0)
    (ρ : R → F2) (x : ι → F2) (z : Z → F2) :
    (dsteps V a j).foldl (fun Ψ a => bStep a Ψ) Ψ ρ (Sum.elim x z) =
      if (z ∘ j) ∘ Sum.inl = ρ ∘ a.2.2.1 then
        (embMat a.2.1 (ablock (V a.1 (a.2.2.2 (Function.extend a.2.2.1 0 ρ))).val (z ∘ j)) *ᵥ
          fun x₀ => Ψ (Function.extend a.2.2.1 0 ρ)
            (Sum.elim x₀ (Function.extend j 0 z))) x else 0 := by
  classical
  have e : (fun r => if ∃ o ∈ (univ : Finset (O a.1)).toList, a.2.2.1 o = r then (0 : F2)
      else ρ r) = Function.extend a.2.2.1 0 ρ := by
    funext r
    by_cases hr : ∃ o, a.2.2.1 o = r
    · obtain ⟨o, rfl⟩ := hr
      simp [a.2.2.1.injective.extend_apply]
    · rw [Function.extend_apply' _ _ _ hr, ite_eq_right]
      exact fun ⟨o, _, h⟩ => hr ⟨o, h⟩
  rw [dsteps, List.foldl_cons, foldl_bStep_meas (fun o => Sum.inr (j (.inl o))) a.2.2.1
    (Finset.nodup_toList _), e]
  have h2 : (∀ o ∈ (univ : Finset (O a.1)).toList, (Sum.elim x z : ι ⊕ Z → F2) (.inr (j (.inl o))) =
      ρ (a.2.2.1 o)) ↔ (z ∘ j) ∘ Sum.inl = ρ ∘ a.2.2.1 := by
    simp [funext_iff]
  simp only [h2]
  refine ite_congr rfl (fun _ => ?_) fun _ => rfl
  exact embMat_sumMap_mulVec a.2.1 j _ (h0 _) x z

omit [Fintype R] in
/-- The support of the branches after the dilation of a location comes from that before it. -/
theorem exists_of_foldl_dsteps_ne_zero (a : ILoc κ O A ι R) (j : O a.1 ⊕ Fin (m a.1) ↪ Z)
    {Ψ : (R → F2) → (ι ⊕ Z → F2) → ℂ} (h0 : ∀ ρ t, Ψ ρ t ≠ 0 → ∀ w, t (.inr (j w)) = 0)
    {ρ : R → F2} {t : ι ⊕ Z → F2}
    (h : (dsteps V a j).foldl (fun Ψ a => bStep a Ψ) Ψ ρ t ≠ 0) :
    ∃ t', Ψ (Function.extend a.2.2.1 0 ρ) t' ≠ 0 ∧
      ∀ z, (∀ w, j w ≠ z) → t' (.inr z) = t (.inr z) := by
  rw [← Sum.elim_comp_inl_inr t, foldl_dsteps a j h0] at h
  split_ifs at h with h1
  · by_contra hc
    push Not at hc
    refine h ?_
    have h2 : (fun x₀ => Ψ (Function.extend a.2.2.1 0 ρ)
        (Sum.elim x₀ (Function.extend j 0 (t ∘ Sum.inr)))) = 0 := by
      funext x₀
      by_contra hx
      obtain ⟨z, hz, hne⟩ := hc _ hx
      exact hne (Function.extend_apply' _ _ _ fun ⟨w, hw⟩ => hz w hw)
    rw [h2, Matrix.mulVec_zero]
    rfl
  · exact absurd rfl h

/-- **The dilation of a location acts on the reduced states as its instrument** (Definition 10.1
for locations that are general channels, preparations and measurements in any basis): when the
ancillas of the location are in `|0…0⟩` and its record slots are not yet written, the reduced
states of the branches after the unitary and the measurements of the ancillas of the outcome are
those after the instrument chosen by the records. -/
theorem reduces_dilation (hV : IsDilation J out V) (a : ILoc κ O A ι R)
    (j : O a.1 ⊕ Fin (m a.1) ↪ Z) {Ψ : (R → F2) → (ι ⊕ Z → F2) → ℂ}
    {σ : (R → F2) → Matrix (ι → F2) (ι → F2) ℂ} (h : Reduces Ψ σ)
    (h0 : ∀ ρ t, Ψ ρ t ≠ 0 → ∀ w, t (.inr (j w)) = 0)
    (h1 : ∀ ρ t, Ψ ρ t ≠ 0 → ∀ o, ρ (a.2.2.1 o) = 0) :
    Reduces ((dsteps V a j).foldl (fun Ψ a => bStep a Ψ) Ψ) ((a.toCK J out).step σ) := by
  classical
  obtain ⟨k, e, s, f⟩ := a
  intro ρ x y
  set ρ₀ : R → F2 := Function.extend s 0 ρ with hρ₀
  have hσ0 : ∀ ρ₁ : R → F2, ρ₁ ∘ s ≠ 0 → σ ρ₁ = 0 := fun ρ₁ hρ₁ => by
    ext x y
    rw [h ρ₁ x y]
    refine Finset.sum_eq_zero fun z _ => ?_
    have : Ψ ρ₁ (Sum.elim x z) = 0 := by
      by_contra hc
      exact hρ₁ (funext fun o => h1 _ _ hc o)
    rw [this, zero_mul]
  -- the step of the instrument at the records `ρ`
  have hL : ((ILoc.toCK J out ⟨k, e, s, f⟩).step σ ρ) =
      ∑ i with out k (f ρ₀) i = ρ ∘ s, embMat e ((J k (f ρ₀)).op i) * σ ρ₀ *
        (embMat e ((J k (f ρ₀)).op i))ᴴ := by
    change ∑ ρ₁, ∑ i : (J k (f ρ₁)).Index, (if Function.extend s (out k (f ρ₁) i) ρ₁ = ρ then
      embMat e ((J k (f ρ₁)).op i) * σ ρ₁ * (embMat e ((J k (f ρ₁)).op i))ᴴ else 0) = _
    rw [Finset.sum_eq_single ρ₀]
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => if_congr ?_ rfl rfl
      constructor
      · rintro h2
        rw [← h2]
        exact funext fun o => (s.injective.extend_apply _ _ o).symm
      · intro h2
        funext r
        by_cases hr : ∃ o, s o = r
        · obtain ⟨o, rfl⟩ := hr
          rw [s.injective.extend_apply, h2]
          rfl
        · rw [Function.extend_apply' _ _ _ hr, hρ₀, Function.extend_apply' _ _ _ hr]
    · intro ρ₁ _ hne
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases h3 : ρ₁ ∘ s = 0
      · refine ite_eq_right fun h4 => hne ?_
        funext r
        by_cases hr : ∃ o, s o = r
        · obtain ⟨o, rfl⟩ := hr
          rw [hρ₀, s.injective.extend_apply]
          exact congrFun h3 o
        · rw [hρ₀, Function.extend_apply' _ _ _ hr, ← h4, Function.extend_apply' _ _ _ hr]
      · rw [hσ0 ρ₁ h3]
        simp
    · exact fun h => absurd (mem_univ _) h
  have hsum := congrFun₂ (sum_embMat_conj e (univ : Finset (Fin (m k) → F2))
    (univ.filter fun i => out k (f ρ₀) i = ρ ∘ s)
    (fun w => ablock (V k (f ρ₀)).val (Sum.elim (ρ ∘ s) w)) (fun i => (J k (f ρ₀)).op i)
    (hV k (f ρ₀) (ρ ∘ s)) (σ ρ₀)) x y
  rw [hL, ← hsum]
  -- the reduced state of the dilated run
  let ψ : (Z → F2) → (ι → F2) → ℂ := fun z x₀ => Ψ ρ₀ (Sum.elim x₀ z)
  let G : (O k ⊕ Fin (m k) → F2) → (Z → F2) → ℂ := fun w z =>
    if w ∘ Sum.inl = ρ ∘ s then (embMat e (ablock (V k (f ρ₀)).val w) *ᵥ ψ z) x *
      star ((embMat e (ablock (V k (f ρ₀)).val w) *ᵥ ψ z) y) else 0
  have hG : ∀ w z, z ∘ j ≠ 0 → G w z = 0 := fun w z hz => by
    have hψ : ψ z = 0 := by
      funext x₀
      by_contra hc
      exact hz (funext fun v => h0 _ _ hc v)
    simp [G, hψ]
  have hR : ∑ z : Z → F2,
      (dsteps V ⟨k, e, s, f⟩ j).foldl (fun Ψ a => bStep a Ψ) Ψ ρ (Sum.elim x z) *
        star ((dsteps V ⟨k, e, s, f⟩ j).foldl (fun Ψ a => bStep a Ψ) Ψ ρ (Sum.elim y z)) =
        ∑ w, ∑ z, G w z := by
    rw [← sum_comp_extend j G hG]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [foldl_dsteps _ j h0, foldl_dsteps _ j h0]
    simp only [G, ψ, ← hρ₀]
    split_ifs <;> simp
  rw [hR]
  have hM : ∀ M : Matrix (ι → F2) (ι → F2) ℂ, (M * σ ρ₀ * Mᴴ) x y =
      ∑ z, (M *ᵥ ψ z) x * star ((M *ᵥ ψ z) y) := fun M => by
    have e1 : σ ρ₀ = ∑ z, vecMulVec (ψ z) (star (ψ z)) := by
      ext x y
      rw [h ρ₀ x y, Matrix.sum_apply]
      rfl
    rw [e1, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, vecMulVec_apply, ← Matrix.star_mulVec]
    rfl
  rw [Matrix.sum_apply, sum_sumElim]
  rw [Finset.sum_eq_single (ρ ∘ s)]
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [hM]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp [G, Sum.elim_comp_inl]
  · intro o _ ho
    refine Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun z _ => ?_
    simp only [G, Sum.elim_comp_inl]
    exact ite_eq_right ho
  · exact fun h => absurd (mem_univ _) h

end Reduce

end CRec
