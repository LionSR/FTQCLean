/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Universal.ParAbsorb
import FTQCLean.FT.RoutedCP.Route

/-!
# The registers of a routed circuit grouped by data qubit

Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.2.2 (L14262–14355), with Definitions 10.2, 10.3 (faults are CP maps with an environment)
and Lemma 14.5 (block-local faults).

In a routed circuit (`FTQCLean.FT.RoutedCP.Route`) the data qubit `q` keeps its register; the
registers of its ancillas, their environments and the environment of `(q, none)` together form the
environment of the block `q` (`lregEquiv`). This file regroups operators along this equivalence, and
computes the `SWAP`s along a path: the ideal block of a `CNOT` is the `CNOT` on the data qubits, up
to the preparation of the ancillas, which acts on the environment only.

## Main definitions

* `LEb`, `lregEquiv`: the environment of a block of the original circuit, and the regrouping of
  the register and environments of the routed circuit.
* `lreg`: the regrouping of operators along `lregEquiv`.
* `walkU`: the `CNOT`s of a routed gate, which act as one `CNOT` on the data qubits.

## Main statements

* `isBlockLocal_lreg`: an operator local on qubits `(q, o)` with `q ∈ T` is block-local on `T`
  after the regrouping.
* `listComp_walkU`: the `CNOT`s of a routed gate along a path avoiding `A` map the basis as the
  `CNOT` from `A` to the start of the path.
* `idealCM_of_cx`, `idealCM_lmap`: the regrouped operators of an ideal location.
-/

open Finset
open scoped Kronecker Matrix ComplexOrder

namespace HilbertMB

namespace MemTower

open HilbertStrip SteaneCh MemEC

/-- **The environment of a block of the original circuit**: the registers of the lane qubits of
a data qubit, and the environments of the data qubit and of its lane qubits. -/
abbrev LEb (R : ℕ) (Eb : Type) : Type := (Lane R → F2) × (Option (Lane R) → Eb)

/-- **The regrouping of the converted circuit by data qubit**: the register of `(q, none)` stays
in the register; the registers of the lanes of `q` and all the environments of `(q, o)` form the
environment of `q`. -/
def lregEquiv (Q : Type) (R : ℕ) (Eb : Type) :
    (LQ Q R → F2) × (LQ Q R → Eb) ≃ (Q → F2) × (Q → LEb R Eb) where
  toFun x := (fun q => x.1 (q, none), fun q => (fun l => x.1 (q, some l), fun o => x.2 (q, o)))
  invFun y := (fun p => p.2.elim (y.1 p.1) fun l => (y.2 p.1).1 l, fun p => (y.2 p.1).2 p.2)
  left_inv x := by
    obtain ⟨x1, x2⟩ := x
    ext ⟨q, o⟩ <;> cases o <;> rfl
  right_inv y := by
    obtain ⟨y1, y2⟩ := y
    rfl

/-- Equality of the environments of a block is decidable. -/
instance LEb.instDecidableEq (R : ℕ) (Eb : Type) [DecidableEq Eb] : DecidableEq (LEb R Eb) :=
  inferInstanceAs (DecidableEq ((Lane R → F2) × (Option (Lane R) → Eb)))

variable {Q : Type} [Fintype Q] [DecidableEq Q] {R : ℕ}

omit [Fintype Q] [DecidableEq Q] in
/-- **Locality survives the regrouping**: an operator block-local on qubits `(q, o)` with
`q ∈ T` is, regrouped by data qubit, block-local on `T`. -/
theorem isBlockLocal_lreg {Eb : Type}
    {M : Matrix ((LQ Q R → F2) × (LQ Q R → Eb)) ((LQ Q R → F2) × (LQ Q R → Eb)) ℂ}
    {S : Finset (LQ Q R)} {T : Finset Q} (hM : IsBlockLocal M S) (hST : ∀ x ∈ S, x.1 ∈ T) :
    IsBlockLocal (M.submatrix (lregEquiv Q R Eb).symm (lregEquiv Q R Eb).symm) T := by
  let φ : (Q → F2 × LEb R Eb) → LQ Q R → F2 × Eb := fun σ p =>
    (p.2.elim (σ p.1).1 fun l => (σ p.1).2.1 l, (σ p.1).2.2 p.2)
  have hreg : ∀ σ τ, regroupOp (M.submatrix (lregEquiv Q R Eb).symm (lregEquiv Q R Eb).symm)
      σ τ = regroupOp M (φ σ) (φ τ) := fun _ _ => rfl
  have hφ : ∀ σ τ : Q → F2 × LEb R Eb, ∀ p, σ p.1 = τ p.1 → φ σ p = φ τ p := by
    intro σ τ p h
    simp only [φ, h]
  have hdet : ∀ (σ τ : Q → F2 × LEb R Eb) v, (∀ o, φ σ (v, o) = φ τ (v, o)) → σ v = τ v := by
    intro σ τ v h
    have h1 := congrArg Prod.fst (h none)
    have h2 := funext fun l => congrArg Prod.fst (h (some l))
    have h3 := funext fun o => congrArg Prod.snd (h o)
    exact Prod.ext h1 (Prod.ext h2 h3)
  refine ⟨fun σ τ ⟨v, hv, hne⟩ => ?_, fun σ τ σ' τ' h1 h2 h3 h4 => ?_⟩
  · rw [hreg]
    obtain ⟨o, ho⟩ : ∃ o, φ σ (v, o) ≠ φ τ (v, o) := by
      by_contra hc
      push Not at hc
      exact hne (hdet σ τ v hc)
    exact hM.1 _ _ ⟨(v, o), fun h => hv (hST _ h), ho⟩
  · rw [hreg, hreg]
    refine hM.apply_eq (fun p hp => hφ _ _ p (h1 _ (hST p hp)))
      (fun p hp => hφ _ _ p (h2 _ (hST p hp))) fun p _ => ?_
    by_cases hp : p.1 ∈ T
    · rw [hφ σ σ' p (h1 _ hp), hφ τ τ' p (h2 _ hp)]
    · exact iff_of_true (hφ _ _ p (h3 _ hp)) (hφ _ _ p (h4 _ hp))

variable {Eb : Type} [Fintype Eb] [DecidableEq Eb]

/-- The lane slots of a memory of the converted circuit, grouped by data qubit. -/
def lanes (σ : LQ Q R → F2) : Q → Lane R → F2 := fun q l => σ (q, some l)

/-- **The regrouping of operators** of the converted circuit by data qubit, along `lregEquiv`. -/
noncomputable def lreg :
    Matrix ((LQ Q R → F2) × (LQ Q R → Eb)) ((LQ Q R → F2) × (LQ Q R → Eb)) ℂ ≃ₐ[ℂ]
      Matrix ((Q → F2) × (Q → LEb R Eb)) ((Q → F2) × (Q → LEb R Eb)) ℂ :=
  Matrix.reindexAlgEquiv ℂ ℂ (lregEquiv Q R Eb)

omit [DecidableEq Eb] in
/-- The entries of a regrouped operator are those of the operator at the regrouped indices. -/
theorem lreg_apply
    (M : Matrix ((LQ Q R → F2) × (LQ Q R → Eb)) ((LQ Q R → F2) × (LQ Q R → Eb)) ℂ)
    (x y : (Q → F2) × (Q → LEb R Eb)) :
    lreg M x y = M ((lregEquiv Q R Eb).symm x) ((lregEquiv Q R Eb).symm y) :=
  rfl

omit [DecidableEq Eb] in
/-- The regrouping commutes with the adjoint. -/
theorem lreg_conjTranspose
    (M : Matrix ((LQ Q R → F2) × (LQ Q R → Eb)) ((LQ Q R → F2) × (LQ Q R → Eb)) ℂ) :
    lreg Mᴴ = (lreg M)ᴴ :=
  (Matrix.conjTranspose_submatrix M _ _).symm

/-- The environment of the data qubits, split into the lane registers and the environments of the
qubits of the converted circuit. -/
def envE (Q : Type) (R : ℕ) (Eb : Type) :
    (Q → LEb R Eb) ≃ (Q → Lane R → F2) × (LQ Q R → Eb) where
  toFun ε := (fun q => (ε q).1, fun p => (ε p.1).2 p.2)
  invFun z := fun q => (z.1 q, fun o => z.2 (q, o))
  left_inv _ := rfl
  right_inv _ := rfl

/-- An operator on the lane registers and one on the environments of the converted circuit, as
an operator on the environment of the data qubits. -/
noncomputable def envM (Gl : Matrix (Q → Lane R → F2) (Q → Lane R → F2) ℂ)
    (A : Matrix (LQ Q R → Eb) (LQ Q R → Eb) ℂ) : Matrix (Q → LEb R Eb) (Q → LEb R Eb) ℂ :=
  (Gl ⊗ₖ A).submatrix (envE Q R Eb) (envE Q R Eb)

omit [DecidableEq Eb] in
/-- **Regrouping a product operator**: an operator acting as `Gd` on the data slots and `Gl` on
the lane slots, times `A` on the environments. -/
theorem lreg_kronecker {G : Matrix (LQ Q R → F2) (LQ Q R → F2) ℂ}
    {Gd : Matrix (Q → F2) (Q → F2) ℂ} {Gl : Matrix (Q → Lane R → F2) (Q → Lane R → F2) ℂ}
    (hG : ∀ σ σ', G σ σ' = Gd (lres σ) (lres σ') * Gl (lanes σ) (lanes σ'))
    (A : Matrix (LQ Q R → Eb) (LQ Q R → Eb) ℂ) :
    lreg (G ⊗ₖ A) = Gd ⊗ₖ envM Gl A := by
  ext ⟨x, ε⟩ ⟨x', ε'⟩
  rw [lreg_apply, Matrix.kroneckerMap_apply, hG, Matrix.kroneckerMap_apply, mul_assoc]
  rfl

omit [DecidableEq Eb] in
/-- **Regrouping a lifted operator**: an operator on the data qubits placed on the data slots. -/
theorem lreg_liftI_kronecker (G : Matrix (Q → F2) (Q → F2) ℂ)
    (A : Matrix (LQ Q R → Eb) (LQ Q R → Eb) ℂ) :
    lreg (liftI (fun q => ((q, none) : LQ Q R)) G ⊗ₖ A) = G ⊗ₖ envM 1 A := by
  refine lreg_kronecker (fun σ σ' => ?_) A
  have h : OffImg (fun q => ((q, none) : LQ Q R)) σ σ' ↔ lanes σ = lanes σ' := by
    constructor
    · intro h
      funext q l
      exact h (q, some l) fun a ha => by cases ha
    · rintro h ⟨q, _ | l⟩ hb
      · exact absurd rfl (hb q)
      · exact congrFun (congrFun h q) l
  simp only [liftI, Matrix.of_apply, Matrix.one_apply]
  by_cases h' : lanes σ = lanes σ'
  · rw [ite_eq_left (h.2 h'), ite_eq_left h', mul_one]
    rfl
  · rw [ite_eq_right (fun h'' => h' (h.1 h'')), ite_eq_right h', mul_zero]

omit [DecidableEq Eb] in
/-- **An operator acting on lane qubits only**, with their environments: regrouped, it acts on the
environment only. -/
theorem lreg_eq_one_kronecker
    {M : Matrix ((LQ Q R → F2) × (LQ Q R → Eb)) ((LQ Q R → F2) × (LQ Q R → Eb)) ℂ}
    {S : Finset (LQ Q R)} (hM : IsBlockLocal M S) (hS : ∀ x ∈ S, x.2 ≠ none) :
    lreg M = 1 ⊗ₖ Matrix.of fun ε ε' => lreg M (0, ε) (0, ε') := by
  let φ : (Q → F2) × (Q → LEb R Eb) → LQ Q R → F2 × Eb := fun z p =>
    (p.2.elim (z.1 p.1) fun l => (z.2 p.1).1 l, (z.2 p.1).2 p.2)
  have hreg : ∀ z z', lreg M z z' = regroupOp M (φ z) (φ z') := fun _ _ => rfl
  ext ⟨x, ε⟩ ⟨x', ε'⟩
  rw [Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply]
  by_cases hx : x = x'
  · subst hx
    rw [ite_eq_left rfl, one_mul, hreg, hreg]
    refine hM.apply_eq (fun p hp => ?_) (fun p hp => ?_) fun p _ => ?_
    · obtain ⟨q, _ | l⟩ := p
      · exact absurd rfl (hS _ hp)
      · rfl
    · obtain ⟨q, _ | l⟩ := p
      · exact absurd rfl (hS _ hp)
      · rfl
    · obtain ⟨q, _ | l⟩ := p
      · simp [φ]
      · rfl
  · rw [ite_eq_right hx, zero_mul, hreg]
    obtain ⟨q, hq⟩ : ∃ q, x q ≠ x' q := by
      by_contra h
      push Not at h
      exact hx (funext h)
    refine hM.1 _ _ ⟨(q, none), fun h => hS _ h rfl, fun h => hq ?_⟩
    exact congrArg Prod.fst h

omit [DecidableEq Eb] in
/-- Products of operators on the environment of the data qubits, factor by factor. -/
theorem envM_mul (Gl Gl' : Matrix (Q → Lane R → F2) (Q → Lane R → F2) ℂ)
    (B B' : Matrix (LQ Q R → Eb) (LQ Q R → Eb) ℂ) :
    envM Gl B * envM Gl' B' = envM (Gl * Gl') (B * B') := by
  rw [envM, envM, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul]
  rfl

omit [Fintype Q] [DecidableEq Q] [Fintype Eb] [DecidableEq Eb] in
/-- The adjoint of an operator on the environment of the data qubits, factor by factor. -/
theorem envM_conjTranspose (Gl : Matrix (Q → Lane R → F2) (Q → Lane R → F2) ℂ)
    (B : Matrix (LQ Q R → Eb) (LQ Q R → Eb) ℂ) : (envM Gl B)ᴴ = envM Glᴴ Bᴴ := by
  rw [envM, envM, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker]

omit [DecidableEq Q] [Fintype Eb] in
/-- The identity on the environment of the data qubits. -/
theorem envM_one : envM (1 : Matrix (Q → Lane R → F2) (Q → Lane R → F2) ℂ)
    (1 : Matrix (LQ Q R → Eb) (LQ Q R → Eb) ℂ) = 1 := by
  rw [envM, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

omit [Fintype Q] [DecidableEq Q] [Fintype Eb] [DecidableEq Eb] in
/-- An operator on the environment of the data qubits is additive in the environment factor. -/
theorem envM_sum {ι : Type} (s : Finset ι)
    (Gl : Matrix (Q → Lane R → F2) (Q → Lane R → F2) ℂ)
    (B : ι → Matrix (LQ Q R → Eb) (LQ Q R → Eb) ℂ) :
    envM Gl (∑ i ∈ s, B i) = ∑ i ∈ s, envM Gl (B i) := by
  ext ε ε'
  simp only [envM, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.sum_apply,
    Finset.mul_sum]

/-! ### The walk as a `CNOT` on the data qubits -/

section WalkMap

variable {α : Type} [DecidableEq α]

/-- The basis map of a `CNOT` location; the identity for the other locations. -/
def cxF : QK α → (α → F2) → α → F2
  | .cx x y => cxMap x y
  | _ => id

/-- **The three `CNOT`s of a `SWAP` exchange the two values.** -/
theorem listComp_swapKs {x y : α} (h : x ≠ y) (σ : α → F2) :
    listComp cxF (swapKs x y) σ = σ ∘ Equiv.swap x y := by
  funext v
  simp only [swapKs, listComp_cons, listComp_nil, Function.comp_apply, id, cxF, cxMap]
  by_cases hx : v = x
  · subst hx
    simp only [Equiv.swap_apply_left, Function.update_apply, h, h.symm, ite_true, ite_false]
    generalize σ v = s
    generalize σ y = t
    revert s t
    decide
  · by_cases hy : v = y
    · subst hy
      simp only [Equiv.swap_apply_right, Function.update_apply, hx, Ne.symm hx, ite_true,
        ite_false]
      generalize σ v = s
      generalize σ x = t
      revert s t
      decide
    · simp [Function.update_apply, hx, hy, Equiv.swap_apply_of_ne_of_ne hx hy]

/-- **A `CNOT` conjugated by a `SWAP`** moves its target. -/
theorem swap_conj_cxMap {A x y : α} (hxy : x ≠ y) (hAx : A ≠ x) (hAy : A ≠ y) :
    listComp cxF (swapKs x y) ∘ cxMap A y ∘ listComp cxF (swapKs x y) = cxMap A x := by
  funext σ v
  simp only [Function.comp_apply, listComp_swapKs hxy, cxMap, Function.update_apply]
  by_cases hx : v = x
  · subst hx
    simp [Equiv.swap_apply_of_ne_of_ne hAx hAy]
  · by_cases hy : v = y
    · subst hy
      simp [hx, Ne.symm hx]
    · simp [hx, hy, Equiv.swap_apply_of_ne_of_ne hx hy]

/-- **The `CNOT`s of a walk along the path `p`**: the `SWAP`s along the path, the `CNOT` from `A`
to its end, the `SWAP`s back. -/
def walkU (A : α) (p : List α) (d : α) : List (QK α) :=
  (p.zip p.tail).flatMap (fun e => swapKs e.1 e.2) ++ [.cx A (p.getLast?.getD d)] ++
    (p.zip p.tail).reverse.flatMap fun e => swapKs e.1 e.2

/-- **The `CNOT`s of a walk act as the `CNOT` from `A` to the start of the path**, for a path
without repetition avoiding `A`. -/
theorem listComp_walkU (A d : α) :
    ∀ (x : α) (p : List α), (x :: p).Nodup → A ∉ x :: p →
      listComp cxF (walkU A (x :: p) d) = cxMap A x
  | x, [], _, _ => by simp [walkU, cxF]
  | x, y :: p, hnd, hA => by
    have key : walkU A (x :: y :: p) d = swapKs x y ++ walkU A (y :: p) d ++ swapKs x y := by
      simp [walkU, List.append_assoc]
    have hxy : x ≠ y := fun h => (List.nodup_cons.1 hnd).1 (h ▸ List.mem_cons_self)
    rw [key, listComp_append, listComp_append, listComp_walkU A d y p hnd.of_cons
      (fun h => hA (List.mem_cons_of_mem _ h))]
    exact swap_conj_cxMap hxy (fun h => hA (h ▸ List.mem_cons_self))
      (fun h => hA (h ▸ List.mem_cons_of_mem _ List.mem_cons_self))

end WalkMap

/-! ### Compositions of lists of families -/

section OfList

variable {X : Type} [Fintype X] [DecidableEq X]

/-- **Properties of the Kraus operators of a composition**: a property of matrices holding for
`1`, closed under products and holding for the Kraus operators of every member of the list. -/
theorem ofList_op_induction (P : Matrix X X ℂ → Prop) (h1 : P 1)
    (hmul : ∀ M N, P M → P N → P (M * N)) :
    ∀ {l : List (KFam X)}, (∀ F ∈ l, ∀ k, P (F.op k)) → ∀ p, P ((KFam.ofList l).op p)
  | [], _, _ => h1
  | F :: _, h, p => hmul _ _ (ofList_op_induction P h1 hmul
      (fun G hG => h G (List.mem_cons_of_mem F hG)) p.2) (h F List.mem_cons_self p.1)

/-- **A Kraus operator of the composition of two lists** is a Kraus operator of the second times
one of the first. -/
theorem ofList_append_op : ∀ (l₁ l₂ : List (KFam X)) (p : (KFam.ofList (l₁ ++ l₂)).idx),
    ∃ p₁ p₂, (KFam.ofList (l₁ ++ l₂)).op p = (KFam.ofList l₂).op p₂ * (KFam.ofList l₁).op p₁
  | [], _, p => ⟨(), p, (Matrix.mul_one _).symm⟩
  | F :: l₁, l₂, p => by
    obtain ⟨p₁, p₂, h⟩ := ofList_append_op l₁ l₂ p.2
    refine ⟨(p.1, p₁), p₂, ?_⟩
    change (KFam.ofList (l₁ ++ l₂)).op p.2 * F.op p.1 =
      (KFam.ofList l₂).op p₂ * ((KFam.ofList l₁).op p₁ * F.op p.1)
    rw [h, Matrix.mul_assoc]

end OfList

/-- **A composition of `CNOT` locations with environment factors** is the permutation of the
composed basis maps, times an environment factor. -/
theorem ofList_cx_op {α E ι : Type} [Fintype α] [DecidableEq α] [Fintype E] [DecidableEq E]
    (c : ι → QK α) (F : ι → KFam ((α → F2) × E)) :
    ∀ (ts : List ι), (∀ t ∈ ts, ∃ x y, c t = .cx x y ∧ ∀ k, ∃ B, (F t).op k = cxQ x y ⊗ₖ B) →
      ∀ p, ∃ B, (KFam.ofList (ts.map F)).op p = DepthOne.permM (listComp cxF (ts.map c)) ⊗ₖ B
  | [], _, _ => ⟨1, by
      change (1 : Matrix ((α → F2) × E) ((α → F2) × E) ℂ) = _
      rw [List.map_nil, listComp_nil, DepthOne.permM_id, Matrix.one_kronecker_one]⟩
  | t :: ts, h, p => by
    obtain ⟨x, y, hc, hk⟩ := h t List.mem_cons_self
    obtain ⟨B₁, h₁⟩ := ofList_cx_op c F ts (fun t' ht' => h t' (List.mem_cons_of_mem t ht')) p.2
    obtain ⟨B₂, h₂⟩ := hk p.1
    refine ⟨B₁ * B₂, ?_⟩
    change (KFam.ofList (ts.map F)).op p.2 * (F t).op p.1 = _
    rw [h₁, h₂, ← Matrix.mul_kronecker_mul, cxQ, permM_mul, List.map_cons, listComp_cons, hc]
    rfl

/-- A Kraus operator of the composition of a list split into two parts. -/
theorem ofList_op_of_eq_append {X : Type} [Fintype X] [DecidableEq X]
    {l l₁ l₂ : List (KFam X)} (h : l = l₁ ++ l₂) (p : (KFam.ofList l).idx) :
    ∃ p₁ p₂, (KFam.ofList l).op p = (KFam.ofList l₂).op p₂ * (KFam.ofList l₁).op p₁ := by
  subst h
  exact ofList_append_op _ _ p

/-- The members of the first `k` positions of `List.finRange N` are below `k`. -/
theorem val_lt_of_mem_take {N k : ℕ} {t : Fin N} (ht : t ∈ (List.finRange N).take k) :
    t.val < k := by
  obtain ⟨i, hi, rfl⟩ := List.mem_take_iff_getElem.1 ht
  simp only [List.getElem_finRange, Fin.val_cast]
  omega

/-- The members of `List.finRange N` after the first `k` positions are at least `k`. -/
theorem le_val_of_mem_drop {N k : ℕ} {t : Fin N} (ht : t ∈ (List.finRange N).drop k) :
    k ≤ t.val := by
  obtain ⟨i, hi, rfl⟩ := List.mem_drop_iff_getElem.1 ht
  simp only [List.getElem_finRange, Fin.val_cast]
  omega

/-- **The ideal walk regrouped**: a block of locations whose list is preparations of lane qubits
followed by `CNOT`s composing to the `CNOT` from `(a, none)` to `(b, none)`, every preparation
acting on its qubit and its environment, every `CNOT` ideal, has Kraus operators that, regrouped
by data qubit, are the `CNOT` from `a` to `b` times an operator on the environment. -/
theorem walk_ops {a b : Q} {P U L : List (QK (LQ Q R))} (hL : L = P ++ U)
    (hP : ∀ c ∈ P, ∃ y : LQ Q R, y.2 ≠ none ∧ c = .prep y)
    (hU : ∀ c ∈ U, ∃ x y, c = QK.cx x y)
    (hcomp : listComp cxF U = cxMap ((a, none) : LQ Q R) (b, none))
    (F : Fin L.length → KFam ((LQ Q R → F2) × (LQ Q R → Eb)))
    (hprep : ∀ t y, L[t.val] = .prep y → ∀ k, IsBlockLocal ((F t).op k) {y})
    (hcx : ∀ t x y, L[t.val] = .cx x y → ∀ k, ∃ B, (F t).op k = cxQ x y ⊗ₖ B)
    {l : List (KFam ((LQ Q R → F2) × (LQ Q R → Eb)))} (hl : l = (List.finRange L.length).map F)
    (p : (KFam.ofList l).idx) : ∃ B, lreg ((KFam.ofList l).op p) = cxQ a b ⊗ₖ B := by
  subst hl hL
  have hsplit : (List.finRange (P ++ U).length).map F =
      ((List.finRange (P ++ U).length).take P.length).map F ++
        ((List.finRange (P ++ U).length).drop P.length).map F := by
    rw [← List.map_append, List.take_append_drop]
  obtain ⟨p₁, p₂, hp⟩ := ofList_op_of_eq_append hsplit p
  have h1 : ∃ B, lreg ((KFam.ofList (((List.finRange (P ++ U).length).take P.length).map F)).op
      p₁) = 1 ⊗ₖ B := by
    refine ofList_op_induction (fun M => ∃ B, lreg M = 1 ⊗ₖ B)
      ⟨1, by rw [map_one, Matrix.one_kronecker_one]⟩
      (fun M N ⟨B, hB⟩ ⟨B', hB'⟩ => ⟨B * B', by
        rw [map_mul, hB, hB', ← Matrix.mul_kronecker_mul, Matrix.mul_one]⟩)
      (fun G hG k => ?_) p₁
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hG
    have htP := val_lt_of_mem_take ht
    obtain ⟨y, hy, hc⟩ := hP _ (List.getElem_mem htP)
    have hLt : (P ++ U)[t.val] = .prep y := by rw [List.getElem_append_left htP, hc]
    exact ⟨_, lreg_eq_one_kronecker (hprep t y hLt k) (by simpa using hy)⟩
  have h2 := ofList_cx_op (fun t => (P ++ U)[t.val]) F
    ((List.finRange (P ++ U).length).drop P.length) (fun t ht => ?_) p₂
  · have hmap : ((List.finRange (P ++ U).length).drop P.length).map (fun t => (P ++ U)[t.val]) =
        U := by
      rw [List.map_drop, List.map_getElem_finRange, List.drop_left]
    obtain ⟨B₁, hB₁⟩ := h1
    obtain ⟨B₂, hB₂⟩ := h2
    rw [hmap, hcomp] at hB₂
    refine ⟨envM 1 B₂ * B₁, ?_⟩
    rw [hp, map_mul, hB₁, hB₂, show DepthOne.permM (cxMap ((a, none) : LQ Q R) (b, none)) =
      liftI (fun q => ((q, none) : LQ Q R)) (cxQ a b) from
        (liftI_cxQ (ι := fun q => ((q, none) : LQ Q R)) (fun _ _ h => congrArg Prod.fst h)
          a b).symm, lreg_liftI_kronecker,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  · have htU := le_val_of_mem_drop ht
    obtain ⟨x, y, hc⟩ := hU _ (List.getElem_mem (show t.val - P.length < U.length by
      have := t.isLt
      simp only [List.length_append] at this
      omega))
    have hLt : (P ++ U)[t.val] = .cx x y := by rw [List.getElem_append_right htU, hc]
    exact ⟨x, y, hLt, hcx t x y hLt⟩

/-! ### Steps of memory-controlled instruments -/

section Steps

variable {N : ℕ} {L M Out' Rv : Type} [Fintype L] [DecidableEq L] [Fintype M] [DecidableEq M]
  [Fintype Rv] [DecidableEq Rv] {C : CMCircuit N L M Out'} {Fv : Finset (Fin (N + 2))}
  (r : C.ViewRealization Rv Fv)

/-- **A location whose instrument and memory update do not depend on the memory** acts on every
branch of the memory by its Kraus operators. -/
theorem step_of_fixed {y : Fin (N + 2)} {g : C.O y → Matrix L L ℂ} (hg : ∀ m, C.gate y m = g)
    (hu : ∀ m o, C.upd y m o = m) (ρ : M → Matrix (L × Rv) (L × Rv) ℂ) :
    (r.loc y).step ρ = fun m => (KFam.mk (r.I y) (r.op y g)).app (ρ m) := by
  funext m'
  simp only [CKFam.step, CMCircuit.ViewRealization.loc, hg, hu]
  rw [Finset.sum_eq_single m' (fun m _ hm => Finset.sum_eq_zero fun k _ => ite_eq_right hm)
    (fun h => absurd (mem_univ _) h)]
  exact Finset.sum_congr rfl fun k _ => ite_eq_left rfl

/-- **Locations whose instruments and memory updates do not depend on the memory**, applied in
order, act on every branch of the memory by the composition of their families. -/
theorem listComp_step_of_fixed {ι : Type} (f : ι → Fin (N + 2))
    (g : ∀ t, C.O (f t) → Matrix L L ℂ) :
    ∀ (l : List ι), (∀ t ∈ l, (∀ m, C.gate (f t) m = g t) ∧ ∀ m o, C.upd (f t) m o = m) →
      ∀ ρ : M → Matrix (L × Rv) (L × Rv) ℂ,
        listComp (fun t => (r.loc (f t)).step) l ρ = fun m =>
          (KFam.ofList (l.map fun t => KFam.mk (r.I (f t)) (r.op (f t) (g t)))).app (ρ m)
  | [], _, ρ => funext fun m => (KFam.app_one (ρ m)).symm
  | t :: l, h, ρ => by
    rw [listComp_cons, Function.comp_apply, step_of_fixed r (h t List.mem_cons_self).1
      (h t List.mem_cons_self).2,
      listComp_step_of_fixed f g l fun t' ht' => h t' (List.mem_cons_of_mem t ht')]
    funext m
    exact (KFam.app_comp _ _ _).symm

end Steps

/-- **An instrument followed by a fixed family**: its step, then the family on every branch. -/
theorem step_uni_comp {X M I : Type} [Fintype X] [Fintype M] [DecidableEq M] [Fintype I]
    (E : KFam X) (op : M → I → Matrix X X ℂ) (nxt : M → I → M) (ρ : M → Matrix X X ℂ) :
    (CKFam.uni (I × E.idx) (fun m p => E.op p.2 * op m p.1) fun m p => nxt m p.1).step ρ =
      fun m => E.app ((CKFam.uni I op nxt).step ρ m) := by
  funext m'
  simp only [CKFam.step, CKFam.uni, KFam.app, Matrix.mul_sum, Matrix.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  refine (Fintype.sum_prod_type _).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- A fixed family applied on every branch, summed over the fibres of a projection. -/
theorem fibreSum_app {X M D : Type} [Fintype X] [Fintype M] [DecidableEq D]
    (proj : M → D) (K : KFam X) (σ : M → Matrix X X ℂ) :
    fibreSum proj (fun m => K.app (σ m)) = fun d => K.app (fibreSum proj σ d) := by
  funext d
  simp only [fibreSum, KFam.app, Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_comm

/-! ### Regrouped families -/

/-- **A family of the converted circuit, regrouped by data qubit.** -/
noncomputable def lmap (K : KFam ((LQ Q R → F2) × (LQ Q R → Eb))) :
    KFam ((Q → F2) × (Q → LEb R Eb)) :=
  ⟨K.idx, fun k => lreg (K.op k)⟩

omit [DecidableEq Eb] in
/-- Applying a family commutes with the regrouping. -/
theorem lreg_app (K : KFam ((LQ Q R → F2) × (LQ Q R → Eb)))
    (X : Matrix ((LQ Q R → F2) × (LQ Q R → Eb)) ((LQ Q R → F2) × (LQ Q R → Eb)) ℂ) :
    lreg (K.app X) = (lmap K).app (lreg X) := by
  simp only [KFam.app, lmap, map_sum, map_mul, lreg_conjTranspose]
  rfl

/-- The regrouping of a trace-preserving family is trace preserving. -/
theorem isTP_lmap {K : KFam ((LQ Q R → F2) × (LQ Q R → Eb))} (hK : K.IsTP) :
    (lmap (Eb := Eb) K).IsTP := by
  change ∑ k : K.idx, (lreg (K.op k))ᴴ * lreg (K.op k) = 1
  simp only [← lreg_conjTranspose, ← map_mul, ← map_sum]
  rw [hK, map_one]

omit [DecidableEq Eb] in
/-- **An instrument of the converted circuit, regrouped by data qubit.** -/
theorem step_uni_lreg {M I : Type} [Fintype M] [DecidableEq M] [Fintype I]
    (op : M → I → Matrix ((LQ Q R → F2) × (LQ Q R → Eb)) ((LQ Q R → F2) × (LQ Q R → Eb)) ℂ)
    (nxt : M → I → M)
    (ρ : M → Matrix ((LQ Q R → F2) × (LQ Q R → Eb)) ((LQ Q R → F2) × (LQ Q R → Eb)) ℂ) :
    (CKFam.uni I (fun m p => lreg (op m p)) nxt).step (fun m => lreg (ρ m)) =
      fun m' => lreg ((CKFam.uni I op nxt).step ρ m') := by
  funext m'
  simp only [CKFam.step, CKFam.uni, map_sum]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun p _ => ?_
  by_cases h : nxt m p = m'
  · simp only [h, ite_true, map_mul, lreg_conjTranspose]
  · simp only [h, ite_false, map_zero]

/-! ### The locations of the blocks -/

/-- The instrument of a `CNOT` location is the `CNOT`. -/
theorem QK.gate_eq_cxQ {α : Type} [Fintype α] [DecidableEq α] {c : QK α} {x y : α}
    (h : c = .cx x y) (m : α → F2) (o : c.op.O) : c.op.gate m o = cxQ x y := by
  subst h
  rfl

/-- A preparation or a `CNOT` neither reads nor writes the memory. -/
theorem QK.fixed_of_prep_or_cx {α : Type} [Fintype α] [DecidableEq α] {c : QK α}
    (h : (∃ y, c = .prep y) ∨ ∃ y y', c = .cx y y') :
    (∀ m, c.op.gate m = c.op.gate 0) ∧ ∀ m o, c.op.upd m o = m := by
  rcases h with ⟨y, rfl⟩ | ⟨y, y', rfl⟩ <;> exact ⟨fun _ => rfl, fun _ _ => rfl⟩

/-- A `CNOT` location does not write the memory. -/
theorem QK.upd_of_eq_cx {α : Type} [DecidableEq α] {c : QK α} {x y : α} (h : c = .cx x y)
    (m : α → F2) (o : c.op.O) : c.op.upd m o = m := by
  subst h
  rfl

omit [Fintype Q] in
/-- The measurements of a location placed on the data qubits write the slots of the data
qubits. -/
theorem lensOK_op (a : QK Q) : LensOK (fun q => ((q, none) : LQ Q R)) lres a.op := by
  intro x w h m o
  cases a <;> simp only [QK.op, reduceCtorEq, false_or, or_false, MemEC.QOp.meas.injEq,
    MemEC.QOp.measX.injEq] at h
  all_goals
    obtain ⟨rfl, rfl⟩ := h
    funext q
    simp [lres, Function.update_apply]

/-- The memory of the converted circuit with data slots `m` and lane slots `0`. -/
def lext (m : Q → F2) : LQ Q R → F2 := fun p => p.2.elim (m p.1) fun _ => 0

omit [Fintype Q] [DecidableEq Q] in
/-- The data slots of `lext m` are `m`. -/
theorem lres_lext (m : Q → F2) : lres (lext (R := R) m) = m :=
  rfl

/-- The list `0, …, N - 1` is `0` followed by its tail. -/
theorem finRange_eq_cons_tail {N : ℕ} (h : 0 < N) :
    List.finRange N = ⟨0, h⟩ :: (List.finRange N).tail := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
  rw [List.finRange_succ]
  rfl

/-- The tail of `0, …, N - 1` avoids `0`. -/
theorem pos_of_mem_tail_finRange {N : ℕ} {t : Fin N} (ht : t ∈ (List.finRange N).tail) :
    0 < t.val := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ht
  simp [List.getElem_tail, List.getElem_finRange]

omit [DecidableEq Eb] in
/-- The trace of an operator of the converted circuit is that of its regrouping. -/
theorem trace_lreg
    (M : Matrix ((LQ Q R → F2) × (LQ Q R → Eb)) ((LQ Q R → F2) × (LQ Q R → Eb)) ℂ) :
    (lreg M).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag, lreg_apply]
  exact Equiv.sum_comp (lregEquiv Q R Eb).symm fun x => M x x

/-- The lane registers in `|0⟩`, as a vector. -/
noncomputable def lzv : (Q → Lane R → F2) → ℂ :=
  Pi.single 0 1

/-- The lane registers in `|0⟩`. -/
noncomputable def lzero : Matrix (Q → Lane R → F2) (Q → Lane R → F2) ℂ :=
  Matrix.vecMulVec lzv (star lzv)

/-- **An ideal location followed by a family acting on the environment only** is an ideal
location of the same instrument, reporting the same outcomes. -/
theorem IdealCM.isEnvTP_comp {L Rv : Type} [Fintype L] [DecidableEq L] [Fintype Rv]
    [DecidableEq Rv] {G : KFam L} {F E : KFam (L × Rv)} {cl : F.idx → G.idx}
    (h : IdealCM G F cl) (hE : E.IsEnvTP) : IdealCM G (E.comp F) fun p => cl p.1 := by
  classical
  obtain ⟨A, hA, hs⟩ := h
  obtain ⟨B, hB, hsB⟩ := hE
  refine ⟨fun p => B p.2 * A p.1, fun p => ?_, fun a => ?_⟩
  · change E.op p.2 * F.op p.1 = _
    rw [hA, hB, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  · have ha := hs a
    rw [Finset.sum_filter] at ha ⊢
    rw [KFam.sum_comp_idx]
    calc ∑ k, ∑ g, (if cl k = a then (B g * A k)ᴴ * (B g * A k) else 0)
        = ∑ k, if cl k = a then (A k)ᴴ * (∑ g, (B g)ᴴ * B g) * A k else 0 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          split_ifs
          · rw [Matrix.mul_sum, Matrix.sum_mul]
            refine Finset.sum_congr rfl fun g _ => ?_
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          · simp
      _ = 1 := by
          simp only [hsB, Matrix.mul_one]
          exact ha

/-- **A trace-preserving family whose Kraus operators are a `CNOT` times operators on the
environment** is an ideal location of the `CNOT`. -/
theorem idealCM_of_cx {E : Type} [Fintype E] [DecidableEq E] {c : QK Q} {x y : Q}
    (hc : c = .cx x y) (hxy : x ≠ y) (m : Q → F2) {K : KFam ((Q → F2) × E)} (hK : K.IsTP)
    (hop : ∀ k, ∃ B, K.op k = cxQ x y ⊗ₖ B) (cl : K.idx → c.op.O) :
    IdealCM ⟨c.op.O, c.op.gate m⟩ K cl := by
  classical
  subst hc
  choose B hB using hop
  refine ⟨B, hB, fun a => ?_⟩
  have hall : ∀ k, cl k = a := fun k => rfl
  simp only [Finset.sum_filter, hall, ite_true]
  have h1 : ∑ k, (K.op k)ᴴ * K.op k = 1 := hK
  simp only [hB, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, cxQ_unitary hxy,
    ← HilbertExRec.kronecker_sum] at h1
  ext e e'
  have h2 := congrFun (congrFun h1 (0, e)) (0, e')
  simpa [Matrix.kroneckerMap_apply, Matrix.one_apply] using h2

omit [DecidableEq Eb] in
/-- The identity on the converted circuit times an operator on the environments, regrouped. -/
theorem lreg_one_kronecker (B : Matrix (LQ Q R → Eb) (LQ Q R → Eb) ℂ) :
    lreg ((1 : Matrix (LQ Q R → F2) (LQ Q R → F2) ℂ) ⊗ₖ B) = 1 ⊗ₖ envM 1 B := by
  refine lreg_kronecker (fun σ σ' => ?_) B
  simp only [Matrix.one_apply]
  by_cases h : σ = σ'
  · subst h
    simp
  · have h' : ¬(lres σ = lres σ' ∧ lanes σ = lanes σ') := fun ⟨h1, h2⟩ =>
      h (funext fun ⟨q, o⟩ => o.casesOn (congrFun h1 q) fun l => congrFun (congrFun h2 q) l)
    rw [ite_eq_right h]
    by_cases h1 : lres σ = lres σ'
    · rw [ite_eq_left h1, ite_eq_right fun h2 => h' ⟨h1, h2⟩, mul_zero]
    · rw [ite_eq_right h1, zero_mul]

/-- **A family acting on the environments only, regrouped**, acts on the environment only. -/
theorem isEnvTP_lmap {K : KFam ((LQ Q R → F2) × (LQ Q R → Eb))} (hK : K.IsEnvTP) :
    (lmap K).IsEnvTP := by
  obtain ⟨B, hB, hs⟩ := hK
  refine ⟨fun k => envM 1 (B k), fun k => ?_, ?_⟩
  · change lreg (K.op k) = _
    rw [hB k, lreg_one_kronecker]
  · change ∑ k : K.idx, (envM 1 (B k))ᴴ * envM 1 (B k) = 1
    simp only [envM_conjTranspose, envM_mul, Matrix.conjTranspose_one, Matrix.one_mul]
    rw [← envM_sum, hs, envM_one]

/-- **An ideal location of a location placed on the data qubits, regrouped**, is an ideal
location of the location. -/
theorem idealCM_lmap {G : KFam (Q → F2)} {G' : KFam (LQ Q R → F2)}
    {K : KFam ((LQ Q R → F2) × (LQ Q R → Eb))} {cl : K.idx → G'.idx} (φ : G'.idx → G.idx)
    (ψ : G.idx → G'.idx) (hφ : ∀ o a, φ o = a ↔ o = ψ a)
    (hG : ∀ o, G'.op o = liftI (fun q => ((q, none) : LQ Q R)) (G.op (φ o)))
    (h : IdealCM G' K cl) : IdealCM G (lmap K) fun k => φ (cl k) := by
  classical
  obtain ⟨B, hB, hs⟩ := h
  refine ⟨fun k => envM 1 (B k), fun k => ?_, fun a => ?_⟩
  · change lreg (K.op k) = _
    rw [hB k, hG, lreg_liftI_kronecker]
  · have h2 : ∑ k with φ (cl k) = a, (B k)ᴴ * B k = 1 := by
      rw [← hs (ψ a)]
      exact Finset.sum_congr (Finset.filter_congr fun k _ => hφ (cl k) a) fun _ _ => rfl
    calc _ = ∑ k with φ (cl k) = a, envM 1 ((B k)ᴴ * B k) :=
          Finset.sum_congr rfl fun k _ => by
            rw [envM_conjTranspose, envM_mul, Matrix.conjTranspose_one, Matrix.one_mul]
      _ = 1 := by rw [← envM_sum, h2, envM_one]

omit [DecidableEq Eb] in
/-- **Reading the diagonal of the regrouping**: a sum over the registers and environments of the
original circuit is a sum over those of the converted circuit. -/
theorem sum_filter_lregEquiv (P : (Q → F2) → Prop) [DecidablePred P]
    (f : (LQ Q R → F2) × (LQ Q R → Eb) → ℝ) :
    ∑ x with P x, ∑ ε, f ((lregEquiv Q R Eb).symm (x, ε)) = ∑ σ with P (lres σ), ∑ e, f (σ, e) := by
  calc ∑ x with P x, ∑ ε, f ((lregEquiv Q R Eb).symm (x, ε))
      = ∑ z ∈ univ.filter P ×ˢ univ, f ((lregEquiv Q R Eb).symm z) :=
        (Finset.sum_product' _ _ fun x ε => f ((lregEquiv Q R Eb).symm (x, ε))).symm
    _ = ∑ w ∈ univ.filter (fun σ => P (lres σ)) ×ˢ univ, f w :=
        Finset.sum_equiv (lregEquiv Q R Eb).symm (fun z => by
          simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
          exact Iff.rfl) fun _ _ => rfl
    _ = _ := Finset.sum_product' _ _ fun σ e => f (σ, e)

namespace QSpec

variable {n : ℕ} {Out : Type}

open scoped Classical in
/-- **A memory of the converted circuit selecting the instrument `g` at `j`**, if there is
one. -/
noncomputable def lmOf (A : QSpec Q n Out) (R : ℕ) (j : Fin (n + 2))
    (g : A.circuit.O j → Matrix (Q → F2) (Q → F2) ℂ) : LQ Q R → F2 :=
  lext (if h : ∃ m, A.circuit.gate j m = g then h.choose else 0)

/-- The memory `lmOf` selects, at `j`, the instrument it was built from. -/
theorem gate_lmOf (A : QSpec Q n Out) (R : ℕ) (j : Fin (n + 2)) (m : Q → F2) :
    A.circuit.gate j (lres (A.lmOf R j (A.circuit.gate j m))) = A.circuit.gate j m := by
  have h : ∃ m', A.circuit.gate j m' = A.circuit.gate j m := ⟨m, rfl⟩
  rw [lmOf, lres_lext, dite_eq_left h]
  exact h.choose_spec

end QSpec

end MemTower

end HilbertMB
