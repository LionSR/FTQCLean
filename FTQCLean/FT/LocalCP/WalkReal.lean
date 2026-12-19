/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Universal.ParAbsorb
import FTQCLean.FT.LocalCP.Walk

/-!
# Noise on the circuit on two lines is noise on the original circuit

Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.2.2 (L14262–14355): the `SWAP`s that move a qubit next to its partner are locations
like any other, and a fault in them counts as a fault of the gate they serve. With
Definitions 10.2, 10.3 (faults are CP maps with an environment) and Lemma 14.5 (block-local
faults).

The conversion to two lines `QSpec.lconv` (`FTQCLean.FT.LocalCP.Walk`) is a refinement of
block-local noise: a realization of the converted circuit with block-local faults seeing the
selected gate is a realization of the original circuit, the location `j` being the composite of
its block, with the same outcome distribution (`QSpec.exists_real_lconv`). The data qubit `q`
keeps its register; the lanes of `q`, their registers and environments, and the environment of
`(q, none)` together form the environment of the block `q` (`lregEquiv`). The ideal walk is the
`CNOT` on the data qubits times the preparation of the lane, which acts on the environment only.
The preparations of the prefix act on lane qubits only; their effect, faulty or not, is absorbed
into the initial state of the environment, which the class of noise leaves arbitrary.

**Scope restriction (class of noise):** every qubit, lane qubits included, has its own
environment, as in Definitions 10.2, 10.3 and Lemma 14.5; the lanes of a data qubit are its
own. A model in which the environment is attached to a site of the lines, and passes from one
qubit to the next one placed there, is not covered: it would let a fault carry quantum
information between blocks (compare `FTQCLean.FT.ExRec.HilbertSharedEnv`).

## Main definitions

* `LEb`, `lregEquiv`: the environment of a block of the original circuit, and the regrouping of
  the register and environments of the converted circuit.
* `lreg`: the regrouping of operators along `lregEquiv`.
* `walkU`: the `CNOT`s of a walk, which act as one `CNOT` on the data qubits.
* `QSpec.lenv`: the initial environment of the blocks, the effect of the prefix on the lanes in
  `|0⟩` and the initial environment.
* `QSpec.lReal`: the realization of the original circuit whose location `j` is the composite of
  its block, regrouped.

## Main statements

* `isBlockLocal_lreg`: an operator local on qubits `(q, o)` with `q ∈ T` is block-local on `T`
  after the regrouping.
* `listComp_walkU`: the `CNOT`s of a walk along a path avoiding `A` map the basis as the `CNOT`
  from `A` to the start of the path.
* `QSpec.idealCM_lblock`: the block of a location outside `lbad`, regrouped, is an ideal location
  of the original circuit.
* `QSpec.out_lReal`: `lReal` has the outcome distribution of the converted circuit.
* `QSpec.exists_real_lconv`, `QSpec.exists_advNoise_lconv`: realizations and adversarial noise of
  the converted circuit are realizations and noise of the original circuit; the rate of a
  location is at most the sum of the rates of its block.
* `QSpec.profileReduces_lconv`: the two rates; a location stands for at most `7 R + 1`
  locations, an injection for itself.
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
/-- **The block of a location which is not a `CNOT`** is the location placed on the data
qubits. -/
theorem lblock_of_not_cx (col : Q → ℕ) (R : ℕ) {a : QK Q} (ha : ¬∃ x y, a = .cx x y) :
    lblock col R a = [conv (fun q => ((q, none) : LQ Q R)) lres a.op] := by
  cases a with
  | cx x y => exact absurd ⟨x, y, rfl⟩ ha
  | _ => rfl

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

omit [Fintype Q] [DecidableEq Q] in
/-- **A walk** is the preparation of its lane, then the `CNOT`s of `walkU`. -/
theorem walkKs_eq_append (col : Q → ℕ) (R : ℕ) (a b : Q) :
    walkKs col R a b =
      (walkPath R (decide (col b < col a)) (walkDist col a b + 1) b).tail.map QK.prep ++
        walkU ((a, none) : LQ Q R) (walkPath R (decide (col b < col a))
          (walkDist col a b + 1) b) (b, none) := by
  simp [walkKs, walkU, List.append_assoc]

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

/-- The first location of the block of `j`. -/
def lt0 (A : QSpec Q n Out) (col : Q → ℕ) (R : ℕ) (j : Fin (n + 2)) :
    Fin (A.lblockI col R j.succ).length :=
  ⟨0, length_lblock_pos col R (A.kind j)⟩

/-- A location of the block of `j` other than the first comes from a `CNOT`. -/
theorem exists_cx_of_pos (A : QSpec Q n Out) (col : Q → ℕ) (R : ℕ) {j : Fin (n + 2)}
    {t : Fin (A.lblockI col R j.succ).length} (ht : 0 < t.val) : ∃ x y, A.kind j = .cx x y := by
  by_contra hc
  have h := t.isLt
  change t.val < (lblock col R (A.kind j)).length at h
  rw [lblock_of_not_cx col R hc, List.length_singleton] at h
  omega

/-- **The locations of a walk, and the later locations of a block, are fixed**: preparations
and `CNOT`s. -/
theorem fixed_lEq (A : QSpec Q n Out) (col : Q → ℕ) (R : ℕ) {j : Fin (n + 2)}
    (t : Fin (A.lblockI col R j.succ).length) (h : (∃ x y, A.kind j = .cx x y) ∨ 0 < t.val) :
    (∀ m, (A.lconv col R).circuit.gate (A.lEq col R ⟨j.succ, t⟩) m =
        (A.lconv col R).circuit.gate (A.lEq col R ⟨j.succ, t⟩) 0) ∧
      ∀ m o, (A.lconv col R).circuit.upd (A.lEq col R ⟨j.succ, t⟩) m o = m := by
  obtain ⟨x, y, hxy⟩ := h.elim id (A.exists_cx_of_pos col R)
  have hmem := A.lconv_kind_mem_succ col R j t
  rw [hxy] at hmem
  refine QK.fixed_of_prep_or_cx ?_
  rcases walkKs_cases hmem with ⟨z, -, hz⟩ | ⟨z, z', -, -, -, hz⟩ | ⟨z, -, hz⟩
  · exact Or.inl ⟨z, hz⟩
  · exact Or.inr ⟨z, z', hz⟩
  · exact Or.inr ⟨_, z, hz⟩

/-- The locations of the block of a location which is not a `CNOT` are that location on the data
qubits. -/
theorem lconv_kind_of_not_cx (A : QSpec Q n Out) (col : Q → ℕ) (R : ℕ) {j : Fin (n + 2)}
    (hc : ¬∃ x y, A.kind j = .cx x y) (t : Fin (A.lblockI col R j.succ).length) :
    (A.lconv col R).kind (A.lEq col R ⟨j.succ, t⟩) =
      conv (fun q => ((q, none) : LQ Q R)) lres (A.kind j).op := by
  have hmem := A.lconv_kind_mem_succ col R j t
  rw [lblock_of_not_cx col R hc] at hmem
  exact List.mem_singleton.1 hmem

/-- **The instrument selected at a location of the block of `j`** depends on the memory only
through the instrument selected at `j`. -/
theorem gate_lEq_congr (A : QSpec Q n Out) (col : Q → ℕ) (R : ℕ) {j : Fin (n + 2)}
    (t : Fin (A.lblockI col R j.succ).length) {m₁ m₂ : LQ Q R → F2}
    (h : A.circuit.gate j (lres m₁) = A.circuit.gate j (lres m₂)) :
    (A.lconv col R).circuit.gate (A.lEq col R ⟨j.succ, t⟩) m₁ =
      (A.lconv col R).circuit.gate (A.lEq col R ⟨j.succ, t⟩) m₂ := by
  by_cases hc : ∃ x y, A.kind j = .cx x y
  · have hf := (A.fixed_lEq col R t (Or.inl hc)).1
    rw [hf m₁, hf m₂]
  · have hk := A.lconv_kind_of_not_cx col R hc t
    have hι : Function.Injective fun q => ((q, none) : LQ Q R) :=
      fun _ _ h => congrArg Prod.fst h
    funext o
    change ((A.lconv col R).kind _).op.gate m₁ o = ((A.lconv col R).kind _).op.gate m₂ o
    rw [toO_gate hι hk m₁ o, toO_gate hι hk m₂ o]
    exact congrArg (fun g : A.circuit.O j → Matrix (Q → F2) (Q → F2) ℂ =>
      liftI (fun q => ((q, none) : LQ Q R)) (g (toO hk o))) h

open scoped Classical in
/-- **The outcome of the location `j` read from that of a location of its block.** -/
noncomputable def lcvt (A : QSpec Q n Out) (col : Q → ℕ) (R : ℕ) (j : Fin (n + 2))
    (t : Fin (A.lblockI col R j.succ).length)
    (o : (A.lconv col R).circuit.O (A.lEq col R ⟨j.succ, t⟩)) : A.circuit.O j :=
  if h : (A.lconv col R).kind (A.lEq col R ⟨j.succ, t⟩) =
      conv (fun q => ((q, none) : LQ Q R)) lres (A.kind j).op then toO h o
  else defO (A.kind j).op

/-- The outcome read at a location of the block of a location which is not a `CNOT`. -/
theorem lcvt_of_not_cx (A : QSpec Q n Out) (col : Q → ℕ) (R : ℕ) {j : Fin (n + 2)}
    (hc : ¬∃ x y, A.kind j = .cx x y) (t : Fin (A.lblockI col R j.succ).length)
    (o : (A.lconv col R).circuit.O (A.lEq col R ⟨j.succ, t⟩)) :
    A.lcvt col R j t o = toO (A.lconv_kind_of_not_cx col R hc t) o :=
  dite_eq_left _

/-- **The memory update at a location of the block of `j`**, on the data slots, is that of `j`
with the outcome read by `lcvt`. -/
theorem lres_upd (A : QSpec Q n Out) (col : Q → ℕ) (R : ℕ) {j : Fin (n + 2)}
    (t : Fin (A.lblockI col R j.succ).length) (m : LQ Q R → F2)
    (o : (A.lconv col R).circuit.O (A.lEq col R ⟨j.succ, t⟩)) :
    lres ((A.lconv col R).circuit.upd (A.lEq col R ⟨j.succ, t⟩) m o) =
      A.circuit.upd j (lres m) (A.lcvt col R j t o) := by
  by_cases hc : ∃ x y, A.kind j = .cx x y
  · obtain ⟨x, y, hxy⟩ := hc
    rw [(A.fixed_lEq col R t (Or.inl ⟨x, y, hxy⟩)).2]
    exact (QK.upd_of_eq_cx hxy _ _).symm
  · have hk := A.lconv_kind_of_not_cx col R hc t
    rw [A.lcvt_of_not_cx col R hc t o]
    exact toO_upd hk (lensOK_op _) m o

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

omit [DecidableEq Eb] in
/-- **The input of the converted circuit, regrouped**: the input of the circuit on the data
qubits, the lanes in `|0⟩` in the environment. -/
theorem lreg_inState_kronecker (A : QSpec Q n Out) (col : Q → ℕ) (R : ℕ)
    (E : Matrix (LQ Q R → Eb) (LQ Q R → Eb) ℂ) :
    lreg ((A.lconv col R).circuit.inState ⊗ₖ E) = A.circuit.inState ⊗ₖ envM lzero E := by
  have hl : ∀ σ : LQ Q R → F2, lInput (R := R) A.input σ =
      A.input (lres σ) * lzv (lanes σ) := by
    intro σ
    unfold lInput
    by_cases h' : lanes σ = 0
    · rw [ite_eq_left (show ∀ (q : Q) (l : Lane R), σ (q, some l) = 0 from
        fun q l => congrFun (congrFun h' q) l), lzv, h', Pi.single_eq_same, mul_one]
    · rw [ite_eq_right (show ¬∀ (q : Q) (l : Lane R), σ (q, some l) = 0 from
        fun h'' => h' (funext fun q => funext fun l => h'' q l)), lzv,
        Pi.single_eq_of_ne h', mul_zero]
  refine lreg_kronecker (fun σ σ' => ?_) E
  change lInput A.input σ * star (lInput A.input σ') = A.input (lres σ) *
    star (A.input (lres σ')) * (lzv (lanes σ) * star (lzv (lanes σ')))
  rw [hl σ, hl σ', star_mul']
  ring

/-- **The blocks of the converted circuit, in order**: the locations of the block `i` are
`lEq ⟨i, t⟩`. -/
theorem filter_lEq (A : QSpec Q n Out) (col : Q → ℕ) (R : ℕ) (i : Fin (n + 3)) :
    ((List.finRange (A.ln col R + 2)).filter fun y => ((A.lEq col R).symm y).1.val = i.val) =
      (List.finRange (A.lblockI col R i).length).map fun t => A.lEq col R ⟨i, t⟩ := by
  have hinj : Function.Injective fun t : Fin (A.lblockI col R i).length => A.lEq col R ⟨i, t⟩ :=
    fun s t h => eq_of_heq (Sigma.mk.inj_iff.1 ((A.lEq col R).injective h)).2
  refine List.Perm.eq_of_pairwise (le := (· < ·)) (fun a b _ _ h1 h2 => absurd (h1.trans h2)
    (lt_irrefl a)) ((List.pairwise_lt_finRange _).filter _) ?_ ?_
  · rw [List.pairwise_map]
    refine (List.pairwise_lt_finRange _).imp fun {s t} hst => ?_
    exact (A.lEq_lt_iff col R).2 (Or.inr ⟨rfl, hst⟩)
  · refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _)
      ((List.nodup_finRange _).map hinj)).2 fun y => ?_
    simp only [List.mem_filter, List.mem_finRange, true_and, List.mem_map, decide_eq_true_eq]
    constructor
    · intro h
      obtain ⟨⟨i', t⟩, rfl⟩ := (A.lEq col R).surjective y
      rw [Equiv.symm_apply_apply] at h
      obtain rfl := Fin.ext h
      exact ⟨t, rfl⟩
    · rintro ⟨t, rfl⟩
      rw [Equiv.symm_apply_apply]

/-- **The locations of the converted circuit, applied in order**: the prefix, then the blocks
in the order of the original circuit. -/
theorem listComp_lconv {α : Type*} (A : QSpec Q n Out) (col : Q → ℕ) (R : ℕ)
    (T : Fin (A.ln col R + 2) → α → α) :
    listComp T (List.finRange (A.ln col R + 2)) =
      listComp (fun j : Fin (n + 2) => listComp T
        ((List.finRange (A.lblockI col R j.succ).length).map fun t => A.lEq col R ⟨j.succ, t⟩))
          (List.finRange (n + 2)) ∘
        listComp T ((List.finRange (A.lblockI col R 0).length).map fun t =>
          A.lEq col R ⟨0, t⟩) := by
  rw [listComp_finRange_regroup T (fun y => ((A.lEq col R).symm y).1.val)
    (fun y => ((A.lEq col R).symm y).1.isLt) fun a b hab hba => absurd hba (not_lt.2 ?_),
    List.range_succ_eq_map, listComp_cons, ← List.map_coe_finRange_eq_range, List.map_map,
    listComp_map]
  · exact congrArg₂ (· ∘ ·) (congrArg (fun F => listComp F (List.finRange (n + 2)))
      (funext fun j => congrArg (listComp T) (filter_lEq A col R j.succ)))
      (congrArg (listComp T) (filter_lEq A col R 0))
  · have h := (A.lEq_lt_iff col R (p := (A.lEq col R).symm a) (p' := (A.lEq col R).symm b)).1
      (by rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply])
    rcases h with h | ⟨h, -⟩
    · exact Nat.le_of_lt h
    · rw [h]

section Real

variable {A : QSpec Q n Out} {col : Q → ℕ} {F' : Finset (Fin (A.ln col R + 2))}
  (rr : (A.lconv col R).circuit.ViewLocalRealization (A.lconv col R).blk Eb F')

/-- **The location `y` of the converted circuit** with the instrument selected at the memory
`0`, as a family of Kraus operators. -/
noncomputable def lfix (y : Fin (A.ln col R + 2)) : KFam ((LQ Q R → F2) × (LQ Q R → Eb)) :=
  ⟨rr.I y, rr.op y ((A.lconv col R).circuit.gate y 0)⟩

/-- **The later locations of the block of `j`**, applied in order, as one family. -/
noncomputable def lrest (j : Fin (n + 2)) : KFam ((LQ Q R → F2) × (LQ Q R → Eb)) :=
  KFam.ofList (((List.finRange (A.lblockI col R j.succ).length).tail).map fun t =>
    lfix rr (A.lEq col R ⟨j.succ, t⟩))

/-- **The first location of the block of `j`**, with the instrument it selects at a memory
selecting `g` at `j`. -/
noncomputable def lfirst (j : Fin (n + 2)) (g : A.circuit.O j → Matrix (Q → F2) (Q → F2) ℂ) :
    KFam ((LQ Q R → F2) × (LQ Q R → Eb)) :=
  ⟨rr.I (A.lEq col R ⟨j.succ, A.lt0 col R j⟩),
    rr.op _ ((A.lconv col R).circuit.gate _ (A.lmOf R j g))⟩

/-- **The prefix**, applied in order, as one family. -/
noncomputable def lpre : KFam ((LQ Q R → F2) × (LQ Q R → Eb)) :=
  KFam.ofList ((List.finRange (A.lblockI col R 0).length).map fun t =>
    lfix rr (A.lEq col R ⟨0, t⟩))

/-- A location of the converted circuit is trace preserving. -/
theorem isTP_lfix (y : Fin (A.ln col R + 2)) : (lfix rr y).IsTP :=
  rr.tp y 0

/-- The later locations of a block are trace preserving. -/
theorem isTP_lrest (j : Fin (n + 2)) : (lrest rr j).IsTP := by
  refine KFam.isTP_ofList fun F hF => ?_
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 hF
  exact isTP_lfix rr _

/-- The first location of a block is trace preserving. -/
theorem isTP_lfirst (j : Fin (n + 2)) (g : A.circuit.O j → Matrix (Q → F2) (Q → F2) ℂ) :
    (lfirst rr j g).IsTP :=
  rr.tp _ _

/-- The prefix is trace preserving. -/
theorem isTP_lpre : (lpre rr).IsTP := by
  refine KFam.isTP_ofList fun F hF => ?_
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 hF
  exact isTP_lfix rr _

/-- **The prefix acts on the lane qubits only.** -/
theorem isBlockLocal_lpre (k : (lpre rr).idx) :
    IsBlockLocal ((lpre rr).op k) (univ.filter fun x : LQ Q R => x.2 ≠ none) := by
  refine KFam.isBlockLocal_ofList (fun F hF k => ?_) k
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 hF
  obtain ⟨q, l, hz⟩ := A.lconv_kind_zero col R t
  refine (rr.loc_local _ 0 k).mono fun x hx => ?_
  rw [QSpec.blk, hz] at hx
  simp only [QK.supp, QK.op, MemEC.QOp.supp, Finset.mem_singleton] at hx
  subst hx
  simp

/-- The environment operator of a Kraus operator of the prefix. -/
noncomputable def lpreB (k : (lpre rr).idx) : Matrix (Q → LEb R Eb) (Q → LEb R Eb) ℂ :=
  Matrix.of fun ε ε' => lreg ((lpre rr).op k) (0, ε) (0, ε')

/-- A Kraus operator of the prefix, regrouped, acts on the environment only. -/
theorem lreg_lpre (k : (lpre rr).idx) : lreg ((lpre rr).op k) = 1 ⊗ₖ lpreB rr k :=
  lreg_eq_one_kronecker (isBlockLocal_lpre rr k) fun _ hx => (mem_filter.1 hx).2

/-- **The initial environment of the blocks**: the effect of the prefix on the lanes in `|0⟩`
and the initial environment. -/
noncomputable def lenv : Matrix (Q → LEb R Eb) (Q → LEb R Eb) ℂ :=
  (KFam.mk (lpre rr).idx (lpreB rr)).app (envM lzero rr.env)

/-- **The prefix applied to the input, regrouped**: the input of the circuit, and the initial
environment of the blocks. -/
theorem lreg_lpre_app :
    lreg ((lpre rr).app ((A.lconv col R).circuit.inState ⊗ₖ rr.env)) =
      A.circuit.inState ⊗ₖ lenv rr := by
  rw [lreg_app, lreg_inState_kronecker, lenv, KFam.app, KFam.app, HilbertExRec.kronecker_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  change lreg ((lpre rr).op k) * _ * (lreg ((lpre rr).op k))ᴴ = _
  rw [lreg_lpre rr k, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

/-- The initial environment of the blocks is positive semidefinite. -/
theorem posSemidef_lenv : (lenv rr).PosSemidef :=
  KFam.posSemidef_app _ (((Matrix.posSemidef_vecMulVec_self_star _).kronecker
    rr.env_psd).submatrix _)

/-- The initial environment of the blocks has trace one. -/
theorem trace_lenv : (lenv rr).trace = 1 := by
  have h := congrArg Matrix.trace (lreg_lpre_app rr)
  rw [trace_lreg, KFam.trace_app (isTP_lpre rr), Matrix.trace_kronecker,
    Matrix.trace_kronecker, CMCircuit.inState_trace, CMCircuit.inState_trace, rr.env_trace,
    one_mul, one_mul] at h
  exact h.symm

omit [Fintype Eb] [DecidableEq Eb] in
/-- The locations of the block of a location outside `lbad` are outside the fault path. -/
theorem lEq_notMem_of_notMem_lbad {j : Fin (n + 2)} (hj : j ∉ A.lbad col R F')
    (t : Fin (A.lblockI col R j.succ).length) : A.lEq col R ⟨j.succ, t⟩ ∉ F' := fun h =>
  hj (mem_filter.2 ⟨mem_univ _, _, h, A.lpar_lEq_succ col R j t⟩)

/-- **The ideal walk, regrouped**: a Kraus operator of the block of an ideal `CNOT` from `a` to
`b` is the `CNOT` on the data qubits times an operator on the environment. -/
theorem exists_lreg_eq_cxQ {j : Fin (n + 2)} (hj : j ∉ A.lbad col R F') {a b : Q}
    (hab : A.kind j = .cx a b) (g : A.circuit.O j → Matrix (Q → F2) (Q → F2) ℂ)
    (p : (lfirst rr j g).idx × (lrest rr j).idx) :
    ∃ B, ((lmap (lrest rr j)).comp (lmap (lfirst rr j g))).op p = cxQ a b ⊗ₖ B := by
  set path := walkPath R (decide (col b < col a)) (walkDist col a b + 1) b with hpath
  have hL : A.lblockI col R j.succ = path.tail.map QK.prep ++ walkU ((a, none) : LQ Q R) path
      (b, none) := by
    change lblock col R (A.kind j) = _
    rw [hab]
    exact walkKs_eq_append col R a b
  have hpos : 0 < (A.lblockI col R j.succ).length := length_lblock_pos col R (A.kind j)
  have hfix := (A.fixed_lEq col R (A.lt0 col R j) (Or.inl ⟨a, b, hab⟩)).1
  have hl : lfix rr (A.lEq col R ⟨j.succ, A.lt0 col R j⟩) ::
      ((List.finRange (A.lblockI col R j.succ).length).tail.map fun t =>
        lfix rr (A.lEq col R ⟨j.succ, t⟩)) =
      (List.finRange (A.lblockI col R j.succ).length).map fun t =>
        lfix rr (A.lEq col R ⟨j.succ, t⟩) := by
    conv_rhs => rw [finRange_eq_cons_tail hpos, List.map_cons]
    rfl
  have hw := walk_ops (a := a) (b := b) hL ?_ ?_ ?_
    (fun t => lfix rr (A.lEq col R ⟨j.succ, t⟩)) ?_ ?_ hl (p.1, p.2)
  · obtain ⟨B, hB⟩ := hw
    refine ⟨B, ?_⟩
    rw [← hB]
    change lreg ((lrest rr j).op p.2) * lreg (rr.op _ _ p.1) = lreg ((lrest rr j).op p.2 *
      rr.op _ _ p.1)
    rw [map_mul, hfix]
  · intro c hc
    simp only [hpath, walkPath, List.tail_cons, List.map_map, List.mem_map] at hc
    obtain ⟨i, -, rfl⟩ := hc
    exact ⟨_, by simp, rfl⟩
  · intro c hc
    simp only [walkU, List.mem_append, List.mem_flatMap, List.mem_reverse, swapKs,
      List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with ((⟨e, -, h | h | h⟩ | h) | ⟨e, -, h | h | h⟩) <;> exact ⟨_, _, h⟩
  · refine listComp_walkU _ _ (b, none) _ (nodup_walkPath _ _ _) fun h => ?_
    exact A.valid j a b hab (fst_of_mem_walkPath h)
  · intro t y hy k
    have h := rr.loc_local (A.lEq col R ⟨j.succ, t⟩) 0 k
    rw [QSpec.blk, A.lconv_kind col R, hy] at h
    exact h
  · intro t x y hy k
    obtain ⟨B, hB, -⟩ := rr.ideal _ (lEq_notMem_of_notMem_lbad hj t) 0
    have hk : (A.lconv col R).kind (A.lEq col R ⟨j.succ, t⟩) = .cx x y := by
      rw [A.lconv_kind col R]
      exact hy
    exact ⟨B k, (hB k).trans (congrArg (· ⊗ₖ B k) (QK.gate_eq_cxQ hk 0 _))⟩

/-- **The block of a location outside `lbad`, regrouped, is an ideal location** of the
instrument it serves. -/
theorem idealCM_lblock {j : Fin (n + 2)} (hj : j ∉ A.lbad col R F') (m : Q → F2) :
    IdealCM (A.circuit.gateK j m)
      ((lmap (lrest rr j)).comp (lmap (lfirst rr j (A.circuit.gate j m)))) fun p =>
        A.lcvt col R j (A.lt0 col R j) (rr.outc _ ((A.lconv col R).circuit.gate _
          (A.lmOf R j (A.circuit.gate j m))) p.1) := by
  by_cases hc : ∃ x y, A.kind j = .cx x y
  · obtain ⟨a, b, hab⟩ := hc
    exact idealCM_of_cx hab (A.valid j a b hab) m (KFam.IsTP.comp
      (isTP_lmap (isTP_lrest rr j)) (isTP_lmap (isTP_lfirst rr j _)))
      (exists_lreg_eq_cxQ rr hj hab _) _
  · have hrest : (lmap (lrest rr j)).IsEnvTP := by
      refine isEnvTP_lmap (KFam.isEnvTP_ofList fun F hF => ?_)
      obtain ⟨t, ht, -⟩ := List.mem_map.1 hF
      exact absurd (A.exists_cx_of_pos col R (pos_of_mem_tail_finRange ht)) hc
    have hk := A.lconv_kind_of_not_cx col R hc (A.lt0 col R j)
    have hι : Function.Injective fun q => ((q, none) : LQ Q R) :=
      fun _ _ h => congrArg Prod.fst h
    have h1 : IdealCM (A.circuit.gateK j m) (lmap (lfirst rr j (A.circuit.gate j m))) fun k =>
        A.lcvt col R j (A.lt0 col R j) (rr.outc _ ((A.lconv col R).circuit.gate _
          (A.lmOf R j (A.circuit.gate j m))) k) := by
      refine idealCM_lmap (G := A.circuit.gateK j m) (G' := (A.lconv col R).circuit.gateK
        (A.lEq col R ⟨j.succ, A.lt0 col R j⟩) (A.lmOf R j (A.circuit.gate j m)))
        (A.lcvt col R j (A.lt0 col R j)) (fromO hk) (fun o a => ?_)
        (fun o => ?_) (rr.ideal _ (lEq_notMem_of_notMem_lbad hj _) _)
      · rw [A.lcvt_of_not_cx col R hc _ o]
        exact toO_eq_iff hk o a
      · rw [A.lcvt_of_not_cx col R hc _ o]
        change ((A.lconv col R).kind _).op.gate _ o = _
        rw [toO_gate hι hk _ o]
        exact congrArg (fun g : A.circuit.O j → Matrix (Q → F2) (Q → F2) ℂ =>
          liftI (fun q => ((q, none) : LQ Q R)) (g (toO hk o))) (A.gate_lmOf R j m)
    exact IdealCM.isEnvTP_comp h1 hrest

/-- **The block of `j`, regrouped, acts on the qubits of `j` and their environments.** -/
theorem isBlockLocal_lblock (j : Fin (n + 2))
    (g : A.circuit.O j → Matrix (Q → F2) (Q → F2) ℂ)
    (p : (lfirst rr j g).idx × (lrest rr j).idx) :
    IsBlockLocal (((lmap (lrest rr j)).comp (lmap (lfirst rr j g))).op p) (A.blk j) := by
  refine IsBlockLocal.mul (isBlockLocal_lreg (S := univ.filter fun x : LQ Q R => x.1 ∈ A.blk j)
    (KFam.isBlockLocal_ofList (fun F hF k => ?_) p.2) fun x hx => (mem_filter.1 hx).2)
    (isBlockLocal_lreg (rr.loc_local _ _ p.1) fun x hx =>
      A.fst_mem_blk_of_lpar col R (A.lpar_lEq_succ col R j _) hx)
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 hF
  exact (rr.loc_local _ 0 k).mono fun x hx =>
    mem_filter.2 ⟨mem_univ _, A.fst_mem_blk_of_lpar col R (A.lpar_lEq_succ col R j t) hx⟩

/-- **The realization of the original circuit from a realization of the circuit on two lines**:
the location `j` is its block, regrouped by data qubit; the environment of a data qubit is its
lanes and the environments of its qubits, initially the effect of the prefix. -/
noncomputable def lReal : A.circuit.ViewLocalRealization A.blk (LEb R Eb) (A.lbad col R F') where
  env := lenv rr
  env_psd := posSemidef_lenv rr
  env_trace := trace_lenv rr
  I j := rr.I (A.lEq col R ⟨j.succ, A.lt0 col R j⟩) × (lrest rr j).idx
  instFintypeI _ := inferInstance
  instDecEqI _ := Classical.decEq _
  op j g := ((lmap (lrest rr j)).comp (lmap (lfirst rr j g))).op
  outc j g p := A.lcvt col R j (A.lt0 col R j)
    (rr.outc _ ((A.lconv col R).circuit.gate _ (A.lmOf R j g)) p.1)
  tp j _ := KFam.IsTP.comp (isTP_lmap (isTP_lrest rr j)) (isTP_lmap (isTP_lfirst rr j _))
  ideal _ hj m := idealCM_lblock rr hj m
  loc_local j _ p := isBlockLocal_lblock rr j _ p

/-- **The prefix** acts on the initial branch of the memory by the composition of its
families. -/
theorem listComp_prefix (X : Matrix ((LQ Q R → F2) × (LQ Q R → Eb))
    ((LQ Q R → F2) × (LQ Q R → Eb)) ℂ) :
    listComp (fun y => (rr.toViewRealization.loc y).step)
      ((List.finRange (A.lblockI col R 0).length).map fun t => A.lEq col R ⟨0, t⟩)
        (Pi.single 0 X) = Pi.single 0 ((lpre rr).app X) := by
  rw [listComp_map]
  refine (listComp_step_of_fixed rr.toViewRealization (fun t => A.lEq col R ⟨0, t⟩)
    (fun t => (A.lconv col R).circuit.gate (A.lEq col R ⟨0, t⟩) 0) _ (fun t _ => ?_) _).trans ?_
  · obtain ⟨q, l, hz⟩ := A.lconv_kind_zero col R t
    exact QK.fixed_of_prep_or_cx (Or.inl ⟨_, hz⟩)
  · funext m
    by_cases hm : m = 0
    · subst hm
      rw [Pi.single_eq_same, Pi.single_eq_same]
      rfl
    · rw [Pi.single_eq_of_ne hm, Pi.single_eq_of_ne hm]
      simp [KFam.app]

/-- **The block of `j`, pushed to the original circuit**, is the location `j` of `lReal`. -/
theorem fibreSum_listComp_block (j : Fin (n + 2))
    (ρ : (LQ Q R → F2) → Matrix ((LQ Q R → F2) × (LQ Q R → Eb))
      ((LQ Q R → F2) × (LQ Q R → Eb)) ℂ) :
    fibreSum lres (fun m' => lreg (listComp (fun y => (rr.toViewRealization.loc y).step)
      ((List.finRange (A.lblockI col R j.succ).length).map fun t => A.lEq col R ⟨j.succ, t⟩)
        ρ m')) =
      ((lReal rr).toViewRealization.loc j).step (fibreSum lres fun m' => lreg (ρ m')) := by
  have hpos : 0 < (A.lblockI col R j.succ).length := length_lblock_pos col R (A.kind j)
  set y0 := A.lEq col R ⟨j.succ, A.lt0 col R j⟩ with hy0
  have hblock : listComp (fun y => (rr.toViewRealization.loc y).step)
      ((List.finRange (A.lblockI col R j.succ).length).map fun t => A.lEq col R ⟨j.succ, t⟩) ρ =
      fun m' => (lrest rr j).app ((rr.toViewRealization.loc y0).step ρ m') := by
    rw [listComp_map, finRange_eq_cons_tail hpos, listComp_cons, Function.comp_apply]
    exact listComp_step_of_fixed rr.toViewRealization _ _ _
      (fun t ht => A.fixed_lEq col R t (Or.inr (pos_of_mem_tail_finRange ht))) _
  have hg : ∀ m', (A.lconv col R).circuit.gate y0 m' = (A.lconv col R).circuit.gate y0
      (A.lmOf R j (A.circuit.gate j (lres m'))) := fun m' =>
    A.gate_lEq_congr col R _ (A.gate_lmOf R j (lres m')).symm
  have h0 : (fun m' => lreg ((rr.toViewRealization.loc y0).step ρ m')) =
      (CKFam.uni (rr.I y0) (fun m' p => lreg (rr.op y0 ((A.lconv col R).circuit.gate y0 m') p))
        fun m' p => (A.lconv col R).circuit.upd y0 m'
          (rr.outc y0 ((A.lconv col R).circuit.gate y0 m') p)).step fun m' => lreg (ρ m') :=
    (step_uni_lreg _ _ ρ).symm
  rw [hblock]
  simp only [lreg_app]
  rw [fibreSum_app, h0, fibreSum_step_uni lres
    (opD := fun m p => lreg (rr.op y0 ((A.lconv col R).circuit.gate y0
      (A.lmOf R j (A.circuit.gate j m))) p))
    (nxtD := fun m p => A.circuit.upd j m (A.lcvt col R j (A.lt0 col R j)
      (rr.outc y0 ((A.lconv col R).circuit.gate y0 (A.lmOf R j (A.circuit.gate j m))) p)))
    (fun m' => funext fun p => by rw [hg m']) fun m' p => by rw [A.lres_upd col R, hg m']]
  exact (step_uni_comp (lmap (lrest rr j)) _ _ _).symm

/-- **The final state of `lReal`** is that of the converted circuit, regrouped and summed over
the memories with the same data slots. -/
theorem fibreSum_state :
    fibreSum lres (fun m' => lreg (rr.toViewRealization.toRealization.state (A.ln col R + 2) m')) =
      (lReal rr).toViewRealization.toRealization.state (n + 2) := by
  have h1 : rr.toViewRealization.toRealization.state (A.ln col R + 2) =
      listComp (fun j : Fin (n + 2) => listComp (fun y => (rr.toViewRealization.loc y).step)
        ((List.finRange (A.lblockI col R j.succ).length).map fun t => A.lEq col R ⟨j.succ, t⟩))
          (List.finRange (n + 2)) (Pi.single 0 ((lpre rr).app
            ((A.lconv col R).circuit.inState ⊗ₖ rr.env))) := by
    unfold CMCircuit.Realization.state
    rw [CMCircuit.Realization.step_chain_eq, listComp_lconv, Function.comp_apply]
    exact congrArg _ (listComp_prefix rr _)
  have h2 : (lReal rr).toViewRealization.toRealization.state (n + 2) =
      listComp (fun j => ((lReal rr).toViewRealization.loc j).step) (List.finRange (n + 2))
        (Pi.single 0 (A.circuit.inState ⊗ₖ lenv rr)) := by
    unfold CMCircuit.Realization.state
    rw [CMCircuit.Realization.step_chain_eq]
    rfl
  rw [h1, h2, ← lreg_lpre_app rr]
  refine (QSpec.listComp_intertwine (fun ρ => fibreSum lres fun m' => lreg (ρ m')) _ _ _
    (fun j _ ρ => fibreSum_listComp_block rr j ρ) _).trans ?_
  congr 1
  funext m
  simp only [fibreSum]
  by_cases hm : (0 : Q → F2) = m
  · subst hm
    rw [Finset.sum_eq_single_of_mem (s := univ.filter fun x : LQ Q R → F2 => lres x = 0) 0
      (mem_filter.2 ⟨mem_univ _, rfl⟩) fun b _ hb => by rw [Pi.single_eq_of_ne hb, map_zero],
      Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne (Ne.symm hm)]
    refine Finset.sum_eq_zero fun m' hm' => ?_
    have h : m' ≠ 0 := fun h => hm (by rw [← (mem_filter.1 hm').2, h]; rfl)
    rw [Pi.single_eq_of_ne h, map_zero]

/-- **`lReal` has the outcome distribution of the realization of the converted circuit.** -/
theorem out_lReal [DecidableEq Out] :
    (lReal rr).toViewRealization.out = rr.toViewRealization.out := by
  funext o
  change (lReal rr).toViewRealization.toRealization.out o =
    rr.toViewRealization.toRealization.out o
  unfold CMCircuit.Realization.out
  rw [← fibreSum_state rr]
  set S := rr.toViewRealization.toRealization.state (A.ln col R + 2)
  have key : ∀ m : Q → F2, ∑ x with A.read m x = o, ∑ ε,
      (fibreSum lres (fun m' => lreg (S m')) m (x, ε) (x, ε)).re =
      ∑ m' with lres m' = m, ∑ x with A.read (lres m') x = o, ∑ ε,
        (S m' ((lregEquiv Q R Eb).symm (x, ε)) ((lregEquiv Q R Eb).symm (x, ε))).re := by
    intro m
    simp only [fibreSum_apply_re, lreg_apply]
    rw [(Finset.sum_congr rfl fun x _ => Finset.sum_comm).trans Finset.sum_comm]
    refine Finset.sum_congr rfl fun m' hm' => ?_
    rw [(mem_filter.1 hm').2]
  calc _ = ∑ m : Q → F2, ∑ m' with lres m' = m, ∑ x with A.read (lres m') x = o, ∑ ε,
        (S m' ((lregEquiv Q R Eb).symm (x, ε)) ((lregEquiv Q R Eb).symm (x, ε))).re :=
        Finset.sum_congr rfl fun m _ => key m
    _ = ∑ m', ∑ x with A.read (lres m') x = o, ∑ ε,
        (S m' ((lregEquiv Q R Eb).symm (x, ε)) ((lregEquiv Q R Eb).symm (x, ε))).re :=
        Finset.sum_fiberwise univ lres _
    _ = _ := Finset.sum_congr rfl fun m' _ =>
        sum_filter_lregEquiv (fun x => A.read (lres m') x = o) fun w => (S m' w w).re

end Real

variable [Fintype Out] [DecidableEq Out]

omit [Fintype Out] in
/-- **A realization of the circuit on two lines is a realization of the original circuit**
(Section 15.2.2 as a refinement of block-local noise): the location `j` is the composite of its
block, regrouped by `lregEquiv`; the environment of a block is `LEb R Eb`; its initial state is
the effect of the prefix on the lanes in `|0⟩` and the initial environment. A location of the
original circuit is faulty only if a location of its block is (`lbad`); the faults of the prefix
are absorbed into the initial state.

**Scope restriction (class of noise):** as the module docstring. -/
theorem exists_real_lconv (A : QSpec Q n Out) (col : Q → ℕ) (R : ℕ)
    {F' : Finset (Fin (A.ln col R + 2))}
    (r : (A.lconv col R).circuit.AnyViewRealization (A.lconv col R).blk F') :
    ∃ r0 : A.circuit.AnyViewRealization A.blk (A.lbad col R F'),
      r0.real.toViewRealization.out = r.real.toViewRealization.out :=
  ⟨⟨LEb R r.Eb, lReal r.real⟩, out_lReal r.real⟩

/-- **Adversarial noise on the circuit on two lines is adversarial noise on the original
circuit**: same outcome distribution, the rate of a location at most the sum of the rates of its
block. The preparations of the prefix cost nothing. -/
theorem exists_advNoise_lconv (A : QSpec Q n Out) (col : Q → ℕ) (R : ℕ) {I : Type}
    [Fintype I]
    (ν : AdvNoise ((A.lconv col R).circuit.noisyViewAny (A.lconv col R).layout.blk) I) :
    ∃ ν₀ : AdvNoise (A.circuit.noisyViewAny A.layout.blk) I, ν₀.out = ν.out ∧
      ∀ L, ν₀.rate L ≤ ∑ y with A.lpar col R y = some L, ν.rate y := by
  let Rd : LevelReduction ((A.lconv col R).circuit.noisyViewAny (A.lconv col R).layout.blk)
      (A.circuit.noisyViewAny A.layout.blk) :=
    { bad := fun Φ => A.lbad col R Φ
      malignant := fun L => (univ.filter fun y => A.lpar col R y = some L).map
        ⟨fun y => {y}, singleton_injective⟩
      sim := fun r => A.exists_real_lconv col R r
      exists_disjoint_witness := fun Φ => by
        refine ⟨fun L => if h : ∃ y ∈ Φ, A.lpar col R y = some L then {h.choose} else ∅,
          fun L hL => ?_, fun L hL L' hL' hne => ?_⟩
        · have h : ∃ y ∈ Φ, A.lpar col R y = some L := (mem_filter.1 hL).2
          simp only [h, ↓reduceDIte]
          exact ⟨mem_map.2 ⟨h.choose, mem_filter.2 ⟨mem_univ _, h.choose_spec.2⟩, rfl⟩,
            singleton_subset_iff.2 h.choose_spec.1⟩
        · have h : ∃ y ∈ Φ, A.lpar col R y = some L := (mem_filter.1 hL).2
          have h' : ∃ y ∈ Φ, A.lpar col R y = some L' := (mem_filter.1 hL').2
          simp only [h, h', ↓reduceDIte, disjoint_singleton]
          intro he
          exact hne (Option.some_injective _
            (h.choose_spec.2.symm.trans ((congrArg _ he).trans h'.choose_spec.2))) }
  refine ⟨Rd.reduce ν, Rd.reduce_out ν, fun L => le_of_eq ?_⟩
  rw [LevelReduction.reduce_rate]
  change ∑ S ∈ (univ.filter fun y => A.lpar col R y = some L).map _, ∏ l ∈ S, ν.rate l = _
  rw [sum_map]
  simp

/-- **The two rates after the conversion to two lines**: noise with the rates `r` on the
converted circuit is noise on the original circuit with the rate `r true` at the injections and
`(7 R + 1) r false` at the other locations. -/
theorem profileReduces_lconv (A : QSpec Q n Out) (col : Q → ℕ) (R : ℕ) (I : Type) [Fintype I]
    {r : Bool → ℝ} (hr : 0 ≤ r) :
    ProfileReduces I ((A.lconv col R).circuit.noisyViewAny (A.lconv col R).layout.blk)
      (A.circuit.noisyViewAny A.layout.blk) (A.lconv col R).injKind A.injKind r
      (fun b => if b then r true else (7 * R + 1 : ℕ) * r false) := by
  intro ν hν
  obtain ⟨ν₀, ho, hr0⟩ := A.exists_advNoise_lconv col R ν
  refine ⟨ν₀, ho, fun L => (hr0 L).trans ?_⟩
  have hk : ∀ y ∈ univ.filter fun y => A.lpar col R y = some L,
      (A.lconv col R).injKind y = A.injKind L := by
    intro y hy
    have hy' := (mem_filter.1 hy).2
    simp only [injKind, decide_eq_decide]
    refine ⟨fun h => ?_, A.isInj_of_lpar col R y hy'⟩
    obtain ⟨j, hj, hji, -⟩ := A.lpar_of_isInj col R y h
    rwa [Option.some_injective _ (hy'.symm.trans hj)]
  have h1 : ∑ y with A.lpar col R y = some L, ν.rate y ≤
      #(univ.filter fun y => A.lpar col R y = some L) * r (A.injKind L) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun y hy => (hν y).trans_eq (by rw [hk y hy])
  refine h1.trans ?_
  cases hL : A.injKind L
  · simpa using mul_le_mul_of_nonneg_right (Nat.cast_le.2 (A.card_lpar_le col R L))
      (hr false)
  · have hc : #(univ.filter fun y => A.lpar col R y = some L) ≤ 1 := by
      refine Finset.card_le_one.2 fun y hy y' hy' => ?_
      have hy1 := (mem_filter.1 hy).2
      have hL' : (A.kind L).IsInj := by simpa [injKind] using hL
      obtain ⟨j, hj, -, huniq⟩ := A.lpar_of_isInj col R y (A.isInj_of_lpar col R y hy1 hL')
      obtain rfl := Option.some_injective _ (hy1.symm.trans hj)
      exact (huniq y' (mem_filter.1 hy').2).symm
    simpa using mul_le_mul_of_nonneg_right (Nat.cast_le.2 hc) (hr true)

end QSpec

end MemTower

end HilbertMB
