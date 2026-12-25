/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Noiseless.LocOp

/-!
# The record law of a block on fresh qubits

A *block* of a fragment `P` on the qubits `Q` is a fragment `B` on qubits `Q_B` together with
injections of its locations into those of `P` and of its qubits into `Q` such that

* every location of `B` performs in `P` the operation of `B` on the image qubits;
* the locations of `B` occur in `P` in the time order of `B`;
* every location of `P` outside the block that comes before a location of the block acts on
  qubits outside the image of `Q_B`.

The last condition says that the qubits of the block are untouched before it and that the block
is a prefix of the operations on them; later locations may act on them. All qubits start in
`|0⟩`.

Under these conditions the branch operator of `P` factors as the branch operators of the other
locations after the branch operator of `B` placed on its qubits (`Frag.Block.locOp_eq`), since an
operation commutes with every operation on disjoint qubits (Gottesman, Definition 10.1). The
branch of the block on fresh qubits is `ψ ⊗ |0…0⟩` with `ψ` the branch of the standalone block, so
a record of `P` of nonzero probability restricts to a record of `B` of nonzero probability
(`Frag.Block.recLaw_ne_zero`): every property of all fault-free records of the standalone block
holds for the restrictions of all fault-free records of `P`.

Source: Aliferis–Gottesman–Preskill, quant-ph/0504218, §3 (ancillas prepared in fresh qubits
inside a gadget); Gottesman, *Surviving as a Quantum Computer in a Classical World*,
Definition 10.1 and Section 14.3.

## Main definitions

* `FTQCLean.Tower.Frag.Block`: a block of a fragment on fresh qubits.

## Main statements

* `List.prod_reverse_map_eq_filter`: reordering a product whose factors commute when a factor
  outside the selection comes before one inside it.
* `FTQCLean.Tower.Op.commute_locMat_placeAlong`: operations commute with operators placed on
  disjoint qubits.
* `FTQCLean.Tower.Frag.Block.locOp_eq`: the branch operator factors through the block.
* `FTQCLean.Tower.Frag.Block.recLaw_ne_zero`: fault-free records restrict to fault-free records.
-/

open Finset Matrix

/-- **Reordering a product.** If every factor `f a` with `p a = false` commutes with every later
factor `f b` with `p b = true`, then the product in reverse order (the first factor rightmost) is
the product of the factors with `p = false` after the product of those with `p = true`. -/
theorem List.prod_reverse_map_eq_filter {α M : Type*} [Monoid M] (p : α → Bool) (f : α → M)
    (L : List α)
    (h : L.Pairwise fun a b => p a = false → p b = true → Commute (f a) (f b)) :
    (L.map f).reverse.prod =
      ((L.filter fun a => !p a).map f).reverse.prod * ((L.filter p).map f).reverse.prod := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.pairwise_cons] at h
    have ih := ih h.2
    by_cases ha : p a = true
    · simp only [List.map_cons, List.reverse_cons, List.prod_append, List.prod_cons,
        List.prod_nil, mul_one, List.filter_cons, ha, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, ih, mul_assoc]
    · have ha' : p a = false := by simpa using ha
      have hc : Commute (f a) ((L.filter p).map f).reverse.prod := by
        refine Commute.list_prod_right _ _ fun x hx => ?_
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hx)
        exact h.1 b (List.mem_of_mem_filter hb) ha' (List.mem_filter.1 hb).2
      simp only [List.map_cons, List.reverse_cons, List.prod_append, List.prod_cons,
        List.prod_nil, mul_one, List.filter_cons, ha', Bool.not_false, ↓reduceIte, ih,
        Bool.false_eq_true, mul_assoc, hc.eq]

namespace FTQCLean.Tower

open Noiseless

namespace Op

variable {Q : Type} [Fintype Q] [DecidableEq Q]

omit [Fintype Q] [DecidableEq Q] in
/-- An operation is its kind on its own qubits, placed along its qubits. -/
theorem eq_map_refl (o : Op Q) : o = (⟨o.kind, Function.Embedding.refl _⟩ : Op _).map o.qubit :=
  rfl

/-- **Operations on disjoint qubits commute**: the branch operator of an operation commutes with
every operator placed on qubits disjoint from those of the operation. -/
theorem commute_locMat_placeAlong {S : Type} [Fintype S] (o : Op Q) (b : F2)
    (e : S ↪ Q) (h : Disjoint o.support (univ.map e)) (K : Matrix (S → F2) (S → F2) ℂ) :
    Commute (o.locMat b) (ManyBody.placeAlong (X := fun _ : Q => F2) e K) := by
  rw [o.eq_map_refl, locMat_map]
  exact ManyBody.commute_placeAlong_of_disjoint _ h _ _

end Op

namespace Noiseless

variable {S T : Type} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]

/-- **An operator placed on fresh qubits.** Applied to `|0…0⟩`, an operator placed along `e`
gives the vector `K |0…0⟩` on the image of `e` tensored with `|0…0⟩` outside it. -/
theorem placeAlong_mulVec_single (e : S ↪ T) (K : Matrix (S → F2) (S → F2) ℂ) (σ : T → F2) :
    (ManyBody.placeAlong (X := fun _ : T => F2) e K *ᵥ Pi.single 0 1) σ =
      if ∀ v, (∀ u, e u ≠ v) → σ v = 0 then (K *ᵥ Pi.single 0 1) (σ ∘ e) else 0 := by
  rw [ManyBody.placeAlong_mulVec_apply]
  have hext : ∀ a : S → F2, Function.extend e a σ = 0 ↔
      a = 0 ∧ ∀ v, (∀ u, e u ≠ v) → σ v = 0 := by
    intro a
    constructor
    · intro h0
      refine ⟨funext fun u => ?_, fun v hv => ?_⟩
      · have := congrFun h0 (e u)
        rwa [e.injective.extend_apply] at this
      · have := congrFun h0 v
        rwa [Function.extend_apply' _ _ _ fun ⟨u, hu⟩ => hv u hu] at this
    · rintro ⟨rfl, h⟩
      funext v
      by_cases hv : ∃ u, e u = v
      · obtain ⟨u, rfl⟩ := hv
        rw [e.injective.extend_apply]
        rfl
      · push Not at hv
        rw [Function.extend_apply' _ _ _ fun ⟨u, hu⟩ => hv u hu]
        exact h v hv
  split_ifs with hσ
  · rw [Finset.sum_eq_single (0 : S → F2)]
    · rw [mulVec, dotProduct, Finset.sum_eq_single (0 : S → F2)]
      · simp [(hext 0).2 ⟨rfl, hσ⟩]
      · intro a _ ha
        simp [ha]
      · simp
    · intro a _ ha
      have : Function.extend e a σ ≠ 0 := fun h0 => ha ((hext a).1 h0).1
      simp [this]
    · simp
  · refine Finset.sum_eq_zero fun a _ => ?_
    have : Function.extend e a σ ≠ 0 := fun h0 => hσ ((hext a).1 h0).2
    simp [this]

theorem eq_zero_of_nsq_eq_zero {ι : Type*} [Fintype ι] {v : ι → ℂ} (h : nsq v = 0) : v = 0 := by
  funext i
  have := (sum_eq_zero_iff_of_nonneg fun j _ => Complex.normSq_nonneg (v j)).1 h i (mem_univ _)
  exact Complex.normSq_eq_zero.1 this

end Noiseless

namespace Frag

variable {Q QB : Type} [Fintype Q] [DecidableEq Q] [Fintype QB] [DecidableEq QB]

/-- **A block on fresh qubits** of the fragment `P` (Aliferis–Gottesman–Preskill, §3): the
fragment `B` with its locations and qubits embedded in those of `P`, performing the operations of
`B`, in the time order of `B`, such that every other location of `P` before a location of the
block acts away from the qubits of the block. -/
structure Block (P : Frag Q) (B : Frag QB) where
  /-- The locations of the block in `P`. -/
  loc : B.Loc ↪ P.Loc
  /-- The qubits of the block in `P`. -/
  qubit : QB ↪ Q
  op_loc : ∀ b, P.op (loc b) = (B.op b).map qubit
  order_filter : P.order.filter (fun l => decide (∃ b, loc b = l)) = B.order.map loc
  fresh : P.order.Pairwise fun l l' => (∀ b, loc b ≠ l) → (∃ b, loc b = l') →
    Disjoint (P.op l).support (univ.map qubit)

namespace Block

variable {P : Frag Q} {B : Frag QB} (H : P.Block B)

/-- **The branch operator factors through the block**: the branch operator of `P` is the product,
in time order, of the branch operators of the locations outside the block, after the branch
operator of the block placed on its qubits. -/
theorem locOp_eq (s : P.Loc → F2) :
    P.locOp s = ((P.order.filter fun l => !decide (∃ b, H.loc b = l)).map
        fun l => instrMat (P.op l).instr (s l)).reverse.prod *
      ManyBody.placeAlong (X := fun _ : Q => F2) H.qubit (B.locOp (s ∘ H.loc)) := by
  rw [locOp, List.prod_reverse_map_eq_filter (fun l => decide (∃ b, H.loc b = l))]
  · congr 1
    rw [H.order_filter, List.map_map, locOp, ← ManyBody.placeAlongHom_apply,
      ← List.map_reverse, ← List.map_reverse, map_list_prod, List.map_map]
    congr 2
    funext b
    simp only [Function.comp_apply, ManyBody.placeAlongHom_apply]
    exact (H.op_loc b).symm ▸ Op.locMat_map H.qubit (B.op b) (s (H.loc b))
  · refine H.fresh.imp fun {l l'} hll' hl hl' => ?_
    have hl : ∀ b, H.loc b ≠ l := by simpa using hl
    obtain ⟨b, rfl⟩ : ∃ b, H.loc b = l' := by simpa using hl'
    have := Op.commute_locMat_placeAlong (P.op l) (s l) H.qubit (hll' hl ⟨b, rfl⟩)
      (instrMat (B.op b).instr (s (H.loc b)))
    rw [H.op_loc]
    change Commute ((P.op l).locMat (s l)) (((B.op b).map H.qubit).locMat _)
    rw [Op.locMat_map]
    exact this

/-- **Fault-free records restrict to fault-free records**: a record of `P` of nonzero ideal
probability restricts to a record of the block of nonzero ideal probability. -/
theorem recLaw_ne_zero {s : P.Loc → F2} (hs : P.recLaw s ≠ 0) : B.recLaw (s ∘ H.loc) ≠ 0 := by
  intro h0
  rw [B.recLaw_eq_nsq] at h0
  have hv := eq_zero_of_nsq_eq_zero h0
  apply hs
  rw [P.recLaw_eq_nsq, H.locOp_eq, ← Matrix.mulVec_mulVec]
  have : ManyBody.placeAlong (X := fun _ : Q => F2) H.qubit (B.locOp (s ∘ H.loc)) *ᵥ
      Pi.single 0 1 = 0 := by
    funext σ
    rw [placeAlong_mulVec_single, hv]
    simp
  rw [this, Matrix.mulVec_zero]
  simp [nsq]

end Block

end Frag

end FTQCLean.Tower
