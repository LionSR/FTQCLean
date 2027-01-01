/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Gadgets.Noiseless.Decode

/-!
# The branch operator of a rectangle from the gadget fragments

The branch operator of the rectangle of a location `L` of kind `k` with record `x` is the branch
operator of the gate fragment of `k`, placed on the blocks of the qubits of `L` and the ancillas
of its gate fragment, followed by the branch operators of the error corrections of the blocks it
leaves, each placed on its block and its ancillas (`Gadgets.rectOp_eq`). So a property of the
fixed fragments `G.gate k` and `G.ec`, stated on their own qubits, transfers to the rectangles of
every circuit.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 10.1.3
(rectangles); Aliferis–Gottesman–Preskill, quant-ph/0504218, §3.

## Main statements

* `FTQCLean.Tower.Gadgets.rectOp_eq`: the branch operator of a rectangle from the branch
  operators of the gate fragment and the error corrections.
-/

open Finset Matrix

namespace FTQCLean.Tower

open Noiseless

namespace Noiseless

variable {S T : Type} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]

/-- Placing an ordered product is the ordered product of the placements. -/
theorem placeAlong_list_prod {α : Type} (e : S ↪ T) (l : List α)
    (h : α → Matrix (S → F2) (S → F2) ℂ) :
    ManyBody.placeAlong (X := fun _ : T => F2) e ((l.map h).reverse.prod) =
      (l.map fun a => ManyBody.placeAlong (X := fun _ : T => F2) e (h a)).reverse.prod := by
  induction l with
  | nil => exact ManyBody.placeAlong_one _
  | cons a l ih =>
    simp only [List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton]
    rw [ManyBody.placeAlong_mul, ih]

end Noiseless

namespace Gadgets

variable (G : Gadgets) {Out : Type} (C : Circ Out)

theorem product_map_reverse_prod {α β M : Type} [Monoid M] (l₁ : List α) (l₂ : List β)
    (g : α × β → M) :
    ((l₁ ×ˢ l₂).map g).reverse.prod =
      (l₁.map fun a => (l₂.map fun b => g (a, b)).reverse.prod).reverse.prod := by
  induction l₁ with
  | nil => rfl
  | cons a l ih => simp [ih, Function.comp_def]

/-- **The branch operator of a rectangle**: the gate fragment of the kind of `L`, placed on the
blocks of the qubits of `L` and its gate ancillas, followed by the error corrections of the blocks
it leaves, each placed on its block and its ancillas. -/
theorem rectOp_eq (L : C.Loc) (x : G.RectLoc (C.frag.op L).kind → F2) :
    G.rectOp C L x =
      listOp (fun j => ManyBody.placeAlong (X := fun _ : G.EncQ C => F2) (G.embEC C L j)
          (G.ec.locOp fun e => x (.inr (j, e)))) (List.finRange (C.frag.op L).kind.outArity) *
        ManyBody.placeAlong (X := fun _ : G.EncQ C => F2) (G.embGate C L)
          ((G.gate (C.frag.op L).kind).locOp fun g => x (.inl g)) := by
  rw [rectOp, rectOrder, List.map_append, List.reverse_append, List.prod_append, List.map_map,
    List.map_map, product_map_reverse_prod, Frag.locOp, placeAlong_list_prod, listOp]
  congr 1
  · congr 2
    refine List.map_congr_left fun j _ => ?_
    rw [Frag.locOp, placeAlong_list_prod]
    congr 2
    exact List.map_congr_left fun e _ => Op.locMat_map _ _ _
  · congr 2
    exact List.map_congr_left fun g _ => Op.locMat_map _ _ _

end Gadgets

end FTQCLean.Tower
