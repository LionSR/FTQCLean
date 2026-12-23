/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Agreement

/-!
# The two sides of an adjacent instruction occupy consecutive addresses
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

variable {u : Net G J A B} {x : A → ℕ} {y : B → ℕ} {p : Wiring G}

theorem Describes.par {v : Net G J C D} {z : C → ℕ} {w : D → ℕ} {q : Wiring G}
    (h : Describes u x y p) (g : Describes v z w q) (hy : Numbering (A := B) y) :
    Describes (u.both v) (concatenate x z) (concatenate y w) (p.par q) := by
  have hw (A B : Ports) : Fintype.card (side A B) = Fintype.card A + Fintype.card B :=
    Fintype.card_sum
  refine ⟨(congrArg₂ Nat.add h.inputs g.inputs).trans (hw _ _).symm,
    (congrArg₂ Nat.add h.outputs g.outputs).trans (hw _ _).symm,
    congrArg₂ max h.ticks g.ticks, fun b => ?_⟩
  obtain ⟨e, he, hi, hu⟩ := h.names b
  obtain ⟨d, hd, hj, hv⟩ := g.names (b + p.size)
  refine ⟨e + d, ?_, ?_, ?_⟩
  · rw [Multiset.map_add, he, hd, Multiset.coe_add]
    rfl
  · rw [Multiset.map_add, hi, hj, interval_join]
    rfl
  intro f hf t a
  have hl : (fun i : A => (a ∘ concatenate x z) (.inl i)) = a ∘ x := rfl
  have hr : (fun i : C => (a ∘ concatenate x z) (.inr i)) =
      Wiring.shift p.inputs a ∘ z := by rw [h.inputs]; rfl
  rw [Net.index, diagram, hl, hr, hu f hf.left, hv f hf.right]
  refine Prod.ext ?_ rfl
  funext k
  change Sum.elim ((p.run b t a).1 ∘ y)
    ((q.run (b + p.size) t (Wiring.shift p.inputs a)).1 ∘ w) k =
    ((p.par q).run b t a).1 (concatenate y w k)
  rcases k with i | i
  · simp only [Wiring.par, Function.comp_apply, concatenate, Sum.elim_inl, h.outputs,
      ite_eq_left (hy.lt i)]
  simp only [Wiring.par, Function.comp_apply, concatenate, Sum.elim_inr, h.outputs,
    ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _)), Nat.add_sub_cancel_left]

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
