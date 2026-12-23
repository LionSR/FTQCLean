/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Agreement

/-!
# Effect of every declared route on the ordered terminals
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

theorem Numbering.cover {x : A → ℕ} (h : Numbering (A := A) x)
    {j : ℕ} (hj : j < Fintype.card A) : ∃ i, x i = j :=
  ⟨h.rank.symm ⟨j, hj⟩, congrArg Fin.val (h.rank.apply_symm_apply ⟨j, hj⟩)⟩

theorem RouteFor.inverse {a x : A → ℕ} {i : List ℕ} (h : RouteFor (A := A) a x i)
    (hx : Numbering (A := A) x) (j : A) : i.idxOf (x j) = a j := by
  have hm : x j ∈ i := List.mem_of_getElem? (h.atPort j)
  have ht := List.idxOf_lt_length_iff.mpr hm
  rw [h.size] at ht
  obtain ⟨k, hk⟩ := h.order.cover ht
  have he := h.atPort k
  rw [hk, List.getElem?_idxOf hm] at he
  exact hk.symm.trans (congrArg a (hx.inj (Option.some.inj he).symm))

variable {u : Net G J A B} {x : A → ℕ} {y : B → ℕ} {p : Wiring G}

theorem Describes.route {c : A → ℕ} {d : B → ℕ} {i o : List ℕ}
    (h : Describes u x y p) (hx : Numbering (A := A) x)
    (hi : RouteFor (A := A) c x i) (ho : RouteFor (A := B) d y o) :
    Describes u c d (p.route i o) := by
  refine ⟨h.inputs, h.outputs, h.ticks, fun b => ?_⟩
  obtain ⟨e, he, hj, hu⟩ := h.names b
  refine ⟨e, he, hj, ?_⟩
  intro f hf t a
  let a' : Leads G := fun j => a (i.idxOf j)
  have ha : a ∘ c = a' ∘ x := by
    funext j
    exact congrArg a (hi.inverse hx j).symm
  rw [ha, hu f hf t a']
  refine Prod.ext ?_ rfl
  funext j
  change (p.run b t a').1 (y j) = (p.run b t a').1 (o[d j]?.getD 0)
  rw [ho.atPort]
  rfl

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
