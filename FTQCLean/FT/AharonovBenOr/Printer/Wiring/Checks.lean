/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Tableau

/-!
# Input and output port order cannot be erased

Even for a single native gate, relabelling the pins while retaining
its arity, gate name, time and size fails the finite table test.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

theorem single_orders {g : G.Symbol} {j : J} {x : G.input g → ℕ} {y : G.output g → ℕ}
    (h : FitsTable (Wiring.gate (G := G) g).table
      (.last (.gate j g) rfl) x y) :
    x = position (G.input g) ∧ y = position (G.output g) := by
  obtain ⟨f, hn, ho⟩ := h.records
  change ({(0, f j, ⟨g, Sum.inl ∘ x⟩)} : Multiset (Node G ℕ ℕ)) =
    {(0, 0, ⟨g, Sum.inl ∘ position (G.input g)⟩)} at hn
  have he := (Prod.mk.inj (Prod.mk.inj (Multiset.singleton_inj.mp hn)).2).2
  have hi : (Sum.inl ∘ x : G.input g → Tip G ℕ ℕ) =
      Sum.inl ∘ position (G.input g) := by simpa using he
  refine ⟨funext fun i => Sum.inl.inj (congrFun hi i), ?_⟩
  funext i
  have hb := h.last.lt i
  have e := ho i
  simp only [Wiring.table, Wiring.gate, Rows.net, Net.index, diagram] at e
  rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hb), List.getElem_ofFn,
    dite_eq_left hb] at e
  have hp : (Fintype.equivFin (G.output g)).symm ⟨y i, hb⟩ = i := by
    simpa using (Prod.mk.inj (Sum.inr.inj (Option.some.inj e))).2
  have h' := congrArg (Fintype.equivFin (G.output g)) hp
  rw [Equiv.apply_symm_apply] at h'
  exact congrArg Fin.val h'

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
