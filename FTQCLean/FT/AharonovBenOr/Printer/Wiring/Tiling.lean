/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Block

/-!
# Composition of the disjoint rows, in any order
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

variable {u : Net G I A B} {v : Net G J C D} {s : Finset X}
    {i : C → X × A} {o : D → X × B} {p : Wiring G} {x : A → ℕ} {y : B → ℕ}

variable {z : X → ℕ} {b : ℕ}

theorem Panels.side {w : Net G J U V} {l : U → X × A} {r : V → X × B} {d : Finset X}
    (h : Panels v x y p s z i o b) (g : Panels w x y p d z l r b) (hd : Disjoint s d) :
    Panels (v.both w) x y p (s ∪ d) z (Sum.elim i l) (Sum.elim o r) b := by
  obtain ⟨e, he, hi, hv⟩ := h
  obtain ⟨e', he', hi', hw⟩ := g
  refine ⟨e + e', ?_, ?_, ?_⟩
  · rw [Multiset.map_add, he, he', Multiset.coe_add]
    rfl
  · rw [Multiset.map_add, hi, hi', sum_union hd]
  intro f hf t a
  simp only [Net.index, diagram, Sum.elim_inl, Sum.elim_inr, hv f hf.left, hw f hf.right,
    sum_union hd]
  refine Prod.ext ?_ rfl
  funext j
  cases j <;> rfl

theorem Panels.wires (h : Panels v x y p s z i o b) (l : U ≃ C) (r : V ≃ D) :
    Panels (v.wires l r) x y p s z (i ∘ l) (o ∘ r) b := by
  obtain ⟨e, he, hi, hv⟩ := h
  refine ⟨e, he, hi, ?_⟩
  intro f hf t a
  simp only [Net.index, diagram, Function.comp_apply, Equiv.apply_symm_apply, hv f hf]

theorem Tiling.panels (h : Tiling u X s v i o) (g : Describes u x y p)
    (z : X → ℕ) (b : ℕ) : Panels v x y p s z i o b := by
  induction h with
  | leaf j tag => exact g.panel z j tag b
  | side _ _ hd l r => exact l.side r hd
  | wires _ i o h => exact h.wires i o

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
