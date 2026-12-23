/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Names

/-!
# A correspondence between printed gate positions and physical occurrences
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

structure Describes (u : Net G J A B) (x : A → ℕ) (y : B → ℕ) (p : Wiring G) : Prop where
  inputs : p.inputs = Fintype.card A
  outputs : p.outputs = Fintype.card B
  ticks : p.ticks = u.ticks
  names : ∀ b, ∃ e : Names J, e.map Prod.fst = ↑u.events ∧ e.map Prod.snd = interval b p.size ∧
    ∀ (f : J → ℕ), Assigns e f → ∀ t a,
      diagram (u.index f) t (a ∘ x) =
        ((p.run b t a).1 ∘ y, (p.run b t a).2)

theorem gate_description (j : J) (g : G.Symbol) :
    Describes (Net.gate (G := G) j g) (position _) (position _) (Wiring.gate g) := by
  refine ⟨rfl, rfl, rfl, fun b => ⟨{(j, b)}, ?_, ?_, ?_⟩⟩
  · rw [Multiset.map_singleton]
    rfl
  · rw [Multiset.map_singleton]
    rfl
  intro f hf t a
  have hj : f j = b := hf (j, b) (Multiset.mem_singleton_self _)
  simp only [Net.index, diagram, Wiring.gate, hj]
  refine Prod.ext ?_ rfl
  funext i
  dsimp only [Function.comp_apply]
  rw [dite_eq_left ((natural_order (G.output g)).lt i)]
  simp only [position, Fin.eta, Equiv.symm_apply_apply]

variable {u : Net G J A B} {x : A → ℕ} {y : B → ℕ} {p : Wiring G}

theorem Describes.seq {v : Net G J B C} {z : C → ℕ} {q : Wiring G}
    (h : Describes u x y p) (g : Describes v y z q) :
    Describes (u.thenDo v) x z (p.seq q) := by
  refine ⟨h.inputs, g.outputs, congrArg₂ Nat.add h.ticks g.ticks, fun b => ?_⟩
  obtain ⟨e, he, hi, hu⟩ := h.names b
  obtain ⟨d, hd, hj, hv⟩ := g.names (b + p.size)
  refine ⟨e + d, ?_, ?_, ?_⟩
  · rw [Multiset.map_add, he, hd, Multiset.coe_add]
    rfl
  · rw [Multiset.map_add, hi, hj, interval_join]
    rfl
  intro f hf t a
  simp only [Net.index, diagram, Net.ticks_index, hu f hf.left, hv f hf.right, Wiring.seq, h.ticks]

theorem Describes.wires (h : Describes u x y p) (i : C ≃ A) (o : D ≃ B) :
    Describes (u.wires i o) (x ∘ i) (y ∘ o) p := by
  refine ⟨h.inputs.trans (Fintype.card_congr i.symm), h.outputs.trans (Fintype.card_congr o.symm),
    h.ticks, fun b => ?_⟩
  obtain ⟨e, he, hi, hu⟩ := h.names b
  refine ⟨e, he, hi, ?_⟩
  intro f hf t a
  have hx : (fun j => (a ∘ (x ∘ i)) (i.symm j)) = a ∘ x := by
    funext j
    simp only [Function.comp_apply, Equiv.apply_symm_apply]
  rw [Net.index, diagram, hx, hu f hf]
  rfl

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
