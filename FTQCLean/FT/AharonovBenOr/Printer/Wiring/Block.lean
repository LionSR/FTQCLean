/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Row
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Agreement

/-!
# Physical panels with arbitrary placement of the individual rows
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

variable {u : Net G I A B} {v : Net G J C D} {s : Finset X}
    {i : C → X × A} {o : D → X × B} {p : Wiring G} {x : A → ℕ} {y : B → ℕ}

theorem Tiling.dimensions (h : Tiling u X s v i o) :
    Fintype.card C = s.card * Fintype.card A ∧ Fintype.card D = s.card * Fintype.card B ∧
      v.ticks = u.ticks := by
  have hw (A B : Ports) : Fintype.card (LevelReduction.side A B) =
      Fintype.card A + Fintype.card B := Fintype.card_sum
  induction h with
  | leaf =>
    simp only [card_singleton, one_mul, Net.ticks_index, and_self]
  | side _ _ hd l r =>
    simp only [hw, l.1, l.2.1, l.2.2, r.1, r.2.1, r.2.2, Finset.card_union_of_disjoint hd,
      Nat.add_mul, Net.ticks, max_self, and_self]
  | wires _ a b h =>
    exact ⟨(Fintype.card_congr a).trans h.1, (Fintype.card_congr b).trans h.2.1, h.2.2⟩

def Panels (v : Net G J C D) (x : A → ℕ) (y : B → ℕ) (p : Wiring G) (s : Finset X)
    (z : X → ℕ) (i : C → X × A) (o : D → X × B) (b : ℕ) :=
  ∃ e : Names J, e.map Prod.fst = ↑v.events ∧
    e.map Prod.snd = ∑ j ∈ s, interval (b + z j * p.size) p.size ∧
    ∀ (f : J → ℕ), Assigns e f → ∀ t (a : Leads G),
      diagram (v.index f) t (fun k => a (z (i k).1 * p.inputs + x (i k).2)) =
        (fun k => (p.row b t a (z (o k).1)).1 (y (o k).2),
          ∑ j ∈ s, (p.row b t a (z j)).2)

theorem Describes.panel (h : Describes u x y p) (z : X → ℕ)
    (j : X) (tag : I → J) (b : ℕ) :
    Panels (u.index tag) x y p {j} z (Prod.mk j) (Prod.mk j) b := by
  obtain ⟨e, he, hi, hu⟩ := h.names (b + z j * p.size)
  refine ⟨e.map (Prod.map tag id), ?_, ?_, ?_⟩
  · rw [Multiset.map_map, Net.events_index, ← Multiset.map_coe, ← he, Multiset.map_map]
    rfl
  · rw [Multiset.map_map, sum_singleton]
    exact hi
  intro f hf t a
  rw [indexed, sum_singleton]
  exact hu (f ∘ tag) (hf.rename _ _) t (Wiring.shift (z j * p.inputs) a)

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
