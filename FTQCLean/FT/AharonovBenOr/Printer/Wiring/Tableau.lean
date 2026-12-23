/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Counts
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Transport

/-!
# A finite description of the installed circuit

The table lists the input count, a multiset of timed gates with ordered
sources at each input port, and the ordered readout leads. A realization
need not share the serializer's expression tree or any internal wire types.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

structure PinTable (G : Alphabet Q) where
  inputs : ℕ
  nodes : Multiset (Node G ℕ ℕ)
  pins : List (Tip G ℕ ℕ)

def Wiring.table (p : Wiring G) : PinTable G :=
  let d := p.run 0 0 Sum.inl
  ⟨p.inputs, d.2, List.ofFn (fun j : Fin p.outputs => d.1 j.val)⟩

structure FitsTable (a : PinTable G) (u : Rows G J A B) (x : A → ℕ) (y : B → ℕ) : Prop where
  inputs : a.inputs = Fintype.card A
  outputs : a.pins.length = Fintype.card B
  first : Numbering (A := A) x
  last : Numbering (A := B) y
  records : ∃ f : J → ℕ,
    let d := diagram (u.net.index f) 0 (E := ℕ) (Sum.inl ∘ x)
    d.2 = a.nodes ∧ ∀ j, a.pins[y j]? = some (d.1 j)

variable {u : Rows G J A B} {v : Rows G I C D}
    {x : A → ℕ} {y : B → ℕ} {z : C → ℕ} {w : D → ℕ} {p : Wiring G}

theorem Indexed.pins (h : Indexed u.net x y p)
    (hy : Numbering (A := B) y) (j : B) :
    p.table.pins[y j]? = some ((p.run 0 0 Sum.inl).1 (y j)) := by
  simp only [Wiring.table]
  rw [List.getElem?_eq_getElem (by rw [List.length_ofFn, h.outputs]; exact hy.lt j),
    List.getElem_ofFn]

theorem Indexed.layout (h : Indexed u.net x y p)
    (hx : Numbering (A := A) x) (hy : Numbering (A := B) y) :
    FitsTable p.table u x y := by
  obtain ⟨f, _, he⟩ := h.realize
  refine ⟨h.inputs, List.length_ofFn.trans h.outputs, hx, hy, f, ?_⟩
  dsimp only
  rw [he 0 Sum.inl]
  exact ⟨rfl, h.pins hy⟩

theorem Indexed.exchange [Nonempty Q] (h : Indexed u.net x y p)
    (hx : Numbering (A := A) x) (hy : Numbering (A := B) y) (l : FitsTable p.table v z w) :
    ∃ (i : A ≃ C) (o : B ≃ D) (f : J → ℕ) (g : I → ℕ),
      (∀ j, x j = z (i j)) ∧ (∀ j, y j = w (o j)) ∧ Exchange u v i o f g p.size := by
  have a := h.layout hx hy
  obtain ⟨i, hi⟩ := matching_boundaries hx.inj l.first.inj
    (by rw [hx.full, l.first.full, ← a.inputs, ← l.inputs])
  obtain ⟨o, ho⟩ := matching_boundaries hy.inj l.last.inj
    (by rw [hy.full, l.last.full, ← a.outputs, ← l.outputs])
  obtain ⟨f, hf, he⟩ := h.realize
  obtain ⟨g, hg, hw⟩ := l.records
  have eq := (congrArg Prod.snd (he 0 Sum.inl)).trans hg.symm
  have hp := (diagram_events eq).symm.trans hf
  have ht := diagram_ticks eq
  rw [Net.ticks_index, Net.ticks_index] at ht
  refine ⟨i, o, f, g, hi, ho, hf, hp, ht, ?_⟩
  refine Synchronized.of_diagram (t := 0) (E := ℕ) (w := Sum.inl ∘ z) ht ?_ ?_
    (Sum.inl_injective.comp hx.inj) (fun j => congrArg Sum.inl (hi j)) ?_ eq
  · rw [Net.events_index]
    exact hf.nodup_iff.mpr List.nodup_range
  · rw [Net.events_index]
    exact hp.nodup_iff.mpr List.nodup_range
  intro j
  rw [he 0 Sum.inl]
  apply Option.some.inj
  change some ((p.run 0 0 Sum.inl).1 (y j)) = _
  rw [← h.pins hy j, ho j]
  exact hw (o j)

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
