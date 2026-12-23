/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.File.Ordered
import FTQCLean.FT.AharonovBenOr.Network.Channel.Reorder

/-!
# The physical predecessor graph of a timed network

A terminal can be an external input or a specific output port of
a numbered gate. Each node records the exact input at every pin
and the tick. Multiset order within a clock tick has no significance.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

abbrev Tip (G : Alphabet Q) (J E : Type) :=
  E ⊕ J × (Σ g : G.Symbol, (G.output g).Carrier)

abbrev Node (G : Alphabet Q) (J E : Type) :=
  ℕ × J × (Σ g : G.Symbol, (G.input g → Tip G J E))

def diagram : {A B : Ports} → Net G J A B → ℕ → (A → Tip G J E) →
    (B → Tip G J E) × Multiset (Node G J E)
  | _, _, .gate j g, n, x => (fun i => .inr (j, ⟨g, i⟩), {(n, j, ⟨g, x⟩)})
  | _, _, .thenDo u v, n, x =>
    let l := diagram u n x
    let r := diagram v (n + u.ticks) l.1
    (r.1, l.2 + r.2)
  | _, _, .both u v, n, x =>
    let l := diagram u n (fun i => x (.inl i))
    let r := diagram v n (fun i => x (.inr i))
    (Sum.elim l.1 r.1, l.2 + r.2)
  | _, _, .wires u i o, n, x =>
    let l := diagram u n (fun j => x (i.symm j))
    (fun j => l.1 (o j), l.2)

theorem clock_diagram {u v : Net G J A B} (e : Reorders u v) (n : ℕ) (x : A → Tip G J E) :
    diagram u n x = diagram v n x := by
  induction e generalizing n with
  | refl => rfl
  | trans _ _ h k => exact (h n x).trans (k n x)
  | seq h _ a b =>
    simp only [diagram, a, b, h.ticks]
  | par _ _ h k =>
    simp only [diagram, h, k]
  | ports _ _ _ h =>
    simp only [diagram, h]
  | assoc =>
    simp only [diagram, Net.ticks, add_assoc]
  | swap u v w z h _ =>
    simp only [diagram, Net.ticks, h, max_self, Sum.elim_inl, Sum.elim_inr]
    rw [add_add_add_comm]
  | spread => rfl

def graph (u : Net G J A B) := diagram (E := A) u 0 Sum.inl

theorem graph_preserved {u v : Net G J A B} (e : Reorders u v) : graph u = graph v :=
  clock_diagram e _ _

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
