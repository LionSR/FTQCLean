/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.File.Graph

/-!
# Eliminating redundant permutations without moving a single gate
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

namespace Concise

/-- The order on either end of a subtree is accumulated through
wire-only nodes. A binary node and a leaf each consume one pair of
orders, even when either order is empty. -/
def pack : {A B C D : Ports} → Net G J A B → (C ≃ A) → (D ≃ B) → Net G J C D
  | _, _, _, _, .gate j g, i, o => (Net.gate j g).wires i o
  | _, _, _, _, .thenDo u v, i, o =>
    ((pack u (.refl _) (.refl _)).thenDo (pack v (.refl _) (.refl _))).wires i o
  | _, _, _, _, .both u v, i, o =>
    ((pack u (.refl _) (.refl _)).both (pack v (.refl _) (.refl _))).wires i o
  | _, _, _, _, .wires u a b, i, o => pack u (i.trans a) (o.trans b)

def compact (u : Net G J A B) := pack u (Equiv.refl A) (Equiv.refl B)

theorem packed_cost (u : Net G J A B) (i : C ≃ A) (o : D ≃ B) :
    (pack u i o).events = u.events ∧ (pack u i o).ticks = u.ticks ∧
    (pack u i o).space = u.space ∧ ((pack u i o).Timed ↔ u.Timed) := by
  induction u generalizing C D with
  | gate => exact ⟨rfl, rfl, rfl, Iff.rfl⟩
  | thenDo u v hu hv | both u v hu hv =>
    have p := hu (.refl _) (.refl _)
    have q := hv (.refl _) (.refl _)
    simp only [pack, Net.events, Net.ticks, Net.space, Net.Timed, p.1, q.1,
      p.2.1, q.2.1, p.2.2.1, q.2.2.1, p.2.2.2, q.2.2.2, iff_self, and_self]
  | wires u a b hu => exact hu (i.trans a) (o.trans b)

theorem compact_cost (u : Net G J A B) :
    (compact u).events = u.events ∧ (compact u).ticks = u.ticks ∧
    (compact u).space = u.space ∧ ((compact u).Timed ↔ u.Timed) :=
  packed_cost u (.refl _) (.refl _)

theorem packed_length (u : Net G J A B) (i : C ≃ A) (o : D ≃ B) :
    (encode (pack u i o)).length + 2 = 4 * u.events.length := by
  induction u generalizing C D with
  | gate => rfl
  | thenDo u v hu hv | both u v hu hv =>
    have p := hu (.refl _) (.refl _)
    have q := hv (.refl _) (.refl _)
    simp only [pack, Net.events, encode, List.length_append, List.length_cons, List.length_nil]
    omega
  | wires u a b hu => exact hu (i.trans a) (o.trans b)

end Concise

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
