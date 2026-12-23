/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.File.Ordered
import FTQCLean.FT.AharonovBenOr.Numbers.Printing.Precision
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.Polylog

/-!
# No hidden occurrences in the output format

Copies contribute precisely one token per actual gate in each
addressed row. The other visible tokens are purely structural.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

theorem Tiling.length {u : Net G I A B} {v : Net G J C D} {s : Finset X}
    {a : C → X × A} {b : D → X × B} (h : Tiling u X s v a b) :
    v.events.length = s.card * u.events.length := by
  induction h with
  | leaf i t =>
    rw [Net.events_index, List.length_map, card_singleton, one_mul]
  | side _ _ e h k =>
    rw [Net.events, List.length_append, h, k, Finset.card_union_of_disjoint e, Nat.add_mul]
  | wires _ _ _ h => exact h

theorem count_replicate (n : ℕ) (l : List (Token E)) :
    count (List.replicate n l).flatten = n * count l := by
  induction n with
  | zero => rw [zero_mul]; rfl
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, count_append, ih, Nat.succ_mul, Nat.add_comm]

theorem count_repeat (n : ℕ) (l : List (Token E)) :
    count (repeatFile n l) = n * count l := by
  have hz (k : ℕ) : count (List.replicate k (adjacent (E := E))) = 0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ, ← List.singleton_append, count_append, ih]
      rfl
  rw [repeatFile, count_append, count_replicate, hz, Nat.add_zero]

theorem Spells.occurrences {u : Net G J A B} {x y l} (h : Spells u x y l) :
    count l = u.events.length := by
  induction h with
  | gate => rfl
  | seq _ _ h k | par _ _ h k =>
    simp only [count_append, h, k, Net.events, List.length_append, serial, adjacent,
      count_routing, Nat.add_zero]
  | wires _ _ _ h => exact h
  | numbers _ _ _ h => rw [count_append, h, permute, count_routing, Nat.add_zero]
  | tiles _ p _ _ _ h => rw [p.length, card_univ, count_repeat, h]

theorem Spells.nonempty {u : Net G J A B} {x y l} (h : Spells u x y l) :
    l.isEmpty = false := by
  have hp := u.events_pos
  rw [← h.occurrences] at hp
  cases l
  · exact (Nat.lt_irrefl 0 hp).elim
  rfl

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
