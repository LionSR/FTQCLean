/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Compiler.Circuit.CompilerMenu
import FTQCLean.FT.AharonovBenOr.Network.Circuit.Blocks

/-!
# Replacing each symbol by a fixed number of digits

A word-valued gate is one mixed gate on a larger set of ports. This
operation is exact, even when the two arities are different.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}

variable {L : Alphabet (words S Q)}

def Alphabet.unroll (L : Alphabet (words S Q)) : Alphabet Q where
  Symbol := L.Symbol
  input g := grid (L.input g) S
  output g := grid (L.output g) S
  gate g := (L.gate g).reindex (collect _ S Q) (collect _ S Q)
  complete g := (L.complete g).reindex _ _

theorem grid_card (A S : Ports) : Fintype.card (grid A S) = Fintype.card A * Fintype.card S :=
  Fintype.card_prod A S

theorem grid_arity (A B S : Ports) :
    arity (grid A S) (grid B S) = arity A B * Fintype.card S := by
  rw [arity, arity, grid_card, grid_card, max_mul_of_nonneg _ _ (Nat.zero_le _)]

theorem Alphabet.Bounded.unroll [Nonempty S] (h : L.Bounded b) :
    L.unroll.Bounded (b * Fintype.card S) := by
  intro g
  change 0 < arity (grid (L.input g) S) (grid (L.output g) S) ∧
    arity (grid (L.input g) S) (grid (L.output g) S) ≤ _
  rw [grid_arity]
  exact ⟨Nat.mul_pos (h g).1 Fintype.card_pos, Nat.mul_le_mul_right _ (h g).2⟩

namespace Net

def unroll : {A B : Ports} → Net L J A B → Net L.unroll J (grid A S) (grid B S)
  | _, _, .gate j g => .gate (G := L.unroll) j g
  | _, _, .thenDo u v => .thenDo u.unroll v.unroll
  | _, _, .both u v => .wires (.both u.unroll v.unroll) (splitGrid _ _ S) (splitGrid _ _ S)
  | _, _, .wires u i o => .wires u.unroll (gridMove S i) (gridMove S o)

theorem unroll_events (u : Net L J A B) : u.unroll.events = u.events := by
  induction u <;> simp only [unroll, events, *]

theorem unroll_ticks (u : Net L J A B) : u.unroll.ticks = u.ticks := by
  induction u <;> simp only [unroll, ticks, *]

theorem unroll_space (u : Net L J A B) : u.unroll.space = u.space * Fintype.card S := by
  induction u with
  | gate _ g => exact grid_arity _ _ _
  | thenDo u v hu hv =>
    rw [unroll, space, space, hu, hv, max_mul_of_nonneg _ _ (Nat.zero_le _)]
  | both u v hu hv => rw [unroll, space, space, space, hu, hv, add_mul]
  | wires _ _ _ hu => exact hu

theorem unroll_timed (u : Net L J A B) : u.unroll.Timed ↔ u.Timed := by
  induction u <;> simp only [unroll, Timed, unroll_ticks, *]

end Net

end

end FTQCLean.AharonovBenOr.LevelReduction
