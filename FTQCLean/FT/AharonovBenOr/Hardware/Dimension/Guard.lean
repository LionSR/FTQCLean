/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Hardware.Dimension.Register
import FTQCLean.FT.AharonovBenOr.Hardware.Dimension.Grid

/-!
# Resetting at every gate boundary

A guard is part of the mixed transition to be synthesized, including
at an idle. Every incident input is reset independently before it
interacts with the other inputs. The output always uses the chosen
basis inclusion unless the transition itself is faulty.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}
variable {T X : Ports}

variable (a : Adapter Q T)

def Alphabet.guard (G : Alphabet Q) : Alphabet T where
  Symbol := G.Symbol
  input := G.input
  output := G.output
  gate g := (a.pack _).comp ((G.gate g).comp (a.unpack _))
  complete g := (a.pack_tp _).comp ((G.complete g).comp (a.unpack_tp _))

theorem Alphabet.Bounded.guard (h : G.Bounded b) : (G.guard a).Bounded b := h

namespace Net

def guard : {A B : Ports} → Net G J A B → Net (G.guard a) J A B
  | _, _, .gate j g => .gate (G := G.guard a) j g
  | _, _, .thenDo u v => .thenDo (guard u) (guard v)
  | _, _, .both u v => .both (guard u) (guard v)
  | _, _, .wires u i o => .wires (guard u) i o

theorem guard_events (u : Net G J A B) : (u.guard a).events = u.events := by
  induction u <;> simp only [guard, events, *]

theorem guard_ticks (u : Net G J A B) : (u.guard a).ticks = u.ticks := by
  induction u <;> simp only [guard, ticks, *]

theorem guard_space (u : Net G J A B) : (u.guard a).space = u.space := by
  induction u with
  | gate => rfl
  | thenDo u v hu hv => rw [guard, space, space, hu, hv]
  | both u v hu hv => rw [guard, space, space, hu, hv]
  | wires _ _ _ hu => exact hu

theorem guard_timed (u : Net G J A B) : (u.guard a).Timed ↔ u.Timed := by
  induction u <;> simp only [guard, Timed, guard_ticks, *]

theorem guard_index {I : Type} (u : Net G J A B) (e : J → I) :
    (u.index e).guard a = (u.guard a).index e := by
  induction u with
  | gate => rfl
  | thenDo u v hu hv => rw [index, guard, guard, index, hu, hv]
  | both u v hu hv => rw [index, guard, guard, index, hu, hv]
  | wires u i o hu => rw [index, guard, guard, index, hu]

end Net

end

end FTQCLean.AharonovBenOr.LevelReduction
