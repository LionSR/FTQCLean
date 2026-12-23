/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Implementation.Names
import FTQCLean.FT.AharonovBenOr.Network.Response.ClaimNine

/-!
# Timed replacement by a different physical gate set

Each gate has a finite implementing circuit of the same type.
Expansion tags its locations with the original gate name.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w m k r : ℕ} {μ η ε q : ℝ} {P : Book G S m} {c : Coding Q S}
structure Implementation (G H : Alphabet Q) (s : ℕ) where
  body : ∀ g, Net H (Fin s) (G.input g) (G.output g)

namespace Implementation

variable (L : Implementation G H s)

/-- A common clock for a gate library. The width multiplier counts work wires. -/
structure Fits (t w : ℕ) : Prop where
  once : ∀ g, (L.body g).events.Nodup
  timed : ∀ g, (L.body g).Timed
  ticks : ∀ g, (L.body g).ticks = t
  space : ∀ g, (L.body g).space ≤
    max (Fintype.card (G.input g)) (Fintype.card (G.output g)) * w

def Approximates (μ : ℝ) : Prop :=
  ∀ g, Diamond ((L.body g).ideal.map - (G.gate g).map) μ

def expand : {A B : Ports} → Net G J A B → Net H (J × Fin s) A B
  | _, _, .gate j g => (L.body g).index (Prod.mk j)
  | _, _, .thenDo u v => (expand u).thenDo (expand v)
  | _, _, .both u v => (expand u).both (expand v)
  | _, _, .wires u i o => (expand u).wires i o

theorem owner (u : Net G J A B) (i : J × Fin s) (hi : i ∈ (L.expand u).events) :
    i.1 ∈ u.events := by
  induction u with
  | gate j g =>
    rw [expand, Net.events_index] at hi
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hi
    exact List.mem_singleton_self _
  | thenDo u v ih jh | both u v ih jh =>
    rw [expand, Net.events, List.mem_append] at hi
    rw [Net.events, List.mem_append]
    exact hi.imp ih jh
  | wires u i o ih => exact ih hi

variable {L}

theorem Fits.count (h : L.Fits t w) (g : G.Symbol) :
    (L.body g).events.length ≤ s := by
  rw [← List.toFinset_card_of_nodup (h.once g)]
  simpa using (card_le_univ (L.body g).events.toFinset)

theorem Fits.ticks_expand (h : L.Fits t w) (u : Net G J A B) :
    (L.expand u).ticks = u.ticks * t := by
  induction u with
  | gate j g => rw [expand, Net.ticks_index, h.ticks, Net.ticks, one_mul]
  | thenDo u v ih jh => rw [expand, Net.ticks, Net.ticks, ih, jh, add_mul]
  | both u v ih jh =>
    rw [expand, Net.ticks, Net.ticks, ih, jh]
    rcases le_total u.ticks v.ticks with h | h
    · rw [max_eq_right h, max_eq_right (Nat.mul_le_mul_right _ h)]
    rw [max_eq_left h, max_eq_left (Nat.mul_le_mul_right _ h)]
  | wires u i o ih => exact ih

theorem Fits.timed_expand (h : L.Fits t w) (u : Net G J A B) (hu : u.Timed) :
    (L.expand u).Timed := by
  induction u with
  | gate j g => exact (Net.timed_index _ _).mpr (h.timed g)
  | thenDo u v ih jh => exact ⟨ih hu.1, jh hu.2⟩
  | both u v ih jh =>
    refine ⟨ih hu.1, jh hu.2.1, ?_⟩
    rw [h.ticks_expand, h.ticks_expand, hu.2.2]
  | wires u i o ih => exact ih hu

end Implementation

end

end FTQCLean.AharonovBenOr.LevelReduction
