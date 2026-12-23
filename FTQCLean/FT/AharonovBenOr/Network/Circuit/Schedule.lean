/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Circuit.Expansion

/-!
# Occurrences, parallel time and workspace of the compiled net

The list includes source preparation and idle vertices. Simultaneous
branches have equal running times. The workspace bound includes the
private wires used inside each recipe, even if discarded later.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {A B C D E F Q X Y Z : Ports}

variable {G : Alphabet Q} {S : Ports} {m w p : ℕ} {J K : Type}

namespace Net

def events : {A B : Ports} → Net G J A B → List J
  | _, _, .gate j _ => [j]
  | _, _, .thenDo u v => u.events ++ v.events
  | _, _, .both u v => u.events ++ v.events
  | _, _, .wires u _ _ => u.events

def ticks : {A B : Ports} → Net G J A B → ℕ
  | _, _, .gate _ _ => 1
  | _, _, .thenDo u v => u.ticks + v.ticks
  | _, _, .both u v => max u.ticks v.ticks
  | _, _, .wires u _ _ => u.ticks

/-- A waiting wire is represented by explicit locations. -/
def Timed : {A B : Ports} → Net G J A B → Prop
  | _, _, .gate _ _ => True
  | _, _, .thenDo u v => u.Timed ∧ v.Timed
  | _, _, .both u v => u.Timed ∧ v.Timed ∧ u.ticks = v.ticks
  | _, _, .wires u _ _ => u.Timed

def space : {A B : Ports} → Net G J A B → ℕ
  | _, _, .gate _ g => max (Fintype.card (G.input g)) (Fintype.card (G.output g))
  | _, _, .thenDo u v => max u.space v.space
  | _, _, .both u v => u.space + v.space
  | _, _, .wires u _ _ => u.space

theorem events_index (f : J → K) (u : Net G J A B) :
    (u.index f).events = u.events.map f := by
  induction u <;> simp_all only [events, index, List.map_cons, List.map_nil, List.map_append]

theorem ticks_index (f : J → K) (u : Net G J A B) : (u.index f).ticks = u.ticks := by
  induction u <;> simp_all only [ticks, index]

theorem space_index (f : J → K) (u : Net G J A B) : (u.index f).space = u.space := by
  induction u <;> simp_all only [space, index]

theorem timed_index (f : J → K) (u : Net G J A B) : (u.index f).Timed ↔ u.Timed := by
  induction u <;> simp_all only [Timed, index, ticks_index]

end Net

namespace Book

structure Schedule (P : Book G S m) (w p : ℕ) : Prop where
  once : ∀ g, (P.recipe g).events.Nodup
  timed : ∀ g, (P.recipe g).Timed
  ticks : ∀ g, (P.recipe g).ticks = w
  space : ∀ g, (P.recipe g).space ≤
    max (Fintype.card (G.input g)) (Fintype.card (G.output g)) * p

variable {P : Book G S m}

theorem Schedule.ticks_grow (h : P.Schedule w p) (u : Net G J A B) :
    (P.grow u).ticks = u.ticks * w := by
  induction u with
  | gate j g => rw [grow, Net.ticks_index, h.ticks, Net.ticks, one_mul]
  | thenDo u v hu hv => rw [grow, Net.ticks, hu, hv, Net.ticks, add_mul]
  | both u v hu hv =>
    change max (P.grow u).ticks (P.grow v).ticks = max u.ticks v.ticks * w
    rw [hu, hv]
    rcases le_total u.ticks v.ticks with h | h
    · rw [max_eq_right h, max_eq_right (Nat.mul_le_mul_right _ h)]
    rw [max_eq_left h, max_eq_left (Nat.mul_le_mul_right _ h)]
  | wires u i o hu => exact hu

theorem Schedule.timed_grow (h : P.Schedule w p) (u : Net G J A B)
    (ht : u.Timed) : (P.grow u).Timed := by
  induction u with
  | gate j g => rw [grow, Net.timed_index]; exact h.timed g
  | thenDo u v hu hv => exact ⟨hu ht.1, hv ht.2⟩
  | both u v hu hv =>
    refine ⟨hu ht.1, hv ht.2.1, ?_⟩
    rw [h.ticks_grow, h.ticks_grow, ht.2.2]
  | wires u i o hu => exact hu ht

theorem Schedule.space_grow (h : P.Schedule w p) (u : Net G J A B) :
    (P.grow u).space ≤ u.space * p := by
  induction u with
  | gate j g => rw [grow, Net.space_index]; exact h.space g
  | thenDo u v hu hv =>
    exact max_le (hu.trans (Nat.mul_le_mul_right _ (le_max_left _ _)))
      (hv.trans (Nat.mul_le_mul_right _ (le_max_right _ _)))
  | both u v hu hv =>
    rw [Net.space, add_mul]
    exact Nat.add_le_add hu hv
  | wires u i o hu => exact hu

theorem Schedule.ticks_compile (h : P.Schedule w p) (r : ℕ) (u : Net G J A B) :
    (P.compile r u).ticks = u.ticks * w ^ r := by
  induction r generalizing J A B with
  | zero => rw [pow_zero, mul_one]; rfl
  | succ r ih =>
    exact (ih (P.grow u)).trans (by rw [h.ticks_grow, mul_assoc, pow_succ'])

theorem Schedule.timed_compile (h : P.Schedule w p) (r : ℕ) (u : Net G J A B) (ht : u.Timed) :
    (P.compile r u).Timed := by
  induction r generalizing J A B with
  | zero => exact ht
  | succ r ih => exact ih _ (h.timed_grow u ht)

theorem Schedule.space_compile (h : P.Schedule w p) (r : ℕ) (u : Net G J A B) :
    (P.compile r u).space ≤ u.space * p ^ r := by
  induction r generalizing J A B with
  | zero => rw [pow_zero, mul_one]; exact le_rfl
  | succ r ih =>
    rw [compile, pow_succ', ← mul_assoc]
    exact (ih _).trans (Nat.mul_le_mul_right _ (h.space_grow _))

end Book

end

end FTQCLean.AharonovBenOr.LevelReduction
