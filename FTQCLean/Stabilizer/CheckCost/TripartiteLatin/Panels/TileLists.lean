/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Panels.TileTable

/-!
# Balanced edge lists on all unused tiles

The two matchings of each remaining tile go to opposite lists.
The unpaired center handles the bias separately, so the two
outer classes can have different sizes.
-/

open Finset Function

namespace Symp.Checks.TripartiteLatin.Unequal

open PairedLatin Table

abbrev Slots (l r : ℕ) (U : Type) := (U × Bool) ⊕ Outer l r
abbrev Source (l r q : ℕ) (U : Type) := (Bool × Slots l r U) ⊕ (Tri q × Fin 3)

variable {l r a q : ℕ} {U : Type} (e : (Fin q × Fin 3) ⊕ U ≃ Tile l r a)

def pick (s : Bool) : Slots l r U → Index l r a
  | .inl (u, b) => .inl (e (.inr u), b, s ^^ b)
  | .inr x => .inr (!s, x)

def route : Source l r q U → Index l r a
  | .inl (s, x) => pick e s x
  | .inr (p, i) => .inl (e (.inl (p.1, i)), bits i p.2.1 p.2.2)

theorem route_inj : Injective (route e) := by
  rintro (⟨s, ⟨u, b⟩ | x⟩ | ⟨⟨j, b, c⟩, i⟩) (⟨d, ⟨v, f⟩ | y⟩ | ⟨⟨k, g, h⟩, m⟩) he
  all_goals try solve | simp [route, pick] at he
  · have he' : u = v ∧ b = f ∧ (s ^^ b) = (d ^^ f) := by simpa [route, pick] using he
    obtain ⟨rfl, rfl, hs⟩ := he'
    cases s <;> cases d <;> cases b <;> simp_all
  · have he' : s = d ∧ x = y := by simpa [route, pick] using he
    rw [he'.1, he'.2]
  have he' : (j = k ∧ i = m) ∧ bits i b c = bits m g h := by simpa [route] using he
  obtain ⟨⟨rfl, rfl⟩, hb⟩ := he'
  obtain ⟨rfl, rfl⟩ := bits_inj _ _ _ _ _ hb
  rfl

theorem route_bij : Bijective (route e) := by
  let : Fintype U := Fintype.ofInjective (fun x => e (.inr x)) (e.injective.comp Sum.inr_injective)
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨route_inj e, ?_⟩
  have he := Fintype.card_congr e
  simp only [Source, Tri, Index, Slots, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_bool, Fintype.card_fin] at he ⊢
  omega

private def occurs (v : V l r a) (s : Bool) (x : Slots l r U) : ℕ :=
  if v ∈ ends (edge (pick e s x)) then 1 else 0

private theorem on_tile (v : V l r a) (u : U) :
    ∑ b, occurs e v false (.inl (u, b)) = ∑ b, occurs e v true (.inl (u, b)) := by
  rw [Fintype.sum_bool, Fintype.sum_bool]
  rcases h : e (.inr u) with ⟨i, j⟩ | ⟨x, k⟩
  all_goals
    rcases v with z | ⟨b, y⟩
    · simp [occurs, pick, h, edge, ends, add_comm]
    rcases y with m | n <;> cases b <;> simp [occurs, pick, h, edge, ends]

private theorem on_spokes (v : V l r a) :
    (∑ x, occurs e v false (.inr x)) + bias false v =
      (∑ x, occurs e v true (.inr x)) + bias true v := by
  rcases v with z | ⟨_ | _, x⟩ <;> simp [occurs, pick, edge, ends, bias]

def pairs [Fintype U] : Pairs (Center a) (Outer l r) (Slots l r U) where
  x s w := (edge (pick e s w)).1
  y s w := (edge (pick e s w)).2
  apart s w := apart _
  simple := by
    intro x y h
    exact Sum.inl.inj (route_inj e (a₁ := .inl x) (a₂ := .inl y) (distinct h))
  balance := by
    intro v
    rw [card_filter, card_filter]
    change (∑ w, occurs e v false w) + _ = (∑ w, occurs e v true w) + _
    rw [Fintype.sum_sum_type (occurs e v false), Fintype.sum_sum_type (occurs e v true),
      add_assoc, add_assoc, on_spokes]
    simp only [Fintype.sum_prod_type, on_tile]

end Symp.Checks.TripartiteLatin.Unequal
