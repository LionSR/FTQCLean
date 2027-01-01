/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Panels.Tiles
import Mathlib.Algebra.Group.Fin.Basic

/-!
# Assigning whole tiles to internal triangles

A Latin rectangle gives triples of pair indices with no repeated
projection. Each triple consumes three tiles. On the six vertices,
the four even-parity triangles partition the twelve edges.
-/

open Function

namespace Symp.Checks.TripartiteLatin.Unequal

open PairedLatin

/-- No two triples use the same pair of indices. -/
structure Table (l r a q : ℕ) where
  x : Fin q → Fin l
  y : Fin q → Fin r
  z : Fin q → Fin a
  xy : Injective fun i => (x i, y i)
  xz : Injective fun i => (x i, z i)
  yz : Injective fun i => (y i, z i)

namespace Table

variable {l r a q : ℕ}

/-- Any subset of cells of the rectangle gives the required table. -/
theorem exists_of_le (hl : l ≤ r) (hr : 2 ≤ r) (hq : q ≤ l * min r a) :
    Nonempty (Table l r a q) := by
  let : NeZero r := ⟨by omega⟩
  obtain ⟨p⟩ := Embedding.nonempty_of_card_le (α := Fin q) (β := Fin l × Fin (min r a))
    (by simpa)
  let u := Fin.castLE (min_le_left r a)
  let v := Fin.castLE (min_le_right r a)
  have hu : Injective u := Fin.castLE_injective _
  have hv : Injective v := Fin.castLE_injective _
  refine ⟨fun i => (p i).1, fun i => Fin.castLE hl (p i).1 + u (p i).2,
    fun i => v (p i).2, ?_, ?_, ?_⟩
  · intro i j h
    obtain ⟨hx, hy⟩ := Prod.mk.inj h
    rw [hx] at hy
    exact p.injective (Prod.ext hx (hu (add_left_cancel hy)))
  · intro i j h
    obtain ⟨hx, hz⟩ := Prod.mk.inj h
    exact p.injective (Prod.ext hx (hv hz))
  intro i j h
  obtain ⟨hy, hz⟩ := Prod.mk.inj h
  have he := hv hz
  rw [he] at hy
  exact p.injective (Prod.ext (Fin.castLE_injective hl (add_right_cancel hy)) he)

variable (t : Table l r a q)

def tiles (p : Fin q × Fin 3) : Tile l r a :=
  ![.inr (.inl (t.x p.1), t.z p.1), .inr (.inr (t.y p.1), t.z p.1),
    .inl (t.x p.1, t.y p.1)] p.2

theorem disjoint : Injective t.tiles := by
  rintro ⟨i, s⟩ ⟨j, u⟩ h
  fin_cases s <;> fin_cases u <;> try solve | simp [tiles] at h
  · have he : t.x i = t.x j ∧ t.z i = t.z j := by simpa [tiles] using h
    exact Prod.ext (t.xz (Prod.ext he.1 he.2)) rfl
  · have he : t.y i = t.y j ∧ t.z i = t.z j := by simpa [tiles] using h
    exact Prod.ext (t.yz (Prod.ext he.1 he.2)) rfl
  exact Prod.ext (t.xy (Sum.inl.inj h)) rfl

/-- Enumerate leftover tiles separately, with no choices about
how many are needed. -/
theorem partition :
    ∃ (U : Type) (_ : Fintype U) (e : (Fin q × Fin 3) ⊕ U ≃ Tile l r a),
      ∀ i, e (.inl i) = t.tiles i := by
  classical
  let s := Set.range t.tiles
  let g := Equiv.ofInjective t.tiles t.disjoint
  exact ⟨↥(sᶜ), inferInstance, (Equiv.sumCongr g (Equiv.refl _)).trans
    (Equiv.Set.sumCompl s), fun _ => rfl⟩

abbrev Tri (q : ℕ) := Fin q × Bool × Bool

def triangle (p : Tri q) : Trio (V l r a) :=
  (.inr (p.2.1, .inl (t.x p.1)), .inr (p.2.2, .inr (t.y p.1)),
    .inl (some (t.z p.1, p.2.1 ^^ p.2.2)))

def bits (s : Fin 3) (b c : Bool) : Bool × Bool :=
  ![(b, b ^^ c), (c, b ^^ c), (b, c)] s

theorem bits_inj (s : Fin 3) (b c d e : Bool) (h : bits s b c = bits s d e) :
    b = d ∧ c = e := by
  fin_cases s <;> cases b <;> cases c <;> cases d <;> cases e <;> simp_all [bits]

theorem side (p : Tri q) (s : Fin 3) :
    edge (.inl (t.tiles (p.1, s), bits s p.2.1 p.2.2)) = sides (t.triangle p) s := by
  fin_cases s <;> rfl

end Table

end Symp.Checks.TripartiteLatin.Unequal
