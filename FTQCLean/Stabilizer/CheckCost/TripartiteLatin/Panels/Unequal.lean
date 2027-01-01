/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Panels.TileLists
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Panels.Combine

/-!
# Unequal panels with arbitrary partial shifts

Classes of sizes `2l, 2r, 2a+1` admit any multiple of four
internal triangles up to `4l min(r,a)` for `2 ≤ l ≤ r`.
Fixing `l+r` preserves the price and endpoint counts, while
varying `lr` changes the length of the lists.
-/

open Function Finset

namespace Symp.Checks.TripartiteLatin

open PairedLatin

namespace Unequal

open Table

variable {l r a q : ℕ} {U : Type} [Fintype U]
  (t : Table l r a q) (e : (Fin q × Fin 3) ⊕ U ≃ Tile l r a)
  (he : ∀ i, e (.inl i) = t.tiles i)

omit [Fintype U] in
include he in
private theorem side (p : Tri q) (i : Fin 3) :
    edge (route e (.inr (p, i))) = sides (t.triangle p) i := by
  rw [route, he, t.side]

def layout (hl : 2 ≤ l) (hr : 2 ≤ r) : Layout (pairs e) Unit (Tri q) where
  blocks := block hl hr a
  extra := t.triangle
  two p i := by
    rw [← side t e he]
    simp [ends, apart]
  simple := by
    rintro ⟨p, i⟩ ⟨v, j⟩ h
    change ends (sides _ i) = ends (sides _ j) at h
    rw [← side t e he, ← side t e he] at h
    exact Sum.inr.inj (route_inj e (distinct h))
  apart p i s w := by
    rw [← side t e he]
    intro h
    have := route_inj e (a₁ := .inr (p, i)) (a₂ := .inl (s, w)) (distinct h)
    cases this
  tally f := by
    let g := fun i : Index l r a => f (edge i).1 (edge i).2
    have hh := (Equiv.ofBijective (route e) (route_bij e)).sum_comp g
    change (∑ i, g (route e i)) = ∑ i, g i at hh
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type] at hh
    simp only [Fintype.sum_unique, block, tally]
    rw [← hh]
    simp only [g, side t e he, corners]
    rfl

include he in
theorem price (hl : 2 ≤ l) (hr : 2 ≤ r) :
    (layout t e he hl hr).price = 2 * (l + r) + 2 * a + 1 := by
  simp [Layout.price, layout, block, panel, Piece.price, Center]
  omega

theorem count (e : (Fin q × Fin 3) ⊕ U ≃ Tile l r a) :
    Fintype.card (Slots l r U) + 6 * q = 2 * (l * r + (l + r) * a) + (l + r) := by
  have hh := Fintype.card_congr e
  simp only [Slots, Tile, Outer, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_bool, Fintype.card_fin] at hh ⊢
  omega

end Unequal

open Unequal

/-- Vary both outer widths independently while keeping a single
heavy panel. -/
theorem Component.unequal {l r a q : ℕ} (hl : 2 ≤ l) (hr : l ≤ r) (hq : q ≤ l * min r a) :
    Component (2 * a + 1) (l + r) (2 * (l * r + (l + r) * a) + (l + r) - 6 * q)
      1 (4 * q) (2 * (l + r) + 2 * a + 1) := by
  have hu := hl.trans hr
  obtain ⟨t⟩ := Table.exists_of_le hr hu hq
  obtain ⟨U, _, e, he⟩ := t.partition
  refine ⟨Unequal.Center a, Unequal.Outer l r, Unequal.Slots l r U, Unit, Table.Tri q,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, _,
    Unequal.layout t e he hl hu, ?_, ?_, ?_, rfl, ?_, (Unequal.price t e he hl hu).le⟩
  · simp [Unequal.Center]; omega
  · simp [Unequal.Outer]
  · have := Unequal.count e
    omega
  simp [Table.Tri]
  omega

end Symp.Checks.TripartiteLatin
