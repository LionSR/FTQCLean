/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.Tricolor.DiagonalTriples
import FTQCLean.Stabilizer.CheckCost.PairLayer.PairTrade

/-!
# Counting all three Pauli labels in a partial spread

Use the three cyclic orderings of each line as disjoint
triangles. Every ordered pair of distinct letters on one
site contributes one solution. Between sites only the marked
supports contribute, with at most nine labelings per orientation.
-/

open Finset Function F2.Triangles

namespace Symp.Checks

variable {ι α κ : Type*} {g : κ → Symp α F2}

/-- Rotate the three Pauli labels on each line. -/
def rotated (g : κ → Symp α F2) (a : Fin 3) (p : α × Fin 3) :=
  columns g (p.1, p.2 + a)

theorem Separate.rotated_injective (hs : Separate g) (a : Fin 3) :
    Injective (rotated g a) := by
  intro p q h
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj (hs.2 h)
  exact Prod.ext h₁ (add_right_cancel h₂)

/-- A row for each nonzero point of every syndrome line. -/
theorem Separate.triangles (hs : Separate g) :
    F2.Triangles (rotated g 0) (rotated g 1) (rotated g 2) := by
  refine ⟨fun p => ?_, hs.rotated_injective _, hs.rotated_injective _, hs.rotated_injective _⟩
  simp only [rotated, add_zero, column_cycle]

variable [Fintype α] [Fintype κ] [DecidableEq ι]

/-- Any pair of sites participating in a collision is in `B`.
We allow the sites to lie in a larger register via `f`. -/
theorem Separate.count_le (hs : Separate g)
    (f : α ↪ ι) {B : Finset (Finset ι)} (hc : ∀ U ∈ B, #U = 2)
    (hb : ∀ p q r, columns g p + columns g q = columns g r →
      p.1 ≠ q.1 → {f p.1, f q.1} ∈ B) :
    count (rotated g 0) (rotated g 1) (rotated g 2) ≤ 6 * Fintype.card α + 18 * #B := by
  let J := (univ : Finset α).image fun i => (f i, f i)
  let T := (univ : Finset (Fin 3))
  let D := (J ×ˢ T.offDiag) ∪ (B.biUnion offDiag ×ˢ (T ×ˢ T))
  have hd : #D ≤ 6 * Fintype.card α + 18 * #B := by
    have hj : #J ≤ Fintype.card α := card_image_le.trans_eq card_univ
    apply (card_union_le _ _).trans
    rw [card_product, card_product, card_product, oriented_card hc, offDiag_card,
      show #T = 3 by simp [T]]
    omega
  let key (e : Edge (α × Fin 3)) :=
    ((f e.1.1, f e.2.1.1), (e.1.2, e.2.1.2 + 1))
  refine (card_le_card_of_injOn key ?_ ?_).trans hd
  · intro e he
    have hx := (F2.Triangles.mem.mp he).2.2.2
    simp only [rotated, add_zero] at hx
    by_cases hij : e.1.1 = e.2.1.1
    · have hab : e.1.2 ≠ e.2.1.2 + 1 := by
        intro hah
        rw [hij, hah, F2.vec_add_self] at hx
        exact hs.1 _ hx.symm
      exact mem_union.mpr (.inl (mem_product.mpr
        ⟨mem_image.mpr ⟨e.1.1, mem_univ _, Prod.ext rfl (congrArg f hij)⟩,
         mem_offDiag.mpr ⟨mem_univ _, mem_univ _, hab⟩⟩))
    have hB := hb _ _ _ hx hij
    exact mem_union.mpr (.inr (mem_product.mpr
      ⟨mem_biUnion.mpr ⟨_, hB, mem_offDiag.mpr
        ⟨by simp [key], by simp [key], f.injective.ne hij⟩⟩, mem_product.mpr
          ⟨mem_univ _, mem_univ _⟩⟩))
  intro e he v hv hh
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj hh
  have ha : e.1 = v.1 := Prod.ext (f.injective (Prod.mk.inj h₁).1) (Prod.mk.inj h₂).1
  have hb' : e.2.1 = v.2.1 := Prod.ext (f.injective (Prod.mk.inj h₁).2)
    (add_right_cancel (Prod.mk.inj h₂).2)
  refine Prod.ext ha (Prod.ext hb' (hs.triangles.output ?_))
  rw [← (F2.Triangles.mem.mp he).2.2.2, ← (F2.Triangles.mem.mp hv).2.2.2, ha, hb']

end Symp.Checks
