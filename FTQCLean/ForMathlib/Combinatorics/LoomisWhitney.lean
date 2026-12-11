/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Prod

/-!
# The discrete Loomis–Whitney inequality in three dimensions

For a finite set `S ⊆ α × β × γ` with coordinate projections `S_xy`, `S_xz`, `S_yz`,
`|S|² ≤ |S_xy| · |S_xz| · |S_yz|` (`LoomisWhitney.loomis_whitney`). In particular a set whose
three projections all have size at most `A` has at most `A^{3/2}` points
(`LoomisWhitney.card_sq_le_cube`).

**Proof.** Slice by the last coordinate: `|S| = ∑_z |S_z|`. Each slice embeds in `S_xy`, and in
`(S_xz)_z × (S_yz)_z`, so `|S_z|² ≤ |S_xy| · |(S_xz)_z| · |(S_yz)_z|`. Cauchy–Schwarz in `z` gives
`|S|² ≤ |S_xy| (∑_z |(S_xz)_z|)(∑_z |(S_yz)_z|) = |S_xy| |S_xz| |S_yz|`.

## References

* L. H. Loomis, H. Whitney, *An inequality related to the isoperimetric inequality*,
  Bull. AMS 55 (1949).
-/

open Finset

namespace LoomisWhitney

variable {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]

/-- Projection to the first two coordinates. -/
def pxy (S : Finset (α × β × γ)) : Finset (α × β) := S.image fun t => (t.1, t.2.1)

/-- Projection to the first and third coordinates. -/
def pxz (S : Finset (α × β × γ)) : Finset (α × γ) := S.image fun t => (t.1, t.2.2)

/-- Projection to the last two coordinates. -/
def pyz (S : Finset (α × β × γ)) : Finset (β × γ) := S.image fun t => t.2

variable (S : Finset (α × β × γ))

/-- The slice of `S` at height `z`. -/
def slice (z : γ) : Finset (α × β × γ) := S.filter fun t => t.2.2 = z

lemma card_slice_le_xy (z : γ) : #(slice S z) ≤ #(pxy S) := by
  refine card_le_card_of_injOn (fun t => (t.1, t.2.1)) (fun t ht => ?_) ?_
  · exact mem_image_of_mem _ (mem_filter.mp ht).1
  · intro t ht u hu h
    have h1 := (mem_filter.mp ht).2
    have h2 := (mem_filter.mp hu).2
    simp only [Prod.mk.injEq] at h
    ext <;> simp_all

lemma card_slice_le_prod (z : γ) :
    #(slice S z) ≤ #((pxz S).filter fun u => u.2 = z) * #((pyz S).filter fun u => u.2 = z) := by
  rw [← card_product]
  refine card_le_card_of_injOn (fun t => ((t.1, t.2.2), t.2)) (fun t ht => ?_) ?_
  · have h := mem_filter.mp ht
    simp only [coe_product, Set.mem_prod, coe_filter, Set.mem_ofPred_eq]
    exact ⟨⟨mem_image_of_mem _ h.1, h.2⟩, ⟨mem_image_of_mem _ h.1, h.2⟩⟩
  · intro t _ u _ h
    simp only [Prod.mk.injEq] at h
    ext <;> simp_all

/-- **Discrete Loomis–Whitney inequality** in three dimensions. -/
theorem loomis_whitney : #S ^ 2 ≤ #(pxy S) * #(pxz S) * #(pyz S) := by
  set Z := S.image fun t => t.2.2
  have hS : #S = ∑ z ∈ Z, #(slice S z) :=
    card_eq_sum_card_fiberwise fun t ht => mem_image_of_mem _ ht
  have hxz : #(pxz S) = ∑ z ∈ Z, #((pxz S).filter fun u => u.2 = z) := by
    refine card_eq_sum_card_fiberwise fun u hu => ?_
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hu
    exact mem_image_of_mem _ ht
  have hyz : #(pyz S) = ∑ z ∈ Z, #((pyz S).filter fun u => u.2 = z) := by
    refine card_eq_sum_card_fiberwise fun u hu => ?_
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hu
    exact mem_image_of_mem _ ht
  rw [hS, hxz, hyz, Finset.mul_sum Z (fun z => #((pxz S).filter fun u => u.2 = z)) (#(pxy S))]
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => Nat.zero_le _)
    (fun _ _ => Nat.zero_le _) fun z _ => ?_
  have h1 := card_slice_le_xy S z
  have h2 := card_slice_le_prod S z
  calc #(slice S z) ^ 2 = #(slice S z) * #(slice S z) := sq _
    _ ≤ #(pxy S) * (#((pxz S).filter fun u => u.2 = z) * #((pyz S).filter fun u => u.2 = z)) :=
        Nat.mul_le_mul h1 h2
    _ = _ := by ring

/-- If all three projections have at most `A` points, then `|S|² ≤ A³`. -/
theorem card_sq_le_cube {A : ℕ} (hxy : #(pxy S) ≤ A) (hxz : #(pxz S) ≤ A) (hyz : #(pyz S) ≤ A) :
    #S ^ 2 ≤ A ^ 3 := by
  calc #S ^ 2 ≤ #(pxy S) * #(pxz S) * #(pyz S) := loomis_whitney S
    _ ≤ A * A * A := Nat.mul_le_mul (Nat.mul_le_mul hxy hxz) hyz
    _ = A ^ 3 := by ring

end LoomisWhitney
