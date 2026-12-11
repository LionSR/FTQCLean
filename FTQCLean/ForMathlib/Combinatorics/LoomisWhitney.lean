/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Ring

/-!
# The discrete Loomis–Whitney inequality

**Theorem** (`LoomisWhitney.card_sq_le`). A finite set `S ⊆ X × Y × Z` satisfies
`|S|² ≤ |π_{xy} S| · |π_{xz} S| · |π_{yz} S|`, where the `π` are the coordinate projections.
For example, a set of unit cubes in space is bounded by the areas of its three shadows.

**Proof.** Slice by the last coordinate: the slice `S_z` injects into `π_{xy} S` and into
`A_z × B_z`, where `A_z, B_z` are the fibres of `π_{xz} S` and `π_{yz} S` over `z`. So
`|S_z|² ≤ P a_z b_z` with `P = |π_{xy} S|`, `a_z = |A_z|`, `b_z = |B_z|`. A square-root-free
Cauchy–Schwarz (`LoomisWhitney.sq_sum_le`) gives
`(∑ |S_z|)² ≤ P (∑ a_z)(∑ b_z)`: from `|S_z|² |S_w|² ≤ P² (a_z b_w)(a_w b_z)` and AM–GM,
`2 |S_z| |S_w| ≤ P (a_z b_w + a_w b_z)`.

## References

* L. H. Loomis and H. Whitney, *An inequality related to the isoperimetric inequality*,
  Bull. Amer. Math. Soc. 55 (1949).
-/

open Finset

namespace LoomisWhitney

/-- **Cauchy–Schwarz without square roots.** If `s_z² ≤ P a_z b_z` for every `z`, then
`(∑ s_z)² ≤ P (∑ a_z)(∑ b_z)`. -/
theorem sq_sum_le {ζ : Type*} (T : Finset ζ) (s a b : ζ → ℕ) (P : ℕ)
    (h : ∀ z ∈ T, s z ^ 2 ≤ P * (a z * b z)) :
    (∑ z ∈ T, s z) ^ 2 ≤ P * (∑ z ∈ T, a z) * (∑ z ∈ T, b z) := by
  have hpair : ∀ z ∈ T, ∀ w ∈ T, 2 * (s z * s w) ≤ P * (a z * b w + a w * b z) := by
    intro z hz w hw
    refine (Nat.pow_le_pow_iff_left two_ne_zero).mp ?_
    calc (2 * (s z * s w)) ^ 2 = 4 * (s z ^ 2 * s w ^ 2) := by ring
      _ ≤ 4 * ((P * (a z * b z)) * (P * (a w * b w))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (h z hz) (h w hw))
      _ = P ^ 2 * (4 * (a z * b w) * (a w * b z)) := by ring
      _ ≤ P ^ 2 * (a z * b w + a w * b z) ^ 2 :=
          Nat.mul_le_mul_left _ (four_mul_le_sq_add _ _)
      _ = (P * (a z * b w + a w * b z)) ^ 2 := by ring
  have h2 : 2 * (∑ z ∈ T, s z) ^ 2 ≤ 2 * (P * (∑ z ∈ T, a z) * (∑ z ∈ T, b z)) := by
    calc 2 * (∑ z ∈ T, s z) ^ 2 = ∑ z ∈ T, ∑ w ∈ T, 2 * (s z * s w) := by
          rw [sq, sum_mul_sum, mul_sum]; simp_rw [mul_sum]
      _ ≤ ∑ z ∈ T, ∑ w ∈ T, P * (a z * b w + a w * b z) :=
          sum_le_sum fun z hz => sum_le_sum fun w hw => hpair z hz w hw
      _ = 2 * (P * (∑ z ∈ T, a z) * (∑ z ∈ T, b z)) := by
          simp_rw [mul_add, sum_add_distrib, ← mul_sum, ← sum_mul]
          rw [← mul_sum]
          ring
  omega

variable {X Y Z : Type*} [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

/-- **The discrete Loomis–Whitney inequality.** -/
theorem card_sq_le (S : Finset (X × Y × Z)) :
    #S ^ 2 ≤ #(S.image fun p => (p.1, p.2.1)) * #(S.image fun p => (p.1, p.2.2)) *
      #(S.image fun p => (p.2.1, p.2.2)) := by
  set Pxy := S.image fun p => (p.1, p.2.1)
  set Pxz := S.image fun p => (p.1, p.2.2)
  set Pyz := S.image fun p => (p.2.1, p.2.2)
  set Zs := S.image fun p => p.2.2
  set s : Z → ℕ := fun z => #(S.filter fun p => p.2.2 = z)
  set a : Z → ℕ := fun z => #(Pxz.filter fun q => q.2 = z)
  set b : Z → ℕ := fun z => #(Pyz.filter fun q => q.2 = z)
  have hS : #S = ∑ z ∈ Zs, s z :=
    card_eq_sum_card_fiberwise fun p hp => mem_image_of_mem _ hp
  have ha : #Pxz = ∑ z ∈ Zs, a z := card_eq_sum_card_fiberwise fun q hq => by
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    exact mem_image_of_mem _ hp
  have hb : #Pyz = ∑ z ∈ Zs, b z := card_eq_sum_card_fiberwise fun q hq => by
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    exact mem_image_of_mem _ hp
  have hslice : ∀ z ∈ Zs, s z ^ 2 ≤ #Pxy * (a z * b z) := by
    intro z _
    have h1 : s z ≤ #Pxy := by
      refine card_le_card_of_injOn (fun p => (p.1, p.2.1)) (fun p hp => ?_) ?_
      · exact mem_image_of_mem _ (mem_filter.mp hp).1
      · intro p hp q hq hpq
        have hpz := (mem_filter.mp hp).2
        have hqz := (mem_filter.mp hq).2
        simp only [Prod.mk.injEq] at hpq
        exact Prod.ext hpq.1 (Prod.ext hpq.2 (hpz.trans hqz.symm))
    have h2 : s z ≤ a z * b z := by
      calc s z ≤ #((Pxz.filter fun q => q.2 = z).image Prod.fst ×ˢ
            (Pyz.filter fun q => q.2 = z).image Prod.fst) := by
            refine card_le_card_of_injOn (fun p => (p.1, p.2.1)) (fun p hp => ?_) ?_
            · obtain ⟨hpS, hpz⟩ := mem_filter.mp hp
              refine mem_product.mpr ⟨mem_image.mpr ⟨(p.1, p.2.2), ?_, rfl⟩,
                mem_image.mpr ⟨(p.2.1, p.2.2), ?_, rfl⟩⟩
              · exact mem_filter.mpr ⟨mem_image_of_mem _ hpS, hpz⟩
              · exact mem_filter.mpr ⟨mem_image_of_mem _ hpS, hpz⟩
            · intro p hp q hq hpq
              have hpz := (mem_filter.mp hp).2
              have hqz := (mem_filter.mp hq).2
              simp only [Prod.mk.injEq] at hpq
              exact Prod.ext hpq.1 (Prod.ext hpq.2 (hpz.trans hqz.symm))
        _ ≤ a z * b z := by
            rw [card_product]; exact Nat.mul_le_mul card_image_le card_image_le
    calc s z ^ 2 = s z * s z := sq _
      _ ≤ #Pxy * (a z * b z) := Nat.mul_le_mul h1 h2
  rw [hS, ha, hb]
  exact sq_sum_le Zs s a b #Pxy hslice

end LoomisWhitney
