/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.Packets.PackedColumns

/-!
# Representatives of the binary syndrome triples

Use four-letter words with a prescribed first nonzero letter.
The three rotations of each word cover precisely the nonzero
binary columns on twice as many coordinates. Fixing the orientation
of the pivot will control the load in an eight-site expansion.
-/

open Finset Function QuaternaryTail

namespace Symp.Checks.Pivot

variable {s : ℕ}

/-- The first nonzero pair is `(0,1)`. -/
def words (s : ℕ) : Finset (Fin s → Letter) :=
  univ.filter fun x => ∃ j, x j = (0, 1) ∧ ∀ i < j, x i = 0

abbrev Word (s : ℕ) := ↥(words s)

theorem pivot (x : Word s) : ∃ j, x.val j = (0, 1) ∧ ∀ i < j, x.val i = 0 :=
  (mem_filter.mp x.property).2

/-- The three cyclic rotations written on a binary pair. -/
def turn (k : Fin 3) (u : Letter) : Letter :=
  let v := triple (Packed.xBit u) (Packed.zBit u) k
  (v false, v true)

theorem turn_zero : ∀ k, turn k 0 = 0 := by decide +kernel

theorem turn_zero_iff : ∀ k u, turn k u = 0 ↔ u = 0 := by decide +kernel

theorem turn_inj (k : Fin 3) : Injective (turn k) := by
  revert k
  change ∀ k, ∀ u v, turn k u = turn k v → u = v
  decide +kernel

theorem turn_pivot : ∀ k l, turn k (0, 1) = turn l (0, 1) → k = l := by decide +kernel

theorem turn_exists : ∀ u : Letter, u ≠ 0 → ∃ k, turn k (0, 1) = u := by decide +kernel

def rotate (p : Word s × Fin 3) : Fin s → Letter :=
  fun j => turn p.2 (p.1.val j)

theorem rotate_ne (p : Word s × Fin 3) : rotate p ≠ 0 := by
  obtain ⟨i, hi, _⟩ := pivot p.1
  intro h
  have he := (turn_zero_iff p.2 _).mp (show turn p.2 (p.1.val i) = 0 from congrFun h i)
  simp [hi] at he

theorem rotate_inj : Injective (rotate (s := s)) := by
  rintro ⟨x, k⟩ ⟨y, l⟩ hh
  have he (j : Fin s) : turn k (x.val j) = turn l (y.val j) := congrFun hh j
  obtain ⟨i, hi, hi'⟩ := pivot x
  obtain ⟨j, hj, hj'⟩ := pivot y
  have hij : i = j := by
    rcases lt_trichotomy i j with hl | he | hl
    · have := he i
      rw [hj' _ hl, turn_zero, turn_zero_iff, hi] at this
      simp at this
    · exact he
    have := (he j).symm
    rw [hi' _ hl, turn_zero, turn_zero_iff, hj] at this
    simp at this
  subst j
  have hkl := he i
  rw [hi, hj] at hkl
  have := turn_pivot _ _ hkl
  subst l
  exact Prod.ext (Subtype.ext (funext fun j => turn_inj k (he j))) rfl

theorem rotate_range {y : Fin s → Letter} (hy : y ≠ 0) : ∃ p, rotate p = y := by
  let S := univ.filter fun j => y j ≠ 0
  have hs : S.Nonempty := by
    by_contra hh
    exact hy (funext fun j => by
      by_contra hj
      exact hh ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩)
  let j := S.min' hs
  obtain ⟨k, hk⟩ := turn_exists _ (mem_filter.mp (S.min'_mem hs)).2
  have ht := (Finite.injective_iff_surjective.mp (turn_inj k))
  choose x hx using (show ∀ i, ∃ u, turn k u = y i from fun i => ht (y i))
  have hw : x ∈ words s := by
    refine mem_filter.mpr ⟨mem_univ _, j, turn_inj _ ((hx j).trans hk.symm), ?_⟩
    intro i hi
    apply (turn_zero_iff k _).mp
    rw [hx]
    exact by_contra fun h => hi.not_ge (S.min'_le _ (mem_filter.mpr ⟨mem_univ _, h⟩))
  exact ⟨(⟨x, hw⟩, k), funext hx⟩

theorem count (s : ℕ) : 3 * Fintype.card (Word s) + 1 = 4 ^ s := by
  have he : (univ.image (rotate (s := s))) = univ.erase 0 := by
    ext y
    exact ⟨fun hy => by
      obtain ⟨p, _, rfl⟩ := mem_image.mp hy
      exact mem_erase.mpr ⟨rotate_ne _, mem_univ _⟩, fun hy => by
      obtain ⟨p, rfl⟩ := rotate_range (mem_erase.mp hy).1
      exact mem_image_of_mem _ (mem_univ _)⟩
  have hh := congrArg card he
  rw [card_image_of_injective _ rotate_inj, card_univ, Fintype.card_prod, Fintype.card_fin,
    card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_prod, ZMod.card] at hh
  have : 0 < 4 ^ s := by positivity
  change Fintype.card (Word s) * 3 = 4 ^ s - 1 at hh
  omega

end Symp.Checks.Pivot
