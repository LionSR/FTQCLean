/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Bitwise


/-!
# The Ramsey number `R(3, 3, 3) = 17`

**Theorem** (`Ramsey333.ramsey333`; Greenwood and Gleason 1955).

* Every colouring `c : V → V → Fin 3` of the (ordered) pairs of a set of at least `17` points has a
  monochromatic triangle (`Ramsey333.hasMonoTri`). A vertex `v` has `16 > 3 · 5` neighbours, so
  six of them, `N`, see `v` in one colour `c₀`. An edge of colour `c₀` inside `N` closes a
  triangle with `v`; otherwise `N` is `2`-coloured and `R(3, 3) ≤ 6` applies
  (`Ramsey333.hasMonoTri_of_avoid`, the same pigeonhole argument once more).
* The colouring of `K₁₆` that colours `{x, y}` by the coset of `x - y` modulo the cubes in
  `GF(16)^×` (a subgroup of index `3`) has no monochromatic triangle
  (`Ramsey333.not_hasMonoTri_col`): each class is sum-free. Elements of
  `GF(16) = 𝔽₂[t]/(t⁴ + t + 1)` are written as `4`-bit numbers, so subtraction is `xor`, and the
  check is done by `decide`.

## References

* R. E. Greenwood and A. M. Gleason, *Combinatorial relations and chromatic graphs*, Canad. J.
  Math. 7 (1955).
-/

open Finset

namespace Ramsey333

/-- The cubic-residue class of a nonzero element of `GF(16) = 𝔽₂[t]/(t⁴ + t + 1)`, elements
written as `4`-bit numbers. -/
def cls : Fin 16 → Fin 3 := ![0, 0, 1, 1, 2, 2, 2, 1, 0, 2, 0, 1, 0, 1, 2, 0]

/-- The Greenwood–Gleason colouring of `K₁₆`: colour `{x, y}` by the class of `x + y`. -/
def col (x y : Fin 16) : Fin 3 := cls ⟨x.val ^^^ y.val, Nat.xor_lt_two_pow (n := 4) x.isLt y.isLt⟩

theorem no_mono : ∀ x y z : Fin 16, x ≠ y → y ≠ z → x ≠ z →
    ¬ (col x y = col y z ∧ col y z = col x z) := by
  decide

theorem col_symm : ∀ x y : Fin 16, col x y = col y x := by decide

variable {V : Type*}

/-- `c` has a monochromatic triangle. -/
def HasMonoTri (c : V → V → Fin 3) : Prop :=
  ∃ x y z, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ c x y = c y z ∧ c y z = c x z

theorem third : ∀ a b c₀ c₁ : Fin 3, c₁ ≠ c₀ → a ≠ c₀ → a ≠ c₁ → b ≠ c₀ → b ≠ c₁ → a = b := by
  decide

/-- `R(3, 3) ≤ 6`, inside a set avoiding one colour. -/
theorem hasMonoTri_of_avoid {c : V → V → Fin 3} {S : Finset V} (hS : 6 ≤ #S) {c₀ : Fin 3}
    (hS0 : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c x y ≠ c₀) : HasMonoTri c := by
  classical
  obtain ⟨v, hv⟩ : S.Nonempty := card_pos.1 (by omega)
  have hT : #(univ.erase c₀) * 2 < #(S.erase v) := by
    rw [card_erase_of_mem (mem_univ _), card_erase_of_mem hv, card_univ, Fintype.card_fin]
    omega
  obtain ⟨c₁, hc₁, hN⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := fun y => c v y) (fun y hy => mem_erase.2 ⟨hS0 v hv y (mem_of_mem_erase hy)
      (Ne.symm (ne_of_mem_erase hy)), mem_univ _⟩) hT
  have hc₁0 : c₁ ≠ c₀ := ne_of_mem_erase hc₁
  obtain ⟨a, ha, b, hb, d, hd, hab, had, hbd⟩ := two_lt_card.1 hN
  simp only [mem_filter, mem_erase] at ha hb hd
  obtain ⟨⟨hav, haS⟩, hva⟩ := ha
  obtain ⟨⟨hbv, hbS⟩, hvb⟩ := hb
  obtain ⟨⟨hdv, hdS⟩, hvd⟩ := hd
  by_cases h1 : c a b = c₁
  · exact ⟨v, a, b, Ne.symm hav, hab, Ne.symm hbv, by rw [hva, h1], by rw [h1, hvb]⟩
  by_cases h2 : c a d = c₁
  · exact ⟨v, a, d, Ne.symm hav, had, Ne.symm hdv, by rw [hva, h2], by rw [h2, hvd]⟩
  by_cases h3 : c b d = c₁
  · exact ⟨v, b, d, Ne.symm hbv, hbd, Ne.symm hdv, by rw [hvb, h3], by rw [h3, hvd]⟩
  have e1 := third (c a b) (c b d) c₀ c₁ hc₁0 (hS0 a haS b hbS hab) h1 (hS0 b hbS d hdS hbd) h3
  have e2 := third (c b d) (c a d) c₀ c₁ hc₁0 (hS0 b hbS d hdS hbd) h3 (hS0 a haS d hdS had) h2
  exact ⟨a, b, d, hab, hbd, had, e1, e2⟩

/-- **`R(3, 3, 3) ≤ 17`.** Every `3`-colouring of the edges of `K₁₇` has a monochromatic
triangle. -/
theorem hasMonoTri [Fintype V] (hV : 17 ≤ Fintype.card V) (c : V → V → Fin 3) :
    HasMonoTri c := by
  classical
  obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have hT : #(univ : Finset (Fin 3)) * 5 < #(univ.erase v) := by
    rw [card_erase_of_mem (mem_univ _), card_univ, card_univ, Fintype.card_fin]
    omega
  obtain ⟨c₀, -, hN⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := fun y => c v y) (fun y _ => mem_univ _) hT
  set N := (univ.erase v).filter fun y => c v y = c₀
  by_cases h : ∃ a ∈ N, ∃ b ∈ N, a ≠ b ∧ c a b = c₀
  · obtain ⟨a, ha, b, hb, hab, habc⟩ := h
    simp only [N, mem_filter, mem_erase] at ha hb
    exact ⟨v, a, b, Ne.symm ha.1.1, hab, Ne.symm hb.1.1, by rw [ha.2, habc],
      by rw [habc, hb.2]⟩
  · push Not at h
    exact hasMonoTri_of_avoid (S := N) (by omega) h

/-- **`R(3, 3, 3) > 16`** (Greenwood and Gleason). The colouring of `K₁₆` by cubic-residue classes
of differences in `GF(16)` has no monochromatic triangle. -/
theorem not_hasMonoTri_col : ¬ HasMonoTri col := by
  rintro ⟨x, y, z, hxy, hyz, hxz, h1, h2⟩
  exact no_mono x y z hxy hyz hxz ⟨h1, h2⟩

/-- **`R(3, 3, 3) = 17`.** -/
theorem ramsey333 :
    (∀ (V : Type) [Fintype V], 17 ≤ Fintype.card V →
      ∀ c : V → V → Fin 3, HasMonoTri c) ∧
    ∃ c : Fin 16 → Fin 16 → Fin 3, (∀ x y, c x y = c y x) ∧ ¬ HasMonoTri c :=
  ⟨fun _ _ hV c => hasMonoTri hV c, col, col_symm, not_hasMonoTri_col⟩

end Ramsey333
