/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.ZMod.Basic
import FTQCLean.Classical.Designs.Combinatorial
import Mathlib.Tactic.LinearCombination

/-!
# Bose's construction of Steiner triple systems

A Steiner triple system on `v` points is a `2`-`(v, 3, 1)` design; it can only exist for
`v ≡ 1, 3 (mod 6)` (`Designs.steiner_triple`). **Bose's construction** realises every
`v = 3 m` with `m` odd, i.e. every `v ≡ 3 (mod 6)`.

Take the points `ℤ/m × ℤ/3` and the idempotent commutative quasigroup `x ∘ y = (x + y) / 2` on
`ℤ/m` (division by `2` makes sense as `m` is odd). The triples are

* `{(x, 0), (x, 1), (x, 2)}` for `x ∈ ℤ/m` (`Bose.vert`), and
* `{(x, i), (y, i), (x ∘ y, i + 1)}` for `x ≠ y` and `i ∈ ℤ/3` (`Bose.tri`).

**Theorem** (`Bose.isDesign`). These form a Steiner triple system. Two points `(x, i), (y, j)`
lie in a common triple: in a `vert` if `x = y`; in `tri i x y` if `i = j`; in
`tri i x (2 y - x)` if `j = i + 1`, as `x ∘ (2 y - x) = y`. There are
`m + 3 · m (m - 1) / 2 = v (v - 1) / 6` triples, so by counting every pair lies in exactly one
(`Designs.isDesign_of_cover`).

**Corollary** (`Bose.exists_steiner`). A Steiner triple system on `v` points exists for every
`v ≡ 3 (mod 6)`.

## References

* R. C. Bose, *On the construction of balanced incomplete block designs*, Ann. Eugenics 9 (1939).
* C. C. Lindner and C. A. Rodger, *Design Theory*, 2nd ed., CRC Press (2008), §1.2.
-/

open Finset

namespace Bose

variable (m : ℕ) [NeZero m]

/-- The vertical triple `{(x, 0), (x, 1), (x, 2)}`. -/
def vert (x : ZMod m) : Finset (ZMod m × ZMod 3) := {(x, 0), (x, 1), (x, 2)}

/-- The triple `{(x, i), (y, i), (h (x + y), i + 1)}`; with `h = 1/2` this is
`{(x, i), (y, i), (x ∘ y, i + 1)}`. -/
def tri (h : ZMod m) (i : ZMod 3) (x y : ZMod m) : Finset (ZMod m × ZMod 3) :=
  {(x, i), (y, i), (h * (x + y), i + 1)}

/-- Bose's triples. -/
def blocks (h : ZMod m) : Finset (Finset (ZMod m × ZMod 3)) :=
  univ.image (vert m) ∪
    (univ.filter fun p : ZMod 3 × ZMod m × ZMod m => p.2.1.val < p.2.2.val).image
      fun p => tri m h p.1 p.2.1 p.2.2

variable {m}

omit [NeZero m] in
theorem tri_comm (h : ZMod m) (i : ZMod 3) (x y : ZMod m) : tri m h i x y = tri m h i y x := by
  rw [tri, tri, insert_comm, add_comm x y]

theorem tri_mem (h : ZMod m) (i : ZMod 3) {x y : ZMod m} (hxy : x ≠ y) :
    tri m h i x y ∈ blocks m h := by
  rcases lt_trichotomy x.val y.val with hlt | heq | hgt
  · exact mem_union_right _ (mem_image.2 ⟨(i, x, y), by simp [hlt], rfl⟩)
  · exact absurd (ZMod.val_injective m heq) hxy
  · rw [tri_comm]
    exact mem_union_right _ (mem_image.2 ⟨(i, y, x), by simp [hgt], rfl⟩)

theorem levels : ∀ i j : ZMod 3, i ≠ j → j = i + 1 ∨ i = j + 1 := by decide

theorem level_ne : ∀ i : ZMod 3, i ≠ i + 1 := by decide

theorem level_cases : ∀ l : ZMod 3, l = 0 ∨ l = 1 ∨ l = 2 := by decide

/-- `2 · |{x < y}| + m = m²`. -/
theorem two_mul_card_lt :
    2 * #(univ.filter fun p : ZMod m × ZMod m => p.1.val < p.2.val) + m = m * m := by
  set L := univ.filter fun p : ZMod m × ZMod m => p.1.val < p.2.val with hL
  have hG : #((univ.filter fun p : ZMod m × ZMod m => ¬ p.1.val < p.2.val).filter
      fun p => p.2.val < p.1.val) = #L := by
    refine card_nbij' Prod.swap Prod.swap (fun p hp => ?_) (fun p hp => ?_) (fun _ _ => rfl)
      (fun _ _ => rfl)
    · simp only [mem_coe, mem_filter, mem_univ, true_and, L, Prod.fst_swap,
        Prod.snd_swap] at hp ⊢
      exact hp.2
    · simp only [mem_coe, mem_filter, mem_univ, true_and, L, Prod.fst_swap,
        Prod.snd_swap] at hp ⊢
      exact ⟨by omega, hp⟩
  have hE : #((univ.filter fun p : ZMod m × ZMod m => ¬ p.1.val < p.2.val).filter
      fun p => ¬ p.2.val < p.1.val) = m := by
    calc _ = #(univ : Finset (ZMod m)) := by
          refine card_nbij' Prod.fst (fun x => (x, x)) (fun _ _ => by simp) (fun _ _ => by simp)
            (fun p hp => ?_) (fun _ _ => rfl)
          simp only [mem_coe, mem_filter, mem_univ, true_and] at hp
          exact Prod.ext rfl (ZMod.val_injective m (show p.1.val = p.2.val by omega))
      _ = m := by rw [card_univ, ZMod.card]
  have h1 := card_filter_add_card_filter_not (s := (univ : Finset (ZMod m × ZMod m)))
    fun p => p.1.val < p.2.val
  have h2 := card_filter_add_card_filter_not
    (s := univ.filter fun p : ZMod m × ZMod m => ¬ p.1.val < p.2.val) fun p => p.2.val < p.1.val
  rw [hG, hE] at h2
  rw [← h2, card_univ, Fintype.card_prod, ZMod.card, ← hL] at h1
  omega

/-- **Bose's construction is a Steiner triple system** on `3 m` points, for `2 h = 1`. -/
theorem isDesign {h : ZMod m} (h2 : 2 * h = 1) : Designs.IsDesign 2 3 1 (blocks m h) := by
  have hcancel : ∀ a : ZMod m, 2 * a = 0 → a = 0 := fun a ha => by
    rw [← one_mul a, ← h2, mul_comm 2 h, mul_assoc, ha, mul_zero]
  have hhalf : ∀ y : ZMod m, h * (2 * y) = y := fun y => by
    rw [← mul_assoc, mul_comm h 2, h2, one_mul]
  refine Designs.isDesign_of_cover (fun b hb => ?_) (fun T hT => ?_) ?_
  · -- every block has three points
    simp only [blocks, mem_union, mem_image, mem_univ, true_and, mem_filter] at hb
    rcases hb with ⟨x, rfl⟩ | ⟨⟨i, x, y⟩, hxy, rfl⟩
    · refine card_eq_three.2 ⟨_, _, _, ?_, ?_, ?_, rfl⟩ <;>
        simp only [ne_eq, Prod.mk.injEq, true_and] <;> decide
    · have hne : x ≠ y := fun e => by simp [e] at hxy
      refine card_eq_three.2 ⟨_, _, _, ?_, ?_, ?_, rfl⟩
      · simp [Prod.ext_iff, hne]
      · simp [Prod.ext_iff, level_ne i]
      · simp [Prod.ext_iff, level_ne i]
  · -- every pair is covered
    obtain ⟨P, Q, hPQ, rfl⟩ := card_eq_two.1 hT
    obtain ⟨x, i⟩ := P
    obtain ⟨y, j⟩ := Q
    by_cases hxy : x = y
    · subst hxy
      refine ⟨vert m x, mem_union_left _ (mem_image.2 ⟨x, mem_univ _, rfl⟩), ?_⟩
      rw [insert_subset_iff, singleton_subset_iff]
      constructor <;> simp only [vert, mem_insert, mem_singleton, Prod.mk.injEq, true_and] <;>
        exact level_cases _
    by_cases hij : i = j
    · subst hij
      refine ⟨tri m h i x y, tri_mem h i hxy, ?_⟩
      rw [insert_subset_iff, singleton_subset_iff]
      simp [tri]
    have hw : ∀ a b : ZMod m, a ≠ b → 2 * b - a ≠ a := fun a b hab e => hab (by
      have : 2 * (b - a) = 0 := by linear_combination e
      exact (sub_eq_zero.1 (hcancel _ this)).symm)
    rcases levels i j hij with rfl | rfl
    · refine ⟨tri m h i x (2 * y - x), tri_mem h i (hw x y hxy).symm, ?_⟩
      rw [insert_subset_iff, singleton_subset_iff]
      refine ⟨by simp [tri], ?_⟩
      simp [tri, hhalf]
    · refine ⟨tri m h j y (2 * x - y), tri_mem h j (hw y x (Ne.symm hxy)).symm, ?_⟩
      rw [insert_subset_iff, singleton_subset_iff]
      exact ⟨by simp [tri, hhalf], by simp [tri]⟩
  · -- the number of blocks
    set D := #(univ.filter fun p : ZMod m × ZMod m => p.1.val < p.2.val)
    have hD := two_mul_card_lt (m := m)
    have hdom : #(univ.filter fun p : ZMod 3 × ZMod m × ZMod m => p.2.1.val < p.2.2.val) =
        3 * D := by
      rw [show (univ.filter fun p : ZMod 3 × ZMod m × ZMod m => p.2.1.val < p.2.2.val) =
        univ ×ˢ univ.filter fun p : ZMod m × ZMod m => p.1.val < p.2.val by ext; simp,
        card_product, card_univ, ZMod.card]
    have hB : #(blocks m h) ≤ m + 3 * D := by
      refine (card_union_le _ _).trans (add_le_add ?_ ?_)
      · exact card_image_le.trans (by rw [card_univ, ZMod.card])
      · exact card_image_le.trans hdom.le
    have hc : (3 * m).choose 2 * 2 = 3 * m * (3 * m - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.div_mul_cancel (Nat.even_mul_pred_self _).two_dvd
    rw [Fintype.card_prod, ZMod.card, ZMod.card, mul_comm m 3]
    have h3 : (3 : ℕ).choose 2 = 3 := rfl
    rw [h3]
    have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.2 (NeZero.ne m)
    have : #(blocks m h) * 3 * 2 ≤ (3 * m).choose 2 * 2 := by
      rw [hc]
      have e : 3 * m * (3 * m - 1) = 6 * m + 9 * (2 * D) := by
        rw [show 2 * D = m * m - m by omega]
        zify [hm, Nat.le_mul_self m, show 1 ≤ 3 * m by omega]
        ring
      rw [e]
      nlinarith
    omega

/-- **Steiner triple systems exist for every `v ≡ 3 (mod 6)`** (Bose). -/
theorem exists_steiner {v : ℕ} (hv : v % 6 = 3) :
    ∃ (X : Type) (_ : Fintype X) (_ : DecidableEq X) (B : Finset (Finset X)),
      Fintype.card X = v ∧ Designs.IsDesign 2 3 1 B := by
  obtain ⟨n, rfl⟩ : ∃ n, v = 3 * (2 * n + 1) := ⟨v / 6, by omega⟩
  have hodd : Odd (2 * n + 1) := ⟨n, rfl⟩
  have h2 : (2 : ZMod (2 * n + 1)) * (2 : ZMod (2 * n + 1))⁻¹ = 1 := by
    have := ZMod.coe_mul_inv_eq_one 2 (Nat.coprime_two_left.2 hodd) (n := 2 * n + 1)
    simpa using this
  refine ⟨ZMod (2 * n + 1) × ZMod 3, inferInstance, inferInstance, blocks _ _, ?_, isDesign h2⟩
  rw [Fintype.card_prod, ZMod.card, ZMod.card, mul_comm]

end Bose
