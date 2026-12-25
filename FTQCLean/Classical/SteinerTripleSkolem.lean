/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.SteinerTriple

/-!
# Skolem's construction and Kirkman's theorem

**Skolem's construction** gives a Steiner triple system on `v = 6 n + 1` points. Take the points
`ℤ/2n × ℤ/3` and a point `∞`, and the commutative quasigroup `x ∘ y = σ(x + y)` on `ℤ/2n`, where
`σ(2k) = k` and `σ(2k + 1) = k + n` (`Skolem.σ`). It is **half-idempotent**: `x ∘ x = x mod n`.
The triples are

* `{(x, 0), (x, 1), (x, 2)}` for `x < n` (`Skolem.t1`);
* `{∞, (x + n, i), (x, i + 1)}` for `x < n` (`Skolem.t2`);
* `{(x, i), (y, i), (x ∘ y, i + 1)}` for `x ≠ y` (`Skolem.t3`).

**Theorem** (`Skolem.isDesign`). These form a Steiner triple system. Two points `(x, i)` and
`(y, i + 1)` lie in `t3 i x w` for the solution `w` of `x ∘ w = y`, unless `w = x`; then
`y = x ∘ x = x - n` and they lie in `t2 y i`. There are `n + 3 n + 3 n (2 n - 1) = v (v - 1) / 6`
triples, so every pair is covered once (`Designs.isDesign_of_cover`).

**Kirkman's theorem** (`Skolem.exists_steiner_iff`). For `v ≥ 1`, a Steiner triple system on `v`
points exists if and only if `v ≡ 1` or `3 (mod 6)`: necessity is `Designs.steiner_triple`, and
sufficiency is Skolem's construction together with Bose's (`Bose.exists_steiner`).

## References

* T. Skolem, *Some remarks on the triple systems of Steiner*, Math. Scand. 6 (1958).
* T. P. Kirkman, *On a problem in combinations*, Cambridge Dublin Math. J. 2 (1847).
* C. C. Lindner and C. A. Rodger, *Design Theory*, 2nd ed., CRC Press (2008), §1.3.
-/

open Finset

namespace Skolem

variable {n : ℕ} [NeZero n]

instance : NeZero (2 * n) := ⟨by have := NeZero.ne n; omega⟩

/-- The relabelling `σ(2k) = k`, `σ(2k + 1) = k + n` of `ℤ/2n`. -/
def σ (e : ZMod (2 * n)) : ZMod (2 * n) := ((e.val / 2 + e.val % 2 * n : ℕ) : ZMod (2 * n))

theorem val_σ (e : ZMod (2 * n)) : (σ e).val = e.val / 2 + e.val % 2 * n := by
  have := e.val_lt
  rw [σ, ZMod.val_cast_of_lt]
  rcases Nat.mod_two_eq_zero_or_one e.val with h | h <;> rw [h] <;> omega

theorem σ_injective : Function.Injective (σ (n := n)) := by
  intro a b hab
  have h := congrArg ZMod.val hab
  rw [val_σ, val_σ] at h
  have ha := a.val_lt
  have hb := b.val_lt
  apply ZMod.val_injective
  rcases Nat.mod_two_eq_zero_or_one a.val with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one b.val with h2 | h2 <;> rw [h1, h2] at h <;> omega

theorem σ_surjective : Function.Surjective (σ (n := n)) :=
  (Finite.injective_iff_bijective.1 σ_injective).2

theorem σ_add_self_of_lt {x : ZMod (2 * n)} (hx : x.val < n) : σ (x + x) = x := by
  apply ZMod.val_injective
  rw [val_σ, ZMod.val_add, Nat.mod_eq_of_lt (by omega),
    show (x.val + x.val) % 2 = 0 by omega, zero_mul, add_zero]
  omega

theorem val_σ_add_self_of_le {x : ZMod (2 * n)} (hx : n ≤ x.val) :
    (σ (x + x)).val = x.val - n := by
  have := x.val_lt
  rw [val_σ, ZMod.val_add, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
    show (x.val + x.val - 2 * n) % 2 = 0 by omega, zero_mul, add_zero]
  omega

variable (n)

/-- The vertical triple `{(x, 0), (x, 1), (x, 2)}`. -/
def t1 (x : ZMod (2 * n)) : Finset (Option (ZMod (2 * n) × ZMod 3)) :=
  {some (x, 0), some (x, 1), some (x, 2)}

/-- The triple `{∞, (x + n, i), (x, i + 1)}`. -/
def t2 (x : ZMod (2 * n)) (i : ZMod 3) : Finset (Option (ZMod (2 * n) × ZMod 3)) :=
  {none, some (x + (n : ZMod (2 * n)), i), some (x, i + 1)}

/-- The triple `{(x, i), (y, i), (x ∘ y, i + 1)}`. -/
def t3 (i : ZMod 3) (x y : ZMod (2 * n)) : Finset (Option (ZMod (2 * n) × ZMod 3)) :=
  {some (x, i), some (y, i), some (σ (x + y), i + 1)}

/-- Skolem's triples. -/
def blocks : Finset (Finset (Option (ZMod (2 * n) × ZMod 3))) :=
  (univ.filter fun x : ZMod (2 * n) => x.val < n).image (t1 n) ∪
    (univ.filter fun p : ZMod 3 × ZMod (2 * n) => p.2.val < n).image (fun p => t2 n p.2 p.1) ∪
    (univ.filter fun p : ZMod 3 × ZMod (2 * n) × ZMod (2 * n) => p.2.1.val < p.2.2.val).image
      fun p => t3 n p.1 p.2.1 p.2.2

variable {n}

omit [NeZero n] in
theorem t3_comm (i : ZMod 3) (x y : ZMod (2 * n)) : t3 n i x y = t3 n i y x := by
  rw [t3, t3, insert_comm, add_comm x y]

theorem t1_mem {x : ZMod (2 * n)} (hx : x.val < n) : t1 n x ∈ blocks n :=
  mem_union_left _ (mem_union_left _ (mem_image.2 ⟨x, by simp [hx], rfl⟩))

theorem t2_mem {x : ZMod (2 * n)} (hx : x.val < n) (i : ZMod 3) : t2 n x i ∈ blocks n :=
  mem_union_left _ (mem_union_right _ (mem_image.2 ⟨(i, x), by simp [hx], rfl⟩))

theorem t3_mem (i : ZMod 3) {x y : ZMod (2 * n)} (hxy : x ≠ y) : t3 n i x y ∈ blocks n := by
  rcases lt_trichotomy x.val y.val with hlt | heq | hgt
  · exact mem_union_right _ (mem_image.2 ⟨(i, x, y), by simp [hlt], rfl⟩)
  · exact absurd (ZMod.val_injective _ heq) hxy
  · rw [t3_comm]
    exact mem_union_right _ (mem_image.2 ⟨(i, y, x), by simp [hgt], rfl⟩)

/-- `∞` and any point lie in a common triple. -/
theorem cover_inf (z : ZMod (2 * n)) (i : ZMod 3) :
    ∃ b ∈ blocks n, none ∈ b ∧ some (z, i) ∈ b := by
  by_cases hz : z.val < n
  · refine ⟨t2 n z (i - 1), t2_mem hz _, by simp [t2], ?_⟩
    simp [t2]
  · set x : ZMod (2 * n) := ((z.val - n : ℕ) : ZMod (2 * n))
    have hzl := z.val_lt
    have hx : x.val < n := by
      rw [ZMod.val_cast_of_lt (by omega)]
      omega
    have hxn : x + (n : ZMod (2 * n)) = z := by
      rw [← Nat.cast_add, Nat.sub_add_cancel (by omega), ZMod.natCast_zmod_val]
    refine ⟨t2 n x i, t2_mem hx i, by simp [t2], ?_⟩
    simp [t2, hxn]

/-- `(x, i)` and `(y, i + 1)` lie in a common triple, unless `x = y < n`. -/
theorem cover_up {x y : ZMod (2 * n)} (hxy : x = y → n ≤ x.val) (i : ZMod 3) :
    ∃ b ∈ blocks n, some (x, i) ∈ b ∧ some (y, i + 1) ∈ b := by
  obtain ⟨e, he⟩ := σ_surjective y
  set w := e - x
  have hw : σ (x + w) = y := by rw [show x + w = e by simp [w]]; exact he
  by_cases hwx : w = x
  · rw [hwx] at hw
    by_cases hx : x.val < n
    · rw [σ_add_self_of_lt hx] at hw
      exact absurd (hxy hw) (by omega)
    · have hyv : y.val = x.val - n := by rw [← hw, val_σ_add_self_of_le (by omega)]
      have hxl := x.val_lt
      have hyn : y + (n : ZMod (2 * n)) = x := by
        apply ZMod.val_injective
        rw [ZMod.val_add, hyv, ZMod.val_natCast, Nat.mod_eq_of_lt (show n < 2 * n by omega),
          Nat.mod_eq_of_lt (by omega)]
        omega
      refine ⟨t2 n y i, t2_mem (by omega) i, ?_, by simp [t2]⟩
      simp [t2, hyn]
  · refine ⟨t3 n i x w, t3_mem i (Ne.symm hwx), by simp [t3], ?_⟩
    simp [t3, hw]

theorem levels : ∀ i j : ZMod 3, i ≠ j → j = i + 1 ∨ i = j + 1 := by decide

theorem level_ne : ∀ i : ZMod 3, i ≠ i + 1 := by decide

theorem level_cases : ∀ l : ZMod 3, l = 0 ∨ l = 1 ∨ l = 2 := by decide

/-- Any two points lie in a common triple. -/
theorem cover_pair {x y : ZMod (2 * n)} {i j : ZMod 3} (hne : (x, i) ≠ (y, j)) :
    ∃ b ∈ blocks n, some (x, i) ∈ b ∧ some (y, j) ∈ b := by
  by_cases hxn : x = y ∧ x.val < n
  · obtain ⟨rfl, hx⟩ := hxn
    refine ⟨t1 n x, t1_mem hx, ?_, ?_⟩ <;>
      simp only [t1, mem_insert, mem_singleton, Option.some.injEq, Prod.mk.injEq, true_and] <;>
      exact level_cases _
  by_cases hij : i = j
  · subst hij
    have hxy : x ≠ y := fun h => hne (by rw [h])
    exact ⟨t3 n i x y, t3_mem i hxy, by simp [t3], by simp [t3]⟩
  rcases levels i j hij with rfl | rfl
  · exact cover_up (fun h => by by_contra h'; exact hxn ⟨h, by omega⟩) i
  · obtain ⟨b, hb, h1, h2⟩ := cover_up (x := y) (y := x)
      (fun h => by by_contra h'; exact hxn ⟨h.symm, by rw [← h]; omega⟩) j
    exact ⟨b, hb, h2, h1⟩

theorem card_filter_val_lt : #(univ.filter fun x : ZMod (2 * n) => x.val < n) = n := by
  calc _ = #(range n) := by
        refine card_nbij' (fun x => x.val) (fun k => (k : ZMod (2 * n))) (fun x hx => ?_)
          (fun k hk => ?_) (fun x _ => ZMod.natCast_zmod_val x) (fun k hk => ?_)
        · simpa using hx
        · simp only [mem_coe, mem_range] at hk
          simp [ZMod.val_cast_of_lt (show k < 2 * n by omega), hk]
        · simp only [mem_coe, mem_range] at hk
          exact ZMod.val_cast_of_lt (by omega)
    _ = n := card_range n

/-- **Skolem's construction is a Steiner triple system** on `6 n + 1` points. -/
theorem isDesign : Designs.IsDesign 2 3 1 (blocks n) := by
  refine Designs.isDesign_of_cover (fun b hb => ?_) (fun T hT => ?_) ?_
  · -- every block has three points
    simp only [blocks, mem_union, mem_image, mem_filter, mem_univ, true_and] at hb
    rcases hb with (⟨x, -, rfl⟩ | ⟨⟨i, x⟩, -, rfl⟩) | ⟨⟨i, x, y⟩, hxy, rfl⟩
    · refine card_eq_three.2 ⟨_, _, _, ?_, ?_, ?_, rfl⟩ <;>
        simp only [ne_eq, Option.some.injEq, Prod.mk.injEq, true_and] <;> decide
    · refine card_eq_three.2 ⟨_, _, _, by simp, by simp, ?_, rfl⟩
      simp [level_ne i]
    · have hne : x ≠ y := fun e => by simp [e] at hxy
      refine card_eq_three.2 ⟨_, _, _, ?_, ?_, ?_, rfl⟩
      · simp [hne]
      · simp [level_ne i]
      · simp [level_ne i]
  · -- every pair is covered
    obtain ⟨P, Q, hPQ, rfl⟩ := card_eq_two.1 hT
    simp only [insert_subset_iff, singleton_subset_iff]
    rcases P with _ | ⟨x, i⟩ <;> rcases Q with _ | ⟨y, j⟩
    · exact absurd rfl hPQ
    · exact cover_inf y j
    · obtain ⟨b, hb, h1, h2⟩ := cover_inf x i
      exact ⟨b, hb, h2, h1⟩
    · exact cover_pair fun h => hPQ (by rw [h])
  · -- the number of blocks
    set D := #(univ.filter fun p : ZMod (2 * n) × ZMod (2 * n) => p.1.val < p.2.val)
    have hD := Bose.two_mul_card_lt (m := 2 * n)
    have hdom2 : #(univ.filter fun p : ZMod 3 × ZMod (2 * n) => p.2.val < n) = 3 * n := by
      rw [show (univ.filter fun p : ZMod 3 × ZMod (2 * n) => p.2.val < n) =
        univ ×ˢ univ.filter fun x : ZMod (2 * n) => x.val < n by ext; simp,
        card_product, card_univ, ZMod.card, card_filter_val_lt]
    have hdom3 : #(univ.filter fun p : ZMod 3 × ZMod (2 * n) × ZMod (2 * n) =>
        p.2.1.val < p.2.2.val) = 3 * D := by
      rw [show (univ.filter fun p : ZMod 3 × ZMod (2 * n) × ZMod (2 * n) =>
        p.2.1.val < p.2.2.val) =
        univ ×ˢ univ.filter fun p : ZMod (2 * n) × ZMod (2 * n) => p.1.val < p.2.val by
          ext; simp,
        card_product, card_univ, ZMod.card]
    have hB : #(blocks n) ≤ n + 3 * n + 3 * D := by
      refine (card_union_le _ _).trans (add_le_add ((card_union_le _ _).trans
        (add_le_add ?_ ?_)) ?_)
      · exact card_image_le.trans card_filter_val_lt.le
      · exact card_image_le.trans hdom2.le
      · exact card_image_le.trans hdom3.le
    have hcard : Fintype.card (Option (ZMod (2 * n) × ZMod 3)) = 6 * n + 1 := by
      rw [Fintype.card_option, Fintype.card_prod, ZMod.card, ZMod.card]
      ring
    have hc : (6 * n + 1).choose 2 * 2 = (6 * n + 1) * (6 * n) := by
      rw [Nat.choose_two_right]
      exact Nat.div_mul_cancel (Nat.even_mul_pred_self _).two_dvd
    rw [hcard, show (3 : ℕ).choose 2 = 3 from rfl]
    have : #(blocks n) * 3 * 2 ≤ (6 * n + 1).choose 2 * 2 := by
      rw [hc]
      rw [show 2 * n * (2 * n) = 4 * n * n by ring] at hD
      have e : 2 * D = 4 * n * n - 2 * n := by omega
      have hn : 2 * n ≤ 4 * n * n := by nlinarith [Nat.one_le_iff_ne_zero.2 (NeZero.ne n)]
      have e' : (6 * n + 1) * (6 * n) = 6 * (4 * n) + 9 * (2 * D) := by
        rw [e]
        zify [hn]
        ring
      rw [e']
      nlinarith
    omega

/-- **Kirkman's theorem.** For `v ≥ 1`, a Steiner triple system on `v` points exists if and only
if `v ≡ 1` or `3 (mod 6)`. -/
theorem exists_steiner_iff {v : ℕ} (hv : 1 ≤ v) :
    (∃ (X : Type) (_ : Fintype X) (_ : DecidableEq X) (B : Finset (Finset X)),
      Fintype.card X = v ∧ Designs.IsDesign 2 3 1 B) ↔ v % 6 = 1 ∨ v % 6 = 3 := by
  constructor
  · rintro ⟨X, _, _, B, hX, hB⟩
    rw [← hX] at hv ⊢
    exact Designs.steiner_triple hB hv
  rintro (h1 | h3)
  · obtain ⟨m, rfl⟩ : ∃ m, v = 6 * m + 1 := ⟨v / 6, by omega⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · refine ⟨Unit, inferInstance, inferInstance, ∅, rfl, fun b hb => absurd hb (by simp),
        fun T hT => ?_⟩
      have := card_le_univ T
      simp only [Fintype.card_unit] at this
      omega
    · have : NeZero m := ⟨by omega⟩
      refine ⟨Option (ZMod (2 * m) × ZMod 3), inferInstance, inferInstance, blocks m, ?_,
        isDesign⟩
      rw [Fintype.card_option, Fintype.card_prod, ZMod.card, ZMod.card]
      ring
  · exact Bose.exists_steiner h3

end Skolem
