/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Designs.Combinatorial
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Data.ZMod.Defs

/-!
# Difference sets and symmetric designs

A **`(v, k, λ)` difference set** in a finite abelian group `G` of order `v` is a `k`-subset `D`
such that every nonzero `g ∈ G` arises as a difference `a - b` (`a, b ∈ D`) in exactly `λ` ways
(`DifferenceSet.IsDifferenceSet`).

* **Counting** (`DifferenceSet.IsDifferenceSet.card_mul`): `k (k - 1) = λ (v - 1)`. The `k²`
  ordered pairs of `D` split by their difference; difference `0` gives the `k` diagonal pairs.
* **Development** (`DifferenceSet.IsDifferenceSet.isDesign`). If `λ < k`, the `v` translates
  `D + g` are distinct and form a symmetric `2`-`(v, k, λ)` design: the translates through two
  points `x ≠ y` correspond, via `g ↦ (x - g, y - g)`, to the pairs of `D` with difference
  `x - y`.
* **Complements** (`DifferenceSet.IsDifferenceSet.compl`): `G \ D` is a
  `(v, v - k, v - 2k + λ)` difference set.
* **Paley difference sets** (`DifferenceSet.isDifferenceSet_squares`). In a finite field with
  `q ≡ 3 (mod 4)` elements the nonzero squares form a `(q, (q - 1)/2, (q - 3)/4)` difference
  set. The number of representations of `g` is invariant under `g ↦ s g` for squares `s` (scale
  the pair) and under `g ↦ -g` (swap the pair); since `-1` is not a square these two moves
  connect all nonzero `g`, and the counting identity fixes `λ`.
* **Small examples:** `{1, 2, 4} ⊆ ℤ/7` (the Fano plane, `DifferenceSet.fano`) and
  `{0, 1, 3, 9} ⊆ ℤ/13` (the projective plane of order `3`, `DifferenceSet.plane13`).

## References

* M. Hall, *Combinatorial Theory*, 2nd ed., Wiley (1986), Ch. 11.
* T. Beth, D. Jungnickel and H. Lenz, *Design Theory*, Cambridge (1999), Ch. VI.
-/

open Finset

namespace DifferenceSet

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- The ordered pairs of `D` with difference `g`. -/
def pairs (D : Finset G) (g : G) : Finset (G × G) := (D ×ˢ D).filter fun p => p.1 - p.2 = g

theorem mem_pairs {D : Finset G} {g : G} {p : G × G} :
    p ∈ pairs D g ↔ p.1 ∈ D ∧ p.2 ∈ D ∧ p.1 - p.2 = g := by
  simp [pairs, and_assoc]

/-- `D` is a difference set with parameter `λ`: each nonzero element is a difference of
elements of `D` in exactly `λ` ways. -/
def IsDifferenceSet (lam : ℕ) (D : Finset G) : Prop := ∀ g, g ≠ 0 → #(pairs D g) = lam

theorem card_pairs_zero (D : Finset G) : #(pairs D 0) = #D := by
  have : pairs D 0 = D.image fun a => (a, a) := by
    ext ⟨a, b⟩
    simp only [mem_pairs, sub_eq_zero, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨ha, -, rfl⟩
      exact ⟨a, ha, rfl, rfl⟩
    · rintro ⟨c, hc, rfl, rfl⟩
      exact ⟨hc, hc, rfl⟩
  rw [this, card_image_of_injective _ fun a b h => (Prod.mk.inj h).1]

theorem sum_card_pairs [Fintype G] (D : Finset G) : ∑ g, #(pairs D g) = #D * #D := by
  rw [← card_product]
  exact (card_eq_sum_card_fiberwise (f := fun p : G × G => p.1 - p.2) (t := univ)
    (fun _ _ => mem_coe.2 (mem_univ _))).symm

/-- **The counting identity** `k (k - 1) = λ (v - 1)`. -/
theorem IsDifferenceSet.card_mul [Fintype G] {lam : ℕ} {D : Finset G}
    (hD : IsDifferenceSet lam D) : #D * (#D - 1) = lam * (Fintype.card G - 1) := by
  have h := sum_card_pairs D
  rw [← add_sum_erase _ _ (mem_univ (0 : G)), card_pairs_zero,
    sum_congr rfl fun g hg => hD g (ne_of_mem_erase hg), sum_const, card_erase_of_mem
      (mem_univ _), card_univ, smul_eq_mul] at h
  rw [Nat.mul_sub, mul_one, mul_comm lam]
  omega

/-! ### Development: the translates form a symmetric design -/

/-- The translate `D + g`. -/
def translate (D : Finset G) (g : G) : Finset G := D.image (· + g)

theorem mem_translate {D : Finset G} {g x : G} : x ∈ translate D g ↔ x - g ∈ D := by
  simp only [translate, mem_image]
  exact ⟨fun ⟨a, ha, h⟩ => by rw [← h, add_sub_cancel_right]; exact ha,
    fun h => ⟨x - g, h, sub_add_cancel x g⟩⟩

theorem card_translate (D : Finset G) (g : G) : #(translate D g) = #D :=
  card_image_of_injective _ (add_left_injective g)

/-- The development of `D`: all its translates. -/
def blocks [Fintype G] (D : Finset G) : Finset (Finset G) := univ.image (translate D)

/-- If `λ < k`, distinct shifts give distinct translates. -/
theorem IsDifferenceSet.translate_injective {lam : ℕ} {D : Finset G}
    (hD : IsDifferenceSet lam D) (hlt : lam < #D) : Function.Injective (translate D) := by
  intro g h hgh
  by_contra hne
  have hc : g - h ≠ 0 := sub_ne_zero.2 hne
  have hsub : D.image (fun a => (a + (g - h), a)) ⊆ pairs D (g - h) := by
    intro p hp
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hp
    refine mem_pairs.2 ⟨?_, ha, by simp⟩
    have : a + g ∈ translate D h := hgh ▸ mem_translate.2 (by simpa using ha)
    rw [mem_translate] at this
    convert this using 1
    abel_nf
  have := card_le_card hsub
  rw [card_image_of_injective _ fun a b hab => (Prod.mk.inj hab).2, hD _ hc] at this
  omega

theorem card_filter_mem_mem [Fintype G] (D : Finset G) (x y : G) :
    #(univ.filter fun g => x ∈ translate D g ∧ y ∈ translate D g) = #(pairs D (x - y)) := by
  refine card_nbij' (fun g => (x - g, y - g)) (fun p => x - p.1) (fun g hg => ?_)
    (fun p hp => ?_) (fun g _ => ?_) (fun p hp => ?_)
  · simp only [mem_coe, mem_filter, mem_univ, true_and, mem_translate] at hg
    exact mem_coe.2 (mem_pairs.2 ⟨hg.1, hg.2, sub_sub_sub_cancel_right x y g⟩)
  · obtain ⟨a, b⟩ := p
    have hp' := mem_pairs.1 (mem_coe.1 hp)
    simp only at hp'
    have hx : x = a - b + y := by rw [hp'.2.2, sub_add_cancel]
    simp only [mem_coe, mem_filter, mem_univ, true_and, mem_translate, sub_sub_cancel]
    refine ⟨hp'.1, ?_⟩
    have : y - (x - a) = b := by rw [hx]; abel
    rw [this]
    exact hp'.2.1
  · simp
  · obtain ⟨a, b⟩ := p
    have hp' := mem_pairs.1 (mem_coe.1 hp)
    simp only at hp'
    have hx : x = a - b + y := by rw [hp'.2.2, sub_add_cancel]
    simp only [Prod.mk.injEq, sub_sub_cancel, true_and]
    rw [hx]
    abel

/-- **The development of a difference set is a symmetric design:** if `λ < k`, the translates
of a `(v, k, λ)` difference set form a `2`-`(v, k, λ)` design with `v` blocks. -/
theorem IsDifferenceSet.isDesign [Fintype G] {lam : ℕ} {D : Finset G}
    (hD : IsDifferenceSet lam D) (hlt : lam < #D) :
    Designs.IsDesign 2 #D lam (blocks D) ∧ #(blocks D) = Fintype.card G := by
  have hinj := hD.translate_injective hlt
  refine ⟨⟨fun b hb => ?_, fun T hT => ?_⟩, ?_⟩
  · obtain ⟨g, -, rfl⟩ := mem_image.1 hb
    exact card_translate D g
  · obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 hT
    have : (blocks D).filter ({x, y} ⊆ ·) =
        (univ.filter fun g => x ∈ translate D g ∧ y ∈ translate D g).image (translate D) := by
      rw [blocks, filter_image]
      simp only [insert_subset_iff, singleton_subset_iff]
    rw [this, card_image_of_injective _ hinj, card_filter_mem_mem]
    exact hD _ (sub_ne_zero.2 hxy)
  · rw [blocks, card_image_of_injective _ hinj, card_univ]

/-! ### Complements -/

theorem card_filter_sub_eq [Fintype G] (D : Finset G) (g : G) :
    #((univ ×ˢ univ).filter fun p : G × G => p.1 - p.2 = g ∧ p.1 ∈ D) = #D := by
  refine card_nbij' (fun p => p.1) (fun a => (a, a - g)) (fun p hp => ?_) (fun a ha => ?_)
    (fun p hp => ?_) (fun a _ => rfl)
  · simp only [mem_coe, mem_filter] at hp
    exact mem_coe.2 hp.2.2
  · simp only [mem_coe, mem_filter, mem_product, mem_univ, true_and]
    exact ⟨sub_sub_cancel a g, mem_coe.1 ha⟩
  · simp only [mem_coe, mem_filter] at hp
    ext
    · rfl
    · simp only [← hp.2.1]
      abel

theorem card_filter_sub_eq' [Fintype G] (D : Finset G) (g : G) :
    #((univ ×ˢ univ).filter fun p : G × G => p.1 - p.2 = g ∧ p.2 ∈ D) = #D := by
  refine card_nbij' (fun p => p.2) (fun b => (b + g, b)) (fun p hp => ?_) (fun b hb => ?_)
    (fun p hp => ?_) (fun b _ => rfl)
  · simp only [mem_coe, mem_filter] at hp
    exact mem_coe.2 hp.2.2
  · simp only [mem_coe, mem_filter, mem_product, mem_univ, true_and]
    exact ⟨add_sub_cancel_left b g, mem_coe.1 hb⟩
  · simp only [mem_coe, mem_filter] at hp
    ext
    · simp only [← hp.2.1]
      abel
    · rfl

/-- **The complement of a difference set** is a `(v, v - k, v - 2k + λ)` difference set. -/
theorem IsDifferenceSet.compl [Fintype G] {lam : ℕ} {D : Finset G}
    (hD : IsDifferenceSet lam D) :
    IsDifferenceSet (Fintype.card G + lam - 2 * #D) (univ \ D) := by
  intro g hg
  set P := (univ ×ˢ univ).filter fun p : G × G => p.1 - p.2 = g
  set A := P.filter fun p => p.1 ∈ D
  set B := P.filter fun p => p.2 ∈ D
  have hP : #P = Fintype.card G := by
    rw [← card_univ, ← card_filter_sub_eq univ g]
    congr 1
    ext p
    simp [P]
  have hA : #A = #D := by
    rw [← card_filter_sub_eq D g]
    simp only [A, P, filter_filter]
  have hB : #B = #D := by
    rw [← card_filter_sub_eq' D g]
    simp only [B, P, filter_filter]
  have hAB : A ∩ B = pairs D g := by
    ext p
    simp only [A, B, P, mem_inter, mem_filter, mem_product, mem_univ, true_and, mem_pairs]
    tauto
  have hcomp : P \ (A ∪ B) = pairs (univ \ D) g := by
    ext p
    simp only [A, B, P, mem_sdiff, mem_union, mem_filter, mem_product, mem_univ, true_and,
      mem_pairs]
    tauto
  have h1 := card_union_add_card_inter A B
  have h2 := card_sdiff_add_card_inter P (A ∪ B)
  have h3 : P ∩ (A ∪ B) = A ∪ B :=
    inter_eq_right.2 (union_subset (filter_subset _ _) (filter_subset _ _))
  rw [hAB, hD g hg, hA, hB] at h1
  rw [hcomp, h3, hP] at h2
  omega

/-! ### Paley difference sets -/

section Paley

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The nonzero squares of a finite field. -/
def squares (F : Type*) [Field F] [Fintype F] [DecidableEq F] : Finset F :=
  univ.filter fun x => x ≠ 0 ∧ IsSquare x

theorem mem_squares {x : F} : x ∈ squares F ↔ x ≠ 0 ∧ IsSquare x := by
  simp [squares]

theorem neg_mem_squares_iff (h3 : Fintype.card F % 4 = 3) {x : F} (hx : x ≠ 0) :
    -x ∈ squares F ↔ ¬ IsSquare x := by
  have hneg : ¬ IsSquare (-1 : F) := by
    rw [FiniteField.isSquare_neg_one_iff]
    exact not_not.2 h3
  have hm1 : quadraticChar F (-1) = -1 := quadraticChar_neg_one_iff_not_isSquare.2 hneg
  rw [mem_squares, ← quadraticChar_one_iff_isSquare (neg_ne_zero.2 hx),
    ← quadraticChar_neg_one_iff_not_isSquare, neg_eq_neg_one_mul, map_mul, hm1]
  simp only [neg_ne_zero.2 hx, ne_eq, not_false_eq_true, true_and, neg_mul, one_mul]
  constructor
  · intro h
    linear_combination -h
  · intro h
    rw [h, neg_neg]

theorem card_squares (h3 : Fintype.card F % 4 = 3) :
    2 * #(squares F) + 1 = Fintype.card F := by
  set N := univ.filter fun x : F => x ≠ 0 ∧ ¬ IsSquare x
  have hN : #N = #(squares F) := by
    refine card_nbij' (fun x => -x) (fun x => -x) (fun x hx => ?_) (fun x hx => ?_)
      (fun x _ => neg_neg x) (fun x _ => neg_neg x)
    · simp only [N, mem_coe, mem_filter, mem_univ, true_and] at hx
      exact mem_coe.2 ((neg_mem_squares_iff h3 hx.1).2 hx.2)
    · have hx' := mem_squares.1 (mem_coe.1 hx)
      simp only [N, mem_coe, mem_filter, mem_univ, true_and]
      refine ⟨neg_ne_zero.2 hx'.1, ?_⟩
      rw [← neg_mem_squares_iff h3 (neg_ne_zero.2 hx'.1), neg_neg]
      exact mem_squares.2 hx'
  have hsplit : #(squares F) + #N = #((univ : Finset F).erase 0) := by
    rw [← card_union_of_disjoint]
    · congr 1
      ext x
      simp only [squares, N, mem_union, mem_filter, mem_univ, true_and, mem_erase]
      tauto
    · exact disjoint_filter.2 fun x _ h1 h2 => h2.2 h1.2
  rw [card_erase_of_mem (mem_univ _), card_univ, hN] at hsplit
  have : 0 < Fintype.card F := Fintype.card_pos
  omega

theorem card_pairs_mul {s : F} (hs : s ∈ squares F) (g : F) :
    #(pairs (squares F) (s * g)) = #(pairs (squares F) g) := by
  have hs' := mem_squares.1 hs
  have hmul : ∀ {a b : F}, a ∈ squares F → b ∈ squares F → a * b ∈ squares F := by
    intro a b ha hb
    rw [mem_squares] at ha hb ⊢
    exact ⟨mul_ne_zero ha.1 hb.1, ha.2.mul hb.2⟩
  have hinv : s⁻¹ ∈ squares F := mem_squares.2 ⟨inv_ne_zero hs'.1, hs'.2.inv⟩
  refine card_nbij' (fun p => (s⁻¹ * p.1, s⁻¹ * p.2)) (fun p => (s * p.1, s * p.2))
    (fun p hp => ?_) (fun p hp => ?_) (fun p _ => ?_) (fun p _ => ?_)
  · have hp' := mem_pairs.1 (mem_coe.1 hp)
    refine mem_coe.2 (mem_pairs.2 ⟨hmul hinv hp'.1, hmul hinv hp'.2.1, ?_⟩)
    rw [← mul_sub, hp'.2.2, ← mul_assoc, inv_mul_cancel₀ hs'.1, one_mul]
  · have hp' := mem_pairs.1 (mem_coe.1 hp)
    exact mem_coe.2 (mem_pairs.2 ⟨hmul hs hp'.1, hmul hs hp'.2.1, by rw [← mul_sub, hp'.2.2]⟩)
  · simp [← mul_assoc, mul_inv_cancel₀ hs'.1]
  · simp [← mul_assoc, inv_mul_cancel₀ hs'.1]

theorem card_pairs_neg (D : Finset G) (g : G) : #(pairs D (-g)) = #(pairs D g) := by
  refine card_nbij' Prod.swap Prod.swap (fun p hp => ?_) (fun p hp => ?_)
    (fun p _ => Prod.swap_swap p) (fun p _ => Prod.swap_swap p)
  · have hp' := mem_pairs.1 (mem_coe.1 hp)
    exact mem_coe.2 (mem_pairs.2 ⟨hp'.2.1, hp'.1, by rw [Prod.fst_swap, Prod.snd_swap,
      ← neg_sub, hp'.2.2, neg_neg]⟩)
  · have hp' := mem_pairs.1 (mem_coe.1 hp)
    exact mem_coe.2 (mem_pairs.2 ⟨hp'.2.1, hp'.1, by rw [Prod.fst_swap, Prod.snd_swap,
      ← neg_sub, hp'.2.2]⟩)

/-- **Paley difference sets:** for `q ≡ 3 (mod 4)` the nonzero squares of `𝔽_q` form a
`(q, (q - 1)/2, (q - 3)/4)` difference set. -/
theorem isDifferenceSet_squares (h3 : Fintype.card F % 4 = 3) :
    IsDifferenceSet ((Fintype.card F - 3) / 4) (squares F) := by
  have hconst : IsDifferenceSet #(pairs (squares F) 1) (squares F) := by
    intro g hg
    by_cases hsq : IsSquare g
    · have := card_pairs_mul (mem_squares.2 ⟨hg, hsq⟩) 1
      rwa [mul_one] at this
    · have hng := (neg_mem_squares_iff h3 hg).2 hsq
      have := card_pairs_mul hng 1
      rw [mul_one, card_pairs_neg] at this
      exact this
  have hk := card_squares h3
  have hc := hconst.card_mul
  have : #(pairs (squares F) 1) = (Fintype.card F - 3) / 4 := by
    rw [← hk] at hc ⊢
    rw [show 2 * #(squares F) + 1 - 1 = 2 * #(squares F) by omega] at hc
    have hpos : 0 < #(squares F) := by omega
    have : #(squares F) - 1 = #(pairs (squares F) 1) * 2 := by
      have := hc.trans (by ring : #(pairs (squares F) 1) * (2 * #(squares F)) =
        #(squares F) * (#(pairs (squares F) 1) * 2))
      exact Nat.eq_of_mul_eq_mul_left hpos this
    omega
  rwa [this] at hconst

/-- **The Paley design:** for `q ≡ 3 (mod 4)`, `q > 3`, the translates of the nonzero squares
form a symmetric `2`-`(q, (q - 1)/2, (q - 3)/4)` design. -/
theorem isDesign_squares (h3 : Fintype.card F % 4 = 3) :
    Designs.IsDesign 2 ((Fintype.card F - 1) / 2) ((Fintype.card F - 3) / 4)
      (blocks (squares F)) ∧ #(blocks (squares F)) = Fintype.card F := by
  have hk := card_squares h3
  have h := (isDifferenceSet_squares h3).isDesign (by omega)
  rwa [show #(squares F) = (Fintype.card F - 1) / 2 by omega] at h

end Paley

/-! ### Small examples -/

/-- `{1, 2, 4}` is a `(7, 3, 1)` difference set: its development is the Fano plane. -/
theorem fano : IsDifferenceSet 1 ({1, 2, 4} : Finset (ZMod 7)) := by
  unfold IsDifferenceSet pairs
  decide

/-- `{0, 1, 3, 9}` is a `(13, 4, 1)` difference set: its development is the projective plane of
order `3`. -/
theorem plane13 : IsDifferenceSet 1 ({0, 1, 3, 9} : Finset (ZMod 13)) := by
  unfold IsDifferenceSet pairs
  decide

end DifferenceSet
