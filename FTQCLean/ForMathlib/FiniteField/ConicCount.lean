/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Points on conics over a finite field

Let `F` be a finite field of odd characteristic with `q` elements, `χ` its quadratic character, and
`a, b ≠ 0`. Then the number of solutions of `a x² + b y² = c` is

* `q - χ(-ab)` if `c ≠ 0`,
* `q + (q - 1) χ(-ab)` if `c = 0`.

There are `1 + χ(a) χ(u)` solutions of `a x² = u`. Summing over the splittings `c = u + v` leaves
the Jacobi sum `∑_u χ(u) χ(c - u)`, which is `-χ(-1)` for `c ≠ 0` (`jacobiSum_nontrivial_inv`)
and `χ(-1) (q - 1)` for `c = 0`.

## Main results

* `ConicCount.card_sq_eq`: `#{x | a x² = u} = 1 + χ(a) χ(u)`.
* `ConicCount.card_conic`: the count for `c ≠ 0`.
* `ConicCount.card_conic_zero`: the count for `c = 0`.
* `ConicCount.exists_conic`: every element is `a x² + b y²`.
* `ConicCount.card_circle`: the circle `x² + y² = 1` has `q - χ(-1)` points.
-/

open Finset

namespace ConicCount

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hF : ringChar F ≠ 2)
include hF

omit hF in
theorem quadraticChar_inv (a : F) : quadraticChar F a⁻¹ = quadraticChar F a := by
  by_cases ha : a = 0
  · simp [ha]
  have h1 : quadraticChar F a⁻¹ * quadraticChar F a = 1 := by
    rw [← map_mul, inv_mul_cancel₀ ha, map_one]
  have h2 := quadraticChar_sq_one (F := F) ha
  calc quadraticChar F a⁻¹ = quadraticChar F a⁻¹ * quadraticChar F a ^ 2 := by rw [h2, mul_one]
    _ = quadraticChar F a := by rw [sq, ← mul_assoc, h1, one_mul]

/-- The number of solutions of `a x² = u`. -/
theorem card_sq_eq {a : F} (ha : a ≠ 0) (u : F) :
    (#{x : F | a * x ^ 2 = u} : ℤ) = 1 + quadraticChar F a * quadraticChar F u := by
  have h := quadraticChar_card_sqrts hF (a⁻¹ * u)
  have he : ({x : F | x ^ 2 = a⁻¹ * u} : Set F).toFinset = univ.filter fun x : F => a * x ^ 2 = u
      := by
    ext x
    simp only [Set.mem_toFinset, Set.mem_ofPred_eq, mem_filter, mem_univ, true_and]
    constructor
    · intro h
      rw [h, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]
    · intro h
      rw [← h, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
  rw [he] at h
  rw [h, map_mul, quadraticChar_inv, add_comm]

omit hF in
/-- Fibring the conic over the value of `a x²`. -/
theorem card_conic_eq_sum (a b c : F) :
    (#{p : F × F | a * p.1 ^ 2 + b * p.2 ^ 2 = c} : ℤ) =
      ∑ u : F, (#{x : F | a * x ^ 2 = u} : ℤ) * #{y : F | b * y ^ 2 = c - u} := by
  rw [card_eq_sum_card_fiberwise (f := fun p : F × F => a * p.1 ^ 2) (t := univ)
    (fun _ _ => mem_univ _)]
  push_cast
  refine sum_congr rfl fun u _ => ?_
  rw [← Nat.cast_mul, ← card_product]
  congr 2
  ext ⟨x, y⟩
  simp only [mem_filter, mem_univ, true_and, mem_product]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h2, ?_⟩
    rw [← h1, ← h2]
    ring
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h1⟩
    rw [h2, h1]
    ring

theorem sum_quadraticChar_sub (c : F) : ∑ u : F, quadraticChar F (c - u) = 0 := by
  rw [← quadraticChar_sum_zero hF]
  exact Fintype.sum_equiv (Equiv.subLeft c) _ _ (fun _ => rfl)

/-- The Jacobi sum `∑_u χ(u) χ(c - u) = -χ(-1)` for `c ≠ 0`. -/
theorem sum_mul_sub {c : F} (hc : c ≠ 0) :
    ∑ u : F, quadraticChar F u * quadraticChar F (c - u) = -quadraticChar F (-1) := by
  have hJ := jacobiSum_nontrivial_inv (quadraticChar_ne_one hF)
  rw [(quadraticChar_isQuadratic F).inv, jacobiSum] at hJ
  rw [← hJ]
  have hc2 : quadraticChar F c * quadraticChar F c = 1 := by
    rw [← sq, quadraticChar_sq_one hc]
  rw [← Fintype.sum_equiv (Equiv.mulLeft₀ c hc) (fun t => quadraticChar F (c * t) *
    quadraticChar F (c - c * t)) _ (fun _ => rfl)]
  refine Fintype.sum_congr _ _ fun t => ?_
  rw [show c - c * t = c * (1 - t) by ring, map_mul, map_mul]
  calc quadraticChar F c * quadraticChar F t * (quadraticChar F c * quadraticChar F (1 - t))
      = (quadraticChar F c * quadraticChar F c) * (quadraticChar F t * quadraticChar F (1 - t)) :=
        by ring
    _ = _ := by rw [hc2, one_mul]

omit hF in
theorem sum_sq_quadraticChar : ∑ u : F, quadraticChar F u ^ 2 = Fintype.card F - 1 := by
  rw [← sum_erase univ (a := (0 : F)) (by simp), sum_congr rfl fun u hu =>
    quadraticChar_sq_one (F := F) (ne_of_mem_erase hu), sum_const, card_erase_of_mem (mem_univ _),
    card_univ, nsmul_eq_mul, mul_one, Nat.cast_sub Fintype.card_pos, Nat.cast_one]

/-- The general expansion: `N(c) = q + χ(a) χ(b) ∑_u χ(u) χ(c - u)`. -/
theorem card_conic_eq {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) (c : F) :
    (#{p : F × F | a * p.1 ^ 2 + b * p.2 ^ 2 = c} : ℤ) = Fintype.card F +
      quadraticChar F a * quadraticChar F b *
        ∑ u : F, quadraticChar F u * quadraticChar F (c - u) := by
  rw [card_conic_eq_sum]
  simp_rw [card_sq_eq hF ha, card_sq_eq hF hb]
  have e : ∀ u : F, (1 + quadraticChar F a * quadraticChar F u) *
      (1 + quadraticChar F b * quadraticChar F (c - u)) =
      1 + quadraticChar F a * quadraticChar F u + quadraticChar F b * quadraticChar F (c - u) +
        quadraticChar F a * quadraticChar F b * (quadraticChar F u * quadraticChar F (c - u)) :=
    fun u => by ring
  simp_rw [e, sum_add_distrib, ← mul_sum, quadraticChar_sum_zero hF, sum_quadraticChar_sub hF]
  simp

/-- **Points on a conic**: for `c ≠ 0`, `a x² + b y² = c` has `q - χ(-ab)` solutions. -/
theorem card_conic {a b c : F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    (#{p : F × F | a * p.1 ^ 2 + b * p.2 ^ 2 = c} : ℤ) =
      Fintype.card F - quadraticChar F (-(a * b)) := by
  rw [card_conic_eq hF ha hb, sum_mul_sub hF hc, neg_eq_neg_one_mul (a * b), map_mul, map_mul]
  ring

/-- For `c = 0`, `a x² + b y² = 0` has `q + (q - 1) χ(-ab)` solutions. -/
theorem card_conic_zero {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    (#{p : F × F | a * p.1 ^ 2 + b * p.2 ^ 2 = 0} : ℤ) =
      Fintype.card F + (Fintype.card F - 1) * quadraticChar F (-(a * b)) := by
  rw [card_conic_eq hF ha hb]
  have : ∀ u : F, quadraticChar F u * quadraticChar F (0 - u) =
      quadraticChar F (-1) * quadraticChar F u ^ 2 := fun u => by
    rw [zero_sub, neg_eq_neg_one_mul u, map_mul]
    ring
  simp_rw [this, ← mul_sum, sum_sq_quadraticChar, neg_eq_neg_one_mul (a * b), map_mul]
  ring

omit [Fintype F] [DecidableEq F] in
/-- Every element of a finite field of odd characteristic is of the form `a x² + b y²`. -/
theorem exists_conic [Finite F] {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) (c : F) :
    ∃ x y, a * x ^ 2 + b * y ^ 2 = c := by
  classical
  have := Fintype.ofFinite F
  by_cases hc : c = 0
  · exact ⟨0, 0, by simp [hc]⟩
  have h := card_conic hF ha hb hc
  have hle : quadraticChar F (-(a * b)) ≤ 1 := by
    rcases quadraticChar_dichotomy (neg_ne_zero.2 (mul_ne_zero ha hb)) with h | h <;> rw [h]
    norm_num
  have h2 : (2 : ℤ) < Fintype.card F := by
    have := FiniteField.even_card_iff_char_two.not.1 hF
    have h1 : 1 < Fintype.card F := Fintype.one_lt_card
    omega
  obtain ⟨⟨x, y⟩, hp⟩ :
      (filter (fun p : F × F => a * p.1 ^ 2 + b * p.2 ^ 2 = c) univ).Nonempty := by
    rw [← card_pos]
    have : (0 : ℤ) < #(filter (fun p : F × F => a * p.1 ^ 2 + b * p.2 ^ 2 = c) univ) := by
      rw [h]
      omega
    exact_mod_cast this
  exact ⟨x, y, (mem_filter.1 hp).2⟩

/-- The circle `x² + y² = 1` has `q - χ(-1)` points. -/
theorem card_circle :
    (#{p : F × F | p.1 ^ 2 + p.2 ^ 2 = 1} : ℤ) = Fintype.card F - quadraticChar F (-1) := by
  simpa using card_conic hF (a := 1) (b := 1) (c := 1) one_ne_zero one_ne_zero one_ne_zero

end ConicCount
