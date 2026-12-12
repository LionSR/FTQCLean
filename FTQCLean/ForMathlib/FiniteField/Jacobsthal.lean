/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.FiniteField.ConicCount
import FTQCLean.ForMathlib.FiniteField.PaleyGraph

/-!
# Jacobsthal sums and sums of two squares

Let `F` be a finite field with `q ≡ 1 (mod 4)` elements and quadratic character `χ`. The
**Jacobsthal sum** is `φ(a) = ∑ₓ χ(x (x² + a))`.

* `sum_shift`: `∑ₐ χ((a + u)(a + v))` is `q - 1` if `u = v` and `-1` otherwise;
* `sum_phi_sq`: `∑ₐ φ(a)² = 2 q (q - 1)`;
* `phi_mul_sq`: `φ(t² a) = χ(t) φ(a)`, so `φ(a)²` depends only on the square class of `a`;
* `phi_sq_add_phi_sq` (**Jacobsthal**): `φ(1)² + φ(n)² = 4q` for any nonsquare `n`;
* `exists_sq_add_sq`: hence `q = A² + B²` with `A = φ(1)/2`, `B = φ(n)/2`, an explicit
  representation of `q` as a sum of two squares (Fermat's theorem when `q` is prime).

## References
* E. Jacobsthal, *Über die Darstellung der Primzahlen der Form 4n+1 als Summe zweier
  Quadrate*, J. Reine Angew. Math. 132 (1907), 238–245.
-/

open Finset

namespace Jacobsthal

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The Jacobsthal sum `φ(a) = ∑ₓ χ(x (x² + a))`. -/
def phi (a : F) : ℤ := ∑ x, quadraticChar F (x * (x ^ 2 + a))

theorem sum_shift (hF : ringChar F ≠ 2) (h1 : quadraticChar F (-1) = 1) (u v : F) :
    ∑ a, quadraticChar F ((a + u) * (a + v)) =
      if u = v then (Fintype.card F : ℤ) - 1 else -1 := by
  have hshift : ∑ a, quadraticChar F ((a + u) * (a + v)) =
      ∑ w, quadraticChar F (w * (w + (v - u))) :=
    Equiv.sum_comp (Equiv.addRight u) (fun w => quadraticChar F (w * (w + (v - u)))) |>.symm.trans
      (by refine sum_congr rfl fun a _ => ?_; simp only [Equiv.coe_addRight]; ring_nf) |>.symm
  rw [hshift]
  split_ifs with huv
  · subst huv
    simp only [sub_self, add_zero, ← sq, map_pow]
    exact ConicCount.sum_sq_quadraticChar (F := F)
  · have hc : u - v ≠ 0 := sub_ne_zero.mpr huv
    have := ConicCount.sum_mul_sub hF hc
    rw [h1] at this
    rw [← this]
    refine sum_congr rfl fun w _ => ?_
    rw [map_mul, show w + (v - u) = -1 * (u - v - w) by ring, map_mul, h1, one_mul]

theorem sum_pair_sq (hF : ringChar F ≠ 2) (h1 : quadraticChar F (-1) = 1) (x : F) :
    ∑ y, (if x ^ 2 = y ^ 2 then quadraticChar F x * quadraticChar F y else 0) =
      if x = 0 then 0 else 2 := by
  by_cases hx : x = 0
  · subst hx
    simp
  · simp only [hx, ↓reduceIte]
    rw [← sum_filter]
    have hxx : x ≠ -x := fun h => hx (by
      have h2 : (2 : F) * x = 0 := by linear_combination h
      exact (mul_eq_zero.mp h2).resolve_left (Ring.two_ne_zero hF))
    have hfil : (univ.filter fun y : F => x ^ 2 = y ^ 2) = {x, -x} := by
      ext y
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      rw [eq_comm, sq_eq_sq_iff_eq_or_eq_neg]
    rw [hfil, sum_pair hxx, neg_eq_neg_one_mul, map_mul (quadraticChar F) (-1), h1, one_mul,
      ← sq, quadraticChar_sq_one hx]
    norm_num

/-- **Second moment of Jacobsthal sums**: `∑ₐ φ(a)² = 2 q (q - 1)`. -/
theorem sum_phi_sq (hF : ringChar F ≠ 2) (h1 : quadraticChar F (-1) = 1) :
    ∑ a : F, phi a ^ 2 = 2 * Fintype.card F * ((Fintype.card F : ℤ) - 1) := by
  set q : ℤ := (Fintype.card F : ℤ)
  calc ∑ a : F, phi a ^ 2
      = ∑ x : F, ∑ y : F, quadraticChar F x * quadraticChar F y *
          ∑ a, quadraticChar F ((a + x ^ 2) * (a + y ^ 2)) := by
        have e : ∀ a : F, phi a ^ 2 = ∑ x : F, ∑ y : F,
            quadraticChar F (x * (x ^ 2 + a)) * quadraticChar F (y * (y ^ 2 + a)) :=
          fun a => by rw [sq, phi, sum_mul_sum]
        rw [sum_congr rfl fun a _ => e a, sum_comm]
        refine sum_congr rfl fun x _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun y _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun a _ => ?_
        simp only [map_mul, add_comm a]
        ring
    _ = ∑ x : F, ∑ y : F, quadraticChar F x * quadraticChar F y *
          (if x ^ 2 = y ^ 2 then q - 1 else -1) := by
        simp only [sum_shift hF h1, q]
    _ = ∑ x : F, ∑ y : F, (q * (if x ^ 2 = y ^ 2 then quadraticChar F x * quadraticChar F y
          else 0) - quadraticChar F x * quadraticChar F y) := by
        refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
        split_ifs <;> ring
    _ = q * ∑ x : F, (if x = 0 then (0 : ℤ) else 2) -
          (∑ x : F, quadraticChar F x) * ∑ y : F, quadraticChar F y := by
        simp only [sum_sub_distrib, ← mul_sum, sum_mul_sum, sum_pair_sq hF h1]
    _ = 2 * q * (q - 1) := by
        rw [quadraticChar_sum_zero hF, mul_zero, sub_zero, sum_ite, sum_const_zero, zero_add,
          sum_const, filter_ne' univ (0 : F), card_erase_of_mem (mem_univ _), card_univ,
          nsmul_eq_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
        ring

/-- **Scaling**: `φ(t² a) = χ(t) φ(a)` for `t ≠ 0`. -/
theorem phi_mul_sq {t : F} (ht : t ≠ 0) (a : F) : phi (t ^ 2 * a) = quadraticChar F t * phi a := by
  have hχ : quadraticChar F t ^ 3 = quadraticChar F t := by
    rw [pow_succ', quadraticChar_sq_one ht, mul_one]
  calc phi (t ^ 2 * a)
      = ∑ y : F, quadraticChar F ((t * y) * ((t * y) ^ 2 + t ^ 2 * a)) :=
        (Equiv.sum_comp (Equiv.mulLeft₀ t ht)
          (fun x => quadraticChar F (x * (x ^ 2 + t ^ 2 * a)))).symm
    _ = ∑ y : F, quadraticChar F t * quadraticChar F (y * (y ^ 2 + a)) := by
        refine sum_congr rfl fun y _ => ?_
        rw [show t * y * ((t * y) ^ 2 + t ^ 2 * a) = t ^ 3 * (y * (y ^ 2 + a)) by ring,
          map_mul, map_pow, hχ]
    _ = quadraticChar F t * phi a := (mul_sum _ _ _).symm

theorem phi_zero (hF : ringChar F ≠ 2) : phi (0 : F) = 0 := by
  rw [phi, ← quadraticChar_sum_zero hF]
  refine sum_congr rfl fun x _ => ?_
  rw [add_zero, ← pow_succ', map_pow]
  by_cases hx : x = 0
  · simp [hx]
  · rw [pow_succ', quadraticChar_sq_one hx, mul_one]

/-- `φ(a)²` depends only on the square class of `a ≠ 0`. -/
theorem phi_sq_eq (hF : ringChar F ≠ 2) {n : F} (hn : quadraticChar F n = -1) (a : F) :
    phi a ^ 2 = (if quadraticChar F a = 1 then phi (1 : F) ^ 2 else 0) +
      (if quadraticChar F a = -1 then phi n ^ 2 else 0) := by
  have hne1 : ((1 : ℤ) = -1) = False := by norm_num
  have hne2 : ((-1 : ℤ) = 1) = False := by norm_num
  by_cases ha : a = 0
  · subst ha
    simp [phi_zero hF]
  rcases quadraticChar_dichotomy ha with h | h
  · obtain ⟨t, rfl⟩ := (quadraticChar_one_iff_isSquare ha).mp h
    have ht : t ≠ 0 := fun h0 => ha (by simp [h0])
    simp only [h, hne1, ↓reduceIte, add_zero]
    rw [show t * t = t ^ 2 * 1 by ring,
      phi_mul_sq ht, mul_pow, quadraticChar_sq_one ht, one_mul]
  · have hn0 : n ≠ 0 := fun h0 => by simp [h0] at hn
    have hsq : quadraticChar F (a * n⁻¹) = 1 := by
      rw [map_mul, ConicCount.quadraticChar_inv, h, hn]; norm_num
    obtain ⟨t, ht⟩ := (quadraticChar_one_iff_isSquare
      (mul_ne_zero ha (inv_ne_zero hn0))).mp hsq
    have ht0 : t ≠ 0 := fun h0 => by simp [h0, ha, hn0] at ht
    have hat : a = t ^ 2 * n := by
      rw [sq, ← ht, mul_assoc, inv_mul_cancel₀ hn0, mul_one]
    simp only [h, hne2, ↓reduceIte, zero_add]
    rw [hat, phi_mul_sq ht0, mul_pow,
      quadraticChar_sq_one ht0, one_mul]

theorem even_of_sq_add_sq {A B q : ℤ} (h : A ^ 2 + B ^ 2 = 4 * q) : Even A ∧ Even B := by
  rcases Int.even_or_odd A with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;>
    rcases Int.even_or_odd B with ⟨l, rfl⟩ | ⟨l, rfl⟩
  · exact ⟨⟨k, rfl⟩, ⟨l, rfl⟩⟩
  · have e : 4 * (k ^ 2 + l ^ 2 + l - q) = -1 := by linear_combination h
    omega
  · have e : 4 * (k ^ 2 + k + l ^ 2 - q) = -1 := by linear_combination h
    omega
  · have e : 4 * (k ^ 2 + k + l ^ 2 + l - q) = -2 := by linear_combination h
    omega

/-- **Jacobsthal's identity**: `φ(1)² + φ(n)² = 4q` for a nonsquare `n`. -/
theorem phi_sq_add_phi_sq (hF : ringChar F ≠ 2) (h1 : quadraticChar F (-1) = 1) {n : F}
    (hn : quadraticChar F n = -1) :
    phi (1 : F) ^ 2 + phi n ^ 2 = 4 * Fintype.card F := by
  have hS : 2 * (#(univ.filter fun a : F => quadraticChar F a = 1) : ℤ) =
      Fintype.card F - 1 := Paley.two_mul_card_squares hF
  have hSN : (#(univ.filter fun a : F => quadraticChar F a = 1) : ℤ) -
      #(univ.filter fun a : F => quadraticChar F a = -1) = 0 := by
    rw [← quadraticChar_sum_zero hF]
    have : ∀ a : F, quadraticChar F a = (if quadraticChar F a = 1 then 1 else 0) -
        (if quadraticChar F a = -1 then 1 else 0) := by
      intro a
      by_cases ha : a = 0
      · simp [ha]
      · rcases quadraticChar_dichotomy ha with h | h <;> simp [h]
    rw [sum_congr rfl fun a _ => this a, sum_sub_distrib, sum_boole, sum_boole]
  have hsum := sum_phi_sq hF h1
  rw [sum_congr rfl fun a _ => phi_sq_eq hF hn a, sum_add_distrib, ← sum_filter, ← sum_filter,
    sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at hsum
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  generalize (#(univ.filter fun a : F => quadraticChar F a = 1) : ℤ) = S at hS hSN hsum
  generalize (#(univ.filter fun a : F => quadraticChar F a = -1) : ℤ) = N at hS hSN hsum
  have hS0 : S ≠ 0 := by omega
  have hN : N = S := by linarith
  subst hN
  apply mul_left_cancel₀ hS0
  linear_combination hsum - 2 * (Fintype.card F : ℤ) * hS

/-- **Sums of two squares**: if `q ≡ 1 (mod 4)` then `q = A² + B²`, explicitly with
`A = φ(1)/2` and `B = φ(n)/2` for a nonsquare `n`. -/
theorem exists_sq_add_sq (hF : ringChar F ≠ 2) (h1 : quadraticChar F (-1) = 1) :
    ∃ A B : ℤ, A ^ 2 + B ^ 2 = Fintype.card F := by
  obtain ⟨n, hn⟩ := quadraticChar_exists_neg_one hF
  have h := phi_sq_add_phi_sq hF h1 hn
  obtain ⟨⟨A, hA⟩, ⟨B, hB⟩⟩ := even_of_sq_add_sq h
  refine ⟨A, B, ?_⟩
  rw [hA, hB] at h
  linarith

end Jacobsthal
