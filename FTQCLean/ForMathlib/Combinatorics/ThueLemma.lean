/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-!
# Thue's lemma

Thue's lemma (Aubry–Thue): if `m < A * B` then for every integer `a` there are integers
`x, y`, not both zero, with `|x| < A`, `|y| < B` and `a * x ≡ y [ZMOD m]`.  The proof is
pigeonhole on the `A * B` values `a * u - v` (`0 ≤ u < A`, `0 ≤ v < B`) modulo `m`.

Consequences for a prime `p`:
* `thue_sq_add_sq`: if `b ^ 2 ≡ -1 (mod p)` then `p = x ^ 2 + y ^ 2`;
* `thue_sq_add_two_sq`: if `b ^ 2 ≡ -2 (mod p)` then `p = x ^ 2 + 2 * y ^ 2`;
* `thue_sq_add_three_sq`: if `p` is odd and `b ^ 2 ≡ -3 (mod p)` then `p = x ^ 2 + 3 * y ^ 2`.
-/

namespace ThueLemma

open Finset

/-- **Thue's lemma.** -/
theorem thue (m : ℕ) [NeZero m] (a : ℤ) (A B : ℕ) (hAB : m < A * B) :
    ∃ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) ∧ |x| < A ∧ |y| < B ∧ (m : ℤ) ∣ a * x - y := by
  let s : Finset (ℕ × ℕ) := range A ×ˢ range B
  let f : ℕ × ℕ → ZMod m := fun q => ((a * q.1 - q.2 : ℤ) : ZMod m)
  have hc : (univ : Finset (ZMod m)).card < s.card := by
    simp [s, ZMod.card, hAB]
  obtain ⟨q, hq, q', hq', hne, heq⟩ :=
    exists_ne_map_eq_of_card_lt_of_maps_to hc (f := f) (fun _ _ => mem_coe.2 (mem_univ _))
  simp only [s, mem_product, mem_range] at hq hq'
  refine ⟨(q.1 : ℤ) - q'.1, (q.2 : ℤ) - q'.2, ?_, ?_, ?_, ?_⟩
  · by_contra h
    push Not at h
    apply hne
    exact Prod.ext (by omega) (by omega)
  · rw [abs_lt]; constructor <;> omega
  · rw [abs_lt]; constructor <;> omega
  · have := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 heq
    have e : a * ((q.1 : ℤ) - q'.1) - ((q.2 : ℤ) - q'.2) =
        -((a * q'.1 - q'.2) - (a * q.1 - q.2)) := by ring
    rw [e, dvd_neg]; exact this

/-- The Thue box for a prime: `A = B = ⌊√p⌋ + 1`. -/
theorem thue_prime {p : ℕ} (hp : p.Prime) (a : ℤ) :
    ∃ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) ∧ x ^ 2 < p ∧ y ^ 2 < p ∧ (p : ℤ) ∣ a * x - y := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hsq : p.sqrt * p.sqrt < p := by
    rcases (Nat.sqrt_le p).lt_or_eq with h | h
    · exact h
    · exfalso
      have := hp.eq_one_or_self_of_dvd p.sqrt ⟨p.sqrt, h.symm⟩
      rcases this with h1 | h1
      · rw [h1] at h; exact hp.one_lt.ne' (by simpa using h.symm)
      · rw [h1] at h; nlinarith [hp.one_lt]
  obtain ⟨x, y, hxy, hx, hy, hd⟩ := thue p a (p.sqrt + 1) (p.sqrt + 1) (Nat.lt_succ_sqrt p)
  have key : ∀ z : ℤ, |z| < (p.sqrt + 1 : ℕ) → z ^ 2 < p := by
    intro z hz
    have h1 : |z| ≤ p.sqrt := by push_cast at hz; omega
    have h2 : z ^ 2 ≤ (p.sqrt : ℤ) * p.sqrt := by
      rw [← sq_abs, sq]; exact mul_le_mul h1 h1 (abs_nonneg _) (by positivity)
    have h3 : ((p.sqrt * p.sqrt : ℕ) : ℤ) < p := by exact_mod_cast hsq
    push_cast at h3; linarith
  exact ⟨x, y, hxy, key x hx, key y hy, hd⟩

/-- **Fermat's two-square theorem via Thue.** -/
theorem thue_sq_add_sq {p : ℕ} (hp : p.Prime) {b : ℤ} (hb : (p : ℤ) ∣ b ^ 2 + 1) :
    ∃ x y : ℤ, x ^ 2 + y ^ 2 = p := by
  obtain ⟨x, y, hxy, hx, hy, hd⟩ := thue_prime hp b
  refine ⟨x, y, ?_⟩
  have hdiv : (p : ℤ) ∣ x ^ 2 + y ^ 2 := by
    have e : x ^ 2 + y ^ 2 = x ^ 2 * (b ^ 2 + 1) - (b * x - y) * (b * x + y) := by ring
    rw [e]; exact dvd_sub (dvd_mul_of_dvd_right hb _) (dvd_mul_of_dvd_left hd _)
  obtain ⟨k, hk⟩ := hdiv
  have hpos : 0 < x ^ 2 + y ^ 2 := by
    rcases hxy with h | h
    · have := pow_pos (abs_pos.2 h) 2; rw [sq_abs] at this; nlinarith [sq_nonneg y]
    · have := pow_pos (abs_pos.2 h) 2; rw [sq_abs] at this; nlinarith [sq_nonneg x]
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hk0 : 0 < k := by nlinarith
  have hk2 : k < 2 := by nlinarith
  have : k = 1 := by omega
  rw [hk, this, mul_one]

/-- **`p = x² + 2y²` via Thue.** -/
theorem thue_sq_add_two_sq {p : ℕ} (hp : p.Prime) {b : ℤ} (hb : (p : ℤ) ∣ b ^ 2 + 2) :
    ∃ x y : ℤ, x ^ 2 + 2 * y ^ 2 = p := by
  obtain ⟨y, x, hxy, hy, hx, hd⟩ := thue_prime hp b
  have hdiv : (p : ℤ) ∣ x ^ 2 + 2 * y ^ 2 := by
    have e : x ^ 2 + 2 * y ^ 2 = y ^ 2 * (b ^ 2 + 2) - (b * y - x) * (b * y + x) := by ring
    rw [e]; exact dvd_sub (dvd_mul_of_dvd_right hb _) (dvd_mul_of_dvd_left hd _)
  obtain ⟨k, hk⟩ := hdiv
  have hpos : 0 < x ^ 2 + 2 * y ^ 2 := by
    rcases hxy with h | h
    · have := pow_pos (abs_pos.2 h) 2; rw [sq_abs] at this; nlinarith [sq_nonneg x]
    · have := pow_pos (abs_pos.2 h) 2; rw [sq_abs] at this; nlinarith [sq_nonneg y]
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hk0 : 0 < k := by nlinarith
  have hk3 : k < 3 := by nlinarith
  rcases (show k = 1 ∨ k = 2 by omega) with h | h
  · exact ⟨x, y, by rw [hk, h, mul_one]⟩
  · subst h
    have hx2 : (2 : ℤ) ∣ x := by
      have : (2 : ℤ) ∣ x ^ 2 := ⟨p - y ^ 2, by linarith⟩
      exact Int.prime_two.dvd_of_dvd_pow this
    obtain ⟨x', rfl⟩ := hx2
    exact ⟨y, x', by linarith⟩

/-- **`p = x² + 3y²` via Thue** (for odd `p`). -/
theorem thue_sq_add_three_sq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {b : ℤ}
    (hb : (p : ℤ) ∣ b ^ 2 + 3) : ∃ x y : ℤ, x ^ 2 + 3 * y ^ 2 = p := by
  obtain ⟨y, x, hxy, hy, hx, hd⟩ := thue_prime hp b
  have hdiv : (p : ℤ) ∣ x ^ 2 + 3 * y ^ 2 := by
    have e : x ^ 2 + 3 * y ^ 2 = y ^ 2 * (b ^ 2 + 3) - (b * y - x) * (b * y + x) := by ring
    rw [e]; exact dvd_sub (dvd_mul_of_dvd_right hb _) (dvd_mul_of_dvd_left hd _)
  obtain ⟨k, hk⟩ := hdiv
  have hpos : 0 < x ^ 2 + 3 * y ^ 2 := by
    rcases hxy with h | h
    · have := pow_pos (abs_pos.2 h) 2; rw [sq_abs] at this; nlinarith [sq_nonneg x]
    · have := pow_pos (abs_pos.2 h) 2; rw [sq_abs] at this; nlinarith [sq_nonneg y]
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hk0 : 0 < k := by nlinarith
  have hk4 : k < 4 := by nlinarith
  rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with h | h | h
  · exact ⟨x, y, by rw [hk, h, mul_one]⟩
  · exfalso
    subst h
    -- `x ^ 2 + 3 y ^ 2 = 2 p` forces `x ≡ y (mod 2)`, hence `4 ∣ 2 p`, so `p` is even.
    have hodd : Odd p := hp.odd_of_ne_two hp2
    obtain ⟨r, hr⟩ := hodd
    have hr' : (p : ℤ) = 2 * r + 1 := by exact_mod_cast hr
    rcases Int.even_or_odd x with ⟨u, hu⟩ | ⟨u, hu⟩ <;>
      rcases Int.even_or_odd y with ⟨v, hv⟩ | ⟨v, hv⟩ <;> subst hu hv <;> ring_nf at hk <;> omega
  · subst h
    have hx3 : (3 : ℤ) ∣ x := by
      have : (3 : ℤ) ∣ x ^ 2 := ⟨p - y ^ 2, by linarith⟩
      exact Int.prime_three.dvd_of_dvd_pow this
    obtain ⟨x', rfl⟩ := hx3
    exact ⟨y, x', by linarith⟩

end ThueLemma
