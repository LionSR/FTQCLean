/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Algebra

/-!
# Fibonacci numbers modulo a prime

For an odd prime `p`, the Fibonacci numbers satisfy
* `fib_prime`: `F_p ≡ (5/p) (mod p)`;
* `two_mul_fib_succ`: `2 F_{p+1} ≡ 1 + (5/p) (mod p)`;
* `dvd_fib_sub_one`: if `(5/p) = 1` then `p ∣ F_{p-1}`;
* `dvd_fib_add_one`: if `(5/p) = -1` then `p ∣ F_{p+1}`.

The proof computes in `𝔽_p[√5]`, the quadratic algebra over `ZMod p` with `i² = 5`: the
powers of `1 + i` are `(1 + i)ⁿ = 2ⁿ⁻¹ (L_n + F_n i)` (`two_mul_pow`), while the Frobenius gives
`(1 + i)ᵖ = 1 + iᵖ = 1 + 5^{(p-1)/2} i`, and `5^{(p-1)/2} ≡ (5/p)` is Euler's criterion.

## References
* E. Lucas, *Théorie des fonctions numériques simplement périodiques*, Amer. J. Math. 1 (1878).
-/

open QuadraticAlgebra

namespace FibonacciMod

variable {R : Type*} [CommRing R]

/-- The element `1 + i` of `R[√5]`. -/
def z : QuadraticAlgebra R 5 0 := ⟨1, 1⟩

@[simp] theorem re_z : (z : QuadraticAlgebra R 5 0).re = 1 := rfl
@[simp] theorem im_z : (z : QuadraticAlgebra R 5 0).im = 1 := rfl

/-- `2 (1 + i)ⁿ = 2ⁿ ((2 F_{n+1} - F_n) + F_n i)`. -/
theorem two_mul_pow (n : ℕ) :
    2 * ((z : QuadraticAlgebra R 5 0) ^ n).re =
        2 ^ n * (2 * (Nat.fib (n + 1) : R) - Nat.fib n) ∧
      2 * ((z : QuadraticAlgebra R 5 0) ^ n).im = 2 ^ n * (Nat.fib n : R) := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨hre, him⟩ := ih
    rw [pow_succ]
    simp only [re_mul, im_mul, re_z, im_z, Nat.fib_add_two, Nat.cast_add]
    constructor
    · linear_combination hre + 5 * him
    · linear_combination hre + him

variable {p : ℕ} [Fact p.Prime]

instance : CharP (QuadraticAlgebra (ZMod p) 5 0) p :=
  charP_of_injective_algebraMap (R := ZMod p) (fun x y h => by
    rw [algebraMap_eq, algebraMap_eq] at h
    exact C_injective h) p

/-- **Frobenius**: `(1 + i)ᵖ = 1 + 5^{(p-1)/2} i` in `𝔽_p[√5]` for odd `p`. -/
theorem z_pow_prime (hp : p ≠ 2) :
    (z : QuadraticAlgebra (ZMod p) 5 0) ^ p = ⟨1, 5 ^ (p / 2)⟩ := by
  set i : QuadraticAlgebra (ZMod p) 5 0 := ⟨0, 1⟩
  have hz : (z : QuadraticAlgebra (ZMod p) 5 0) = 1 + i := by ext <;> simp [i]
  have hi2 : i ^ 2 = .C 5 := by ext <;> simp [i, sq]
  have hodd : p = 2 * (p / 2) + 1 := by
    have := (Fact.out : p.Prime).eq_one_or_self_of_dvd 2
    have h2 := Nat.Prime.odd_of_ne_two Fact.out hp
    omega
  have hip : i ^ p = .C (5 ^ (p / 2)) * i := by
    have : i ^ (2 * (p / 2) + 1) = .C (5 ^ (p / 2)) * i := by
      rw [pow_succ, pow_mul, hi2, ← algebraMap_eq, ← algebraMap_eq, map_pow]
    rwa [← hodd] at this
  rw [hz, add_pow_char, one_pow, hip]
  ext
  · simp only [re_add, re_mul, re_C, im_C, re_one, i]
    ring
  · simp only [im_add, im_mul, re_C, im_C, im_one, i]
    ring

/-- **`F_p ≡ (5/p) (mod p)`** for an odd prime `p`. -/
theorem fib_prime (hp : p ≠ 2) : (Nat.fib p : ZMod p) = legendreSym p 5 := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)
    exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp this)
  have him := (two_mul_pow (R := ZMod p) p).2
  rw [z_pow_prime hp, ZMod.pow_card] at him
  rw [legendreSym.eq_pow]
  push_cast
  exact (mul_left_cancel₀ h2 him).symm

theorem two_ne_zero' (hp : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)
  exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp this)

/-- **`2 F_{p+1} ≡ 1 + (5/p) (mod p)`** for an odd prime `p`. -/
theorem two_mul_fib_succ (hp : p ≠ 2) :
    2 * (Nat.fib (p + 1) : ZMod p) = 1 + legendreSym p 5 := by
  have hre := (two_mul_pow (R := ZMod p) p).1
  rw [z_pow_prime hp, ZMod.pow_card] at hre
  have := mul_left_cancel₀ (two_ne_zero' hp) (hre.trans (by ring) :
    (2 : ZMod p) * 1 = 2 * (2 * (Nat.fib (p + 1) : ZMod p) - Nat.fib p))
  rw [← fib_prime hp]
  linear_combination -this

/-- If `5` is a square mod `p`, then `p ∣ F_{p-1}`. -/
theorem dvd_fib_sub_one (hp : p ≠ 2) (h : legendreSym p 5 = 1) : p ∣ Nat.fib (p - 1) := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  have hrec : Nat.fib (p + 1) = Nat.fib (p - 1) + Nat.fib p := by
    have := Nat.fib_add_two (n := p - 1)
    rwa [show p - 1 + 2 = p + 1 by omega, show p - 1 + 1 = p by omega] at this
  have h1 := two_mul_fib_succ hp
  have h2 := fib_prime hp
  rw [h] at h1 h2
  rw [hrec] at h1
  push_cast at h1 h2
  rw [← ZMod.natCast_eq_zero_iff]
  apply mul_left_cancel₀ (two_ne_zero' hp)
  linear_combination h1 - 2 * h2

/-- If `5` is not a square mod `p`, then `p ∣ F_{p+1}`. -/
theorem dvd_fib_add_one (hp : p ≠ 2) (h : legendreSym p 5 = -1) : p ∣ Nat.fib (p + 1) := by
  have h1 := two_mul_fib_succ hp
  rw [h] at h1
  push_cast at h1
  rw [← ZMod.natCast_eq_zero_iff]
  apply mul_left_cancel₀ (two_ne_zero' hp)
  linear_combination h1

end FibonacciMod
