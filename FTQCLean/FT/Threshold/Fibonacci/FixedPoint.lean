/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Fibonacci.Decode
import Mathlib.Data.NNRat.Lemmas
import Mathlib.Data.Rat.Cast.CharZero

/-!
# Fixed-point upper bounds for the recursion of the strengths

The strengths of the errors of the Fibonacci scheme satisfy a recursion with many products. This
file bounds it by a recursion on natural numbers, which the kernel evaluates: the number `n` stands
for `n / 10 ^ 1500` (`FibonacciScheme.up`), sums are exact, and products are rounded up
(`FibonacciScheme.mulUp`). The unit is small, since the strengths decrease doubly exponentially with
the level.

## Main definitions

* `FibonacciScheme.up`: the value of a fixed-point number.
* `FibonacciScheme.mulUp`, `FibonacciScheme.powUp`, `FibonacciScheme.geoUp`,
  `FibonacciScheme.decUp`: products, powers, sums of four powers, and the recursion of the decoder,
  rounded up.

## Main statements

* `FibonacciScheme.decW_le_decUp`: the strengths of the decoder are at most the rounded ones.

Source: P. Aliferis and J. Preskill, *Fibonacci scheme for fault-tolerant quantum computation*,
arXiv:0809.5063, Section IV C, where the recursion is evaluated numerically.
-/

open Finset
open scoped ENNReal NNReal

namespace FibonacciScheme

/-- The unit of the fixed-point numbers, `10 ^ 1500`. -/
def unit : ℕ := (10 ^ 250) ^ 6

theorem unit_pos : 0 < unit := by decide +kernel

/-- Nonnegative rational numbers as extended nonnegative real numbers. -/
noncomputable def ratHom : ℚ≥0 →+* ℝ≥0∞ :=
  ENNReal.ofNNRealHom.comp (NNRat.castHom ℝ≥0)

theorem ratHom_mono {a b : ℚ≥0} (h : a ≤ b) : ratHom a ≤ ratHom b :=
  ENNReal.coe_le_coe.mpr (NNRat.cast_le.mpr h)

/-- **The value of a fixed-point number.** -/
noncomputable def up (n : ℕ) : ℝ≥0∞ := ratHom (n / unit)

theorem up_mono {a b : ℕ} (h : a ≤ b) : up a ≤ up b :=
  ratHom_mono (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) zero_le)

theorem up_add (a b : ℕ) : up (a + b) = up a + up b := by
  rw [up, Nat.cast_add, add_div, map_add]
  rfl

theorem up_mul (k a : ℕ) : up (k * a) = k * up a := by
  rw [up, Nat.cast_mul, mul_div_assoc, map_mul, map_natCast]
  rfl

theorem up_zero : up 0 = 0 := by
  rw [up, Nat.cast_zero, zero_div, map_zero]

theorem up_unit : up unit = 1 := by
  rw [up, div_self (Nat.cast_ne_zero.mpr unit_pos.ne'), map_one]

/-- **The value of a fixed-point number** as a real number. -/
theorem up_eq_ofReal (a : ℕ) : up a = ENNReal.ofReal (a / unit) := by
  rw [up, ratHom, RingHom.comp_apply, ENNReal.ofReal]
  refine congrArg ENNReal.ofNNReal (NNReal.eq ?_)
  rw [Real.coe_toNNReal _ (by positivity)]
  push_cast
  rfl

theorem pow_dvd_pow_pow (a b e : ℕ) (he : e ≤ a * b) : 10 ^ e ∣ (10 ^ a) ^ b :=
  (pow_dvd_pow 10 he).trans (pow_mul 10 a b).dvd

/-- **The fixed-point number of a decimal fraction.** -/
theorem up_frac (k : ℕ) {e : ℕ} (he : e ≤ 1500) :
    up (k * (unit / 10 ^ e)) = ENNReal.ofReal (k / 10 ^ e) := by
  have h1 : 10 ^ e ∣ unit := pow_dvd_pow_pow 250 6 e he
  have h2 : (unit : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr unit_pos.ne'
  rw [up_eq_ofReal, Nat.cast_mul, Nat.cast_div h1 (by positivity)]
  refine congrArg ENNReal.ofReal ?_
  push_cast
  field_simp

/-- **The product**, rounded up. -/
def mulUp (a b : ℕ) : ℕ := a * b / unit + 1

theorem up_mul_up (a b : ℕ) : up a * up b ≤ up (mulUp a b) := by
  rw [up, up, ← map_mul]
  refine ratHom_mono ?_
  rw [div_mul_div_comm, ← div_div]
  refine div_le_div_of_nonneg_right ((div_le_iff₀ (Nat.cast_pos.mpr unit_pos)).mpr ?_) zero_le
  exact_mod_cast (Nat.lt_div_mul_add (a := a * b) (b := unit) unit_pos).le.trans_eq
    (by rw [mulUp, add_mul, one_mul])

theorem mul_le_up {x y : ℝ≥0∞} {a b : ℕ} (hx : x ≤ up a) (hy : y ≤ up b) : x * y ≤ up (mulUp a b) :=
  (mul_le_mul' hx hy).trans (up_mul_up a b)

/-- **The powers**, rounded up. -/
def powUp (a : ℕ) : ℕ → ℕ
  | 0 => unit
  | n + 1 => mulUp (powUp a n) a

theorem up_pow (a : ℕ) : ∀ n, up a ^ n ≤ up (powUp a n)
  | 0 => (pow_zero _).trans up_unit.symm |>.le
  | n + 1 => by
    rw [pow_succ]
    exact mul_le_up (up_pow a n) le_rfl

/-- **The sum of the first four powers**, rounded up. -/
def geoUp (a : ℕ) : ℕ := powUp a 0 + powUp a 1 + powUp a 2 + powUp a 3

theorem sum_pow_le_geoUp (a : ℕ) : ∑ k ∈ range (3 + 1), up a ^ k ≤ up (geoUp a) := by
  rw [geoUp, up_add, up_add, up_add, sum_range_succ, sum_range_succ, sum_range_succ,
    sum_range_one]
  gcongr <;> exact up_pow a _

theorem one_le_geoUp (a : ℕ) : 1 ≤ up (geoUp a) := by
  rw [← up_unit]
  refine up_mono ?_
  rw [geoUp, powUp]
  omega

/-- **The recursion of the decoder**, rounded up. -/
def decUp (y : ℕ → ℕ) : ℕ → ℕ × ℕ × ℕ
  | 0 => (0, 0, y 0)
  | j + 1 => (4 * (decUp y j).2.2 + 4 * mulUp (decUp y j).1 (decUp y j).1,
      2 * (decUp y j).2.2 + 4 * mulUp (decUp y j).1 (decUp y j).2.1 + y (j + 1),
      4 * mulUp (decUp y j).2.2 (decUp y j).2.2 + 8 * mulUp (decUp y j).1 (decUp y j).2.2 +
        y (j + 1))

/-- **The strengths of the decoder** are at most the rounded ones. -/
theorem decW_le_decUp {y : ℕ → ℝ≥0∞} {a : ℕ → ℕ} : ∀ {j : ℕ}, (∀ i ≤ j, y i ≤ up (a i)) →
    (decW y j).1 ≤ up (decUp a j).1 ∧ (decW y j).2.1 ≤ up (decUp a j).2.1 ∧
      (decW y j).2.2 ≤ up (decUp a j).2.2
  | 0, h => ⟨zero_le, zero_le, h 0 le_rfl⟩
  | j + 1, h => by
    obtain ⟨h1, h2, h3⟩ := decW_le_decUp (y := y) (a := a) (j := j) fun i hi =>
      h i (Nat.le_succ_of_le hi)
    have h4 := h (j + 1) le_rfl
    simp only [decW, decUp, up_add, up_mul, Nat.cast_ofNat, pow_two]
    refine ⟨?_, ?_, ?_⟩
    · gcongr
      exact mul_le_up h1 h1
    · gcongr
      exact mul_le_up h1 h2
    · gcongr
      · exact mul_le_up h3 h3
      · exact mul_le_up h1 h3

end FibonacciScheme
