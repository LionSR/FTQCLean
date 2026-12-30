/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Tactic.Linarith

/-!
# The sharp leading premium from rank, parity and a single cut

Let `L` be the peak load, `B` the total excess away from that
peak, `z` the smallest class at the peak and `q` the number of
visible rows. A small `B` allows us to combine two quadratic
bounds with weights `21/23` and `2/23`. This cancels the linear
loss from an unbalanced partition of the peak. In the other
regimes much of the work is already spent off the peak.
-/

namespace StabCode.Work

/-- Finite counting estimates for payload `k` and excess `e`. -/
structure CornerProfile (k e q L B z : ℕ) : Prop where
  load : L ≤ q
  narrow : 3 * z ≤ L
  work : 3 * q + 2 * (L + B) ≤ 2 * (e + 3)
  parity : 10 * q + 5 * L + 2 * B + z ≤ 6 * (e + 3)
  capacity : 6 * k ≤ q ^ 2 + 6 * e
  moment : 9 * k ≤ L ^ 2 + B ^ 2 + 24 * e
  capped : 9 * k ≤ L ^ 2 + L * B + 24 * e
  cut : 6 * k ≤ 3 * z * (L - z) + 2 * B ^ 2 + 36 * e

namespace CornerProfile

variable {k e q L B z : ℕ} (h : CornerProfile k e q L B z)

include h

/-- The cost of off-peak excess, keeping the quadratic term.
The left side minus the quadratic correction is increasing
up to the turnover at `3(e+3)/70`. -/
theorem off_peak :
    529 * k + 6 * (e + 3) * B ≤ 9 * (e + 3) ^ 2 + 70 * B ^ 2 + 1564 * e := by
  have hz := h.narrow
  have hw : 45 * L + 6 * B + 3 * z ≤ 18 * (e + 3) := by
    have := h.load
    have := h.parity
    omega
  have ht := h.cut
  have he : 3 * z * (L - z) + 3 * z * z = 3 * z * L := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
  have hs : 2116 * (9 * k) ≤ (45 * L + 3 * z) ^ 2 + 2484 * B ^ 2 + 56304 * e := by
    linarith only [h.moment, ht, he, sq_nonneg ((L : ℤ) - 3 * z)]
  have hu : 18 * (e + 3) - 6 * B + 6 * B = 18 * (e + 3) := Nat.sub_add_cancel (by omega)
  have hh := Nat.pow_le_pow_left (show 45 * L + 3 * z ≤ 18 * (e + 3) - 6 * B by omega) 2
  linarith only [hs, hh, congrArg (fun x => x ^ 2) hu, congrArg (fun x => x * B) hu]

private theorem concentrated (hb : 5 * B ≤ L) :
    529 * k ≤ 9 * (e + 3) ^ 2 + 1564 * e := by
  have hh : 70 * B ≤ 6 * (e + 3) := by have := h.load; have := h.work; omega
  linarith only [h.off_peak, Nat.mul_le_mul_right B hh]

private theorem spread (hl : L ≤ 10 * B) (hu : 5 * B ≤ 4 * L) :
    250 ^ 2 * 529 * k ≤ (747 * (e + 3)) ^ 2 + 250 ^ 2 * 1564 * e := by
  have hh := Nat.pow_le_pow_left (show 5 * L + 2 * B ≤ 2 * (e + 3) by
    have := h.load
    have := h.work
    omega) 2
  have hx : 50 * B ^ 2 + 4 * L ^ 2 ≤ 45 * L * B := by
    have h₁ : (L : ℤ) ≤ 10 * B := by omega
    have h₂ : 5 * (B : ℤ) ≤ 4 * L := by omega
    linarith only [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
  linarith only [h.moment, hh, hx, Nat.mul_le_mul_left L hu, Nat.zero_le (L ^ 2), Nat.zero_le e,
    Nat.zero_le (e ^ 2)]

private theorem diffuse (hb : 4 * L ≤ 5 * B) :
    250 ^ 2 * 529 * k ≤ (747 * (e + 3)) ^ 2 + 250 ^ 2 * 1564 * e := by
  by_cases hq : 22 * q ≤ 7 * (e + 3)
  · linarith only [h.capacity, Nat.pow_le_pow_left hq 2, Nat.zero_le e, Nat.zero_le (e ^ 2)]
  have hh := Nat.pow_le_pow_left (show 44 * (L + B) ≤ 23 * (e + 3) by
    have := h.work
    omega) 2
  linarith only [h.capped, hh, Nat.mul_le_mul_right (L + B) hb, Nat.zero_le e, Nat.zero_le (e ^ 2)]

/-- A quantitative gap when the other sites use at least
one tenth of the peak load in excess interactions. -/
theorem dispersed (hb : L ≤ 10 * B) :
    250 ^ 2 * 529 * k ≤ (747 * (e + 3)) ^ 2 + 250 ^ 2 * 1564 * e := by
  rcases le_total (5 * B) (4 * L) with hu | hu
  · exact h.spread hb hu
  exact h.diffuse hu

/-- A certificate that fewer than `b` units of work in excess
of three can lie off the peak. Both tests are numerical and
avoid a square root of a discriminant. -/
theorem off_peak_lt {b : ℕ}
    (hd : (747 * (e + 3)) ^ 2 + 250 ^ 2 * 1564 * e < 250 ^ 2 * 529 * k)
    (hb : 9 * (e + 3) ^ 2 + 70 * b ^ 2 + 1564 * e < 529 * k + 6 * (e + 3) * b) :
    B < b := by
  have hu : 10 * B ≤ L := le_of_not_ge fun h' => hd.not_ge (h.dispersed h')
  by_contra! he
  have ha : 70 * ((B : ℤ) + b) ≤ 6 * (e + 3) := by have := h.load; have := h.work; omega
  have hl : (b : ℤ) ≤ B := by omega
  linarith only [h.off_peak, hb, mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hl)]

/-- **The premium inequality.** It has a constant additive
rounding loss after taking square roots. -/
theorem bound : 529 * k ≤ 9 * (e + 3) ^ 2 + 1564 * e := by
  rcases le_total (10 * B) L with hl | hl
  · exact h.concentrated (by omega)
  linarith only [h.dispersed hl, Nat.zero_le e, Nat.zero_le (e ^ 2)]

theorem square_bound : 529 * k ≤ 9 * (e + 90) ^ 2 := by
  linarith only [h.bound, Nat.zero_le e]

end CornerProfile

end StabCode.Work
