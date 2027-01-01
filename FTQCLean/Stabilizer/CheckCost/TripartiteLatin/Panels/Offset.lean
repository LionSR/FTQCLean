/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Premium.FinePrice

/-!
# Varying the board and the number of batches independently

To save `ρ` units from `3t+1`, the board can have width
`b=t-ρ+2j` and the number of batches can be `r=ρ-3j`.
Increasing `j` by one leaves the length and the clock unchanged.
The bound on the number of triangles allows `j` close to
`2ρ/7`. This reduces both the panel size and the gate price.
-/

namespace Symp.Checks.TripartiteLatin

/-- Number of times to restore two board lines and remove three
batches per side. The quadratic term reserves room at the right
edge of the square interval. -/
def offset (t ρ : ℕ) := (2 * ρ - 1 - 2 * ρ ^ 2 / t) / 7

/-- Parameters of a board obtained in this way. -/
structure Offset (t ρ j r b : ℕ) : Prop where
  room : 65536 + 5500 * ρ ≤ t
  saving : 1 ≤ ρ
  batches : r + 3 * j = ρ
  board : b + (r + j) = t
  margin : j + 1 + 2 * ρ ^ 2 / t ≤ 2 * r
  near : 2 * r ≤ j + 7 + 2 * ρ ^ 2 / t

namespace Offset

variable {t ρ j r b : ℕ}

theorem small (ht : 65536 + 5500 * ρ ≤ t) :
    2000 * (2 * ρ ^ 2 / t) ≤ ρ := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < t by omega)
  nlinarith only [Nat.mul_div_le (2 * ρ ^ 2) t, Nat.mul_le_mul_right ρ ht,
    Nat.zero_le ρ, Nat.zero_le (ρ ^ 2)]

theorem choose (hρ : 1 ≤ ρ) (ht : 65536 + 5500 * ρ ≤ t) :
    Offset t ρ (offset t ρ) (ρ - 3 * offset t ρ) (t - ρ + 2 * offset t ρ) := by
  have := small ht
  unfold offset
  constructor <;> omega

variable (h : Offset t ρ j r b)
include h

theorem width : t - j - r = b := by have := h.board; omega

theorem checks : 3 * b + 2 * r + 1 = 3 * t + 1 - ρ := by
  have := h.board
  have := h.batches
  omega

theorem room_left : 65536 + 5499 * ρ ≤ b := by
  have := h.room
  have := h.batches
  have := h.board
  omega

theorem dimensions :
    span (t - j) r = b + 3 * (r * b) ∧ 80 * (span (t - j) r).sqrt ≤ b := by
  have hh : 6400 * (1 + 3 * r) ≤ b := by
    have := small h.room
    have := h.room_left
    have := h.near
    have := h.batches
    omega
  rw [span, h.width]
  refine ⟨by simp [add_mul, mul_assoc], ?_⟩
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _)
  rw [mul_pow, sq b]
  have hc := Nat.mul_le_mul_right b hh
  rw [mul_assoc] at hc
  exact (Nat.mul_le_mul_left 6400 (Nat.sqrt_le' _)).trans hc

theorem span_le : span (t - j) r ≤ span t ρ := by
  have ht : 2 * (1 + 3 * ρ) ≤ 9 * b := by have := h.room_left; omega
  have hb : t - ρ + 2 * j = b := by have := h.board; have := h.batches; omega
  rw [span, span, h.width]
  nlinarith only [Nat.mul_le_mul_left j ht, congrArg ((1 + 3 * ρ) * ·) hb,
    congrArg (· * b) h.batches]

/-- Enough margin remains for the internal triangles even
at the last payload before the next square. -/
theorem capacity :
    6 * t + 6 * j * b + 3 * (r + j) ^ 2 + 6 * r ≤ 2 * b + 12 * r * b := by
  let z := 2 * ρ ^ 2 / t
  have ht := h.room
  have hr := h.batches
  have hb := h.board
  have hp := h.room_left
  have hh : 2 * ρ ^ 2 < t * (z + 1) := by
    have hm : t * z + 2 * ρ ^ 2 % t = 2 * ρ ^ 2 := Nat.div_add_mod _ _
    have := Nat.mod_lt (2 * ρ ^ 2) (show 0 < t by omega)
    rw [mul_add, mul_one]
    omega
  have hm : 3 * (r + j) ^ 2 + 12 * ρ ≤ 2 * b + 6 * z * b := by
    have hl : 3 * t + 24 * ρ ≤ 4 * b := by omega
    nlinarith only [Nat.pow_le_pow_left (show r + j ≤ ρ by omega) 2, hh,
      Nat.mul_le_mul_right z hl, hl, Nat.zero_le (ρ * z), Nat.zero_le (b * z)]
  have he : j + 1 + z ≤ 2 * r := h.margin
  nlinarith only [Nat.mul_le_mul_right b he, hm, hb, hr, Nat.zero_le j]

end Offset

end Symp.Checks.TripartiteLatin
