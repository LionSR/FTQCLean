/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.CornerParity.Rigidity

/-!
# Concentration in a fourth-root window

The moment locates the peak to within a constant when the square
of the off-peak excess is of order the square root of the payload.
The cut locates the smallest class up to the same deviation in
the opposite direction. Applying these bounds twice brings down
the finite cost of rounding.
-/

namespace StabCode.Work.CoreProfile

variable {k e q r L B z J : ℕ} (h : CoreProfile k e r q L B z)

include h

theorem offsets (hs : 11 * slack k e ≤ k.sqrt) {c a b : ℕ} (hb : B ^ 2 ≤ c * k.sqrt)
    (ha : 11 * (c + 192) ≤ 65 * a) (hv : 11 * (2 * c + 288) ≤ 32 * b) :
    3 * k.sqrt ≤ L + a ∧ 4 * k.sqrt ≤ L + z + b := by
  obtain ⟨_, _, hl, _⟩ := h.rigidity hs
  have he := (h.concentrated_regime hs).1
  have hp : 32 * k.sqrt ≤ 11 * L := by omega
  have ht : 0 < L := by have := h.slack_ge; omega
  constructor
  · by_contra! hh
    linarith only [Nat.mul_lt_mul_of_pos_right hh (show 0 < 3 * k.sqrt + L by omega),
      h.moment, hb, he, Nat.sqrt_le' k, Nat.mul_le_mul_right k.sqrt ha, Nat.mul_le_mul_left a hp]
  have hn := h.narrow
  have hx : 3 * z * (L - z) + 3 * z * z = 3 * z * L := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
  by_contra! hh
  linarith only [Nat.mul_lt_mul_of_pos_left hh ht, h.cut, hx, hb, he, Nat.sqrt_le' k,
    Nat.mul_le_mul_right k.sqrt hv, Nat.mul_le_mul_left b hp, sq_nonneg ((L : ℤ) - 3 * z),
    sq_nonneg ((L : ℤ) - 3 * k.sqrt)]

/-- Price limit after retaining the odd-degree credits on
off-peak sites. `J` is their total net charge. -/
theorem net_charge (hs : 11 * slack k e ≤ k.sqrt) (ht : (slack k e + 154) ^ 2 ≤ 14 * k.sqrt)
    (hp : 2 * B ≤ J) (hw : 6 * r + 4 * q + 5 * L + z + J ≤ 6 * (e + 3)) :
    J + 103 ≤ 2 * slack k e := by
  have hl := h.load
  have hr := h.visible
  have he := h.slack_eq
  have hb : B ^ 2 ≤ 126 * k.sqrt := by
    have hu := (h.rigidity hs).2.1
    linarith only [ht, Nat.pow_le_pow_left hu 2, Nat.zero_le (slack k e)]
  have h₁ := h.offsets (a := 54) (b := 186) hs hb (by decide) (by decide)
  have hb' : B ^ 2 ≤ 14 * k.sqrt := (Nat.pow_le_pow_left (by omega) 2).trans ht
  have h₂ := h.offsets (a := 35) (b := 109) hs hb' (by decide) (by decide)
  omega

/-- The local tests force at least `56√k` up to linear errors.
Combined with the price limit this gives the constant `√14`. -/
theorem net_lower (hp : 2 * B ≤ J) (hw : 6 * r + 4 * q + 5 * L + z + J ≤ 6 * (e + 3))
    (hc : 11 * slack k e ≤ k.sqrt → 56 * k.sqrt ≤ J ^ 2 + 1200 * slack k e + 220 * J) :
    14 * k.sqrt ≤ (slack k e + 154) ^ 2 := by
  by_contra! ht
  have hs : 11 * slack k e ≤ k.sqrt := by
    linarith only [ht, Nat.zero_le (slack k e), Nat.zero_le (slack k e ^ 2)]
  have hj := h.net_charge hs ht.le hp hw
  linarith only [Nat.pow_le_pow_left hj 2, hc hs, hj, ht, Nat.zero_le (slack k e)]

end StabCode.Work.CoreProfile
