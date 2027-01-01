/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.CornerParity.Converse

/-!
# Rigidity near the minimum work

The dispersed bound implies that almost all the excess above
three touches per site occurs at a single peak. The moment and
cut estimates then control the peak size and its smallest Pauli
class to first order in the gate budget above the sharp bound.
-/

namespace StabCode.Work

/-- A nonnegative measure of the gap from the leading term,
with a fixed allowance for rounding and linear error terms. -/
def slack (k e : ℕ) := 3 * e + 360 - 23 * k.sqrt

variable {k e q r L B z : ℕ}

namespace CornerProfile

variable (h : CornerProfile k e q L B z)

include h

theorem lower : 23 * k.sqrt ≤ 3 * e + 270 := by
  by_contra! hh
  linarith only [Nat.pow_lt_pow_left hh (by decide : 2 ≠ 0), h.square_bound, Nat.sqrt_le' k]

theorem slack_ge : 90 ≤ slack k e := by
  have := h.lower
  unfold slack
  omega

theorem slack_eq : 23 * k.sqrt + slack k e = 3 * e + 360 := by
  have := h.lower
  unfold slack
  omega

/-- Dispersion forces a strictly higher leading coefficient. -/
theorem gap (hb : L ≤ 10 * B) : k.sqrt < 11 * slack k e := by
  have ht : 5750 * k.sqrt ≤ 747 * (e + 3) + 66000 := by
    by_contra! hh
    linarith only [Nat.pow_lt_pow_left hh (by decide : 2 ≠ 0), h.dispersed hb,
      Nat.sqrt_le' k, Nat.zero_le e]
  have := h.slack_eq
  omega

theorem concentrated_regime (hs : 11 * slack k e ≤ k.sqrt) :
    e ≤ 8 * k.sqrt ∧ 10 * B ≤ L ∧ 2 * k.sqrt ≤ L := by
  have he : e ≤ 8 * k.sqrt := by have := h.slack_eq; omega
  have hb : 10 * B ≤ L := le_of_not_ge fun hh => (h.gap hh).not_ge hs
  refine ⟨he, hb, ?_⟩
  by_contra! hl
  have ht : 990 ≤ k.sqrt := by have := h.slack_ge; omega
  linarith only [h.moment, he, ht, Nat.sqrt_le' k, Nat.pow_le_pow_left hl.le 2,
    Nat.pow_le_pow_left hb 2, Nat.mul_le_mul_right k.sqrt ht]

/-- Each unit of off-peak excess can reduce the peak by at
most a twentieth, up to an absolute additive error. -/
theorem peak_charge (hs : 11 * slack k e ≤ k.sqrt) :
    60 * k.sqrt ≤ 20 * L + B + 780 := by
  obtain ⟨he, hb, hl⟩ := h.concentrated_regime hs
  by_contra! hh
  have hy : 100 * B ^ 2 ≤ 10 * L * B := by
    linarith only [Nat.mul_le_mul_right B hb]
  have hx : 100 * L ^ 2 + 10 * L * B + 19500 * k.sqrt < 900 * k.sqrt ^ 2 := by
    linarith only [Nat.mul_lt_mul_of_pos_right hh (show 0 < 60 * k.sqrt + 20 * L + B by omega),
      Nat.zero_le (B ^ 2), Nat.zero_le B, hl]
  linarith only [hx, hy, h.moment, Nat.sqrt_le' k, he]

/-- A large triangle supply across the cut forces all three
classes to be large. The square of `L−3√k` absorbs the quadratic
rounding loss. -/
theorem class_charge (hs : 11 * slack k e ≤ k.sqrt) :
    12 * k.sqrt ≤ 3 * L + 3 * z + B + 432 := by
  obtain ⟨he, hb, hl⟩ := h.concentrated_regime hs
  have hz := h.narrow
  have hx : 3 * z * (L - z) + 3 * z * z = 3 * z * L := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
  by_contra! hh
  have hp : 0 < L := by have := h.slack_ge; omega
  linarith only [Nat.mul_lt_mul_of_pos_left hh hp, h.cut, Nat.sqrt_le' k, hx, he, hl,
    Nat.mul_le_mul_right B hb, Nat.zero_le (B ^ 2),
    sq_nonneg ((L : ℤ) - 3 * z), sq_nonneg ((L : ℤ) - 3 * k.sqrt)]

end CornerProfile

namespace CoreProfile

variable (h : CoreProfile k e r q L B z)

include h

theorem space_charge (hs : 11 * slack k e ≤ k.sqrt) :
    6 * r + 28 * k.sqrt + B ≤ 6 * e + 474 := by
  have := h.peak_charge hs
  have := h.class_charge hs
  have := h.balance
  have := h.load
  omega

/-- The peak, visible rank and physical redundancy all have
leading coefficient three. The smallest peak class has leading
coefficient one. All errors are linear in `slack`. -/
theorem rigidity (hs : 11 * slack k e ≤ k.sqrt) :
    3 * r ≤ 9 * k.sqrt + slack k e ∧ B ≤ 3 * slack k e ∧
    3 * k.sqrt ≤ L + slack k e ∧ k.sqrt ≤ z + 3 * slack k e := by
  have := h.space_charge hs
  have := h.peak_charge hs
  have := h.class_charge hs
  have := h.slack_ge
  have := h.slack_eq
  have := h.load
  have := h.visible
  omega

end CoreProfile

end StabCode.Work
