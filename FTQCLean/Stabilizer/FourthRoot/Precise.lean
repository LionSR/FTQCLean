/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.FourthRoot.Profile

/-!
# Pricing a peak with at most one invisible row

The rank bound leaves only one potentially missing row at
the busiest site. Use the unit cut to bound the number of
members in its largest class. The widest syndrome is then
at most twice this size, which improves the price of every
row missing from the prescribed cap.
-/

namespace StabCode.Work.CappedProfile

variable {k e r q L B z l J a b δ R U Y : ℕ} (h : CappedProfile k e r q L B z l J)
include h

/-- Cap the widest syndrome by twice `t + δ`. The parameter
`R` bounds the combined charge with the shift from the unit cut. -/
theorem width_cost (hl : l ≤ 3 * k.sqrt + 1) (ha : 3 * k.sqrt ≤ L + a)
    (hb : 4 * k.sqrt ≤ L + z + b) (ht : b + 3 ≤ k.sqrt)
    (hx : 2 * slack k e + 14 * a + b ≤ R + 566)
    (hd : 84 * (k - k.sqrt ^ 2) + 84 * (b + 1) ^ 2 + 224 * k.sqrt +
        112 * slack k e + 840 * a + R ^ 2 ≤ 168 * δ * (k.sqrt - b - 2)) :
    J + 6 * (r - l) + 16 * l ≤ 6 * e + 22 + 2 * (k.sqrt + δ) := by
  have hu := h.full
  have he := h.slack_eq
  have hr := h.rows
  have hv := h.visible_peak
  obtain ⟨w, hw, hc⟩ := h.wide
  suffices w ≤ k.sqrt + δ by omega
  have hy : J + 6 * (r - l) + 132 ≤ R := by
    have := h.charge
    omega
  have hj : J ^ 2 + 528 * B + 1464 * (r - l) ≤ R ^ 2 := by
    nlinarith only [h.net, Nat.pow_le_pow_left hy 2, Nat.zero_le (J * (r - l)),
      Nat.zero_le ((r - l) ^ 2), Nat.zero_le (r - l)]
  have hz : k.sqrt ^ 2 + z ^ 2 ≤ 2 * k.sqrt * z + (b + 1) ^ 2 := by
    have := h.narrow
    nlinarith only [mul_nonneg (show 0 ≤ (b : ℤ) + 1 - (k.sqrt - (z : ℤ)) by omega)
      (show 0 ≤ (b : ℤ) + 1 + (k.sqrt - (z : ℤ)) by omega)]
  by_contra! hn
  have h₁ : k.sqrt * z + δ * (k.sqrt - b - 2) + w ≤ w * z + k.sqrt := by
    have h₂ := mul_nonneg (show 0 ≤ (w : ℤ) - k.sqrt - δ by omega)
      (show 0 ≤ (z : ℤ) - 1 by omega)
    nlinarith only [h₂, Nat.mul_le_mul_left δ
      (show k.sqrt - b - 2 + 1 ≤ z by omega)]
  nlinarith only [hc, hj, h₁, hz, he, ha, hu, hd, Nat.sub_add_cancel (Nat.sqrt_le' k)]

/-- Retain both the missing rows and the position between
squares in a single numerical test at a candidate load `U`. -/
theorem precise (hl : l ≤ U) (hu : U ≤ 3 * k.sqrt + 1) (ha : 3 * k.sqrt ≤ L + a)
    (hb : 4 * k.sqrt ≤ L + z + b) (ht : b + 3 ≤ k.sqrt)
    (hx : 2 * slack k e + 14 * a + b ≤ R + 566)
    (hd : 84 * (k - k.sqrt ^ 2) + 84 * (b + 1) ^ 2 + 224 * k.sqrt +
        112 * slack k e + 840 * a + R ^ 2 ≤ 168 * δ * (k.sqrt - b - 2))
    (hy : 6 * e + 22 + 2 * (k.sqrt + δ) ≤ 16 * U + Y)
    (hs : 284 * (U + a) + 32 * Y + 2424 ≤ 56 * U + 852 * k.sqrt) :
    252 * k + 1848 * U ≤ 28 * U ^ 2 + Y ^ 2 + 36 * Y + 672 * e + 8668 := by
  have hp := h.width_cost (hl.trans hu) ha hb ht hx hd
  let X := J + 6 * (r - l)
  let d := U - l
  have hv := h.full
  have he : d + l = U := Nat.sub_add_cancel hl
  have hw : X ≤ Y + 16 * d := by unfold X; omega
  have hz : 284 * d + 32 * Y + 2424 ≤ 56 * U := by omega
  have hc := h.census
  change 252 * k + 1848 * l ≤ 28 * l ^ 2 + X ^ 2 + 36 * X + 672 * e + 8668 at hc
  rw [← he] at hz ⊢
  nlinarith only [hc, hw, Nat.pow_le_pow_left hw 2, Nat.mul_le_mul_left d hz]

end StabCode.Work.CappedProfile
