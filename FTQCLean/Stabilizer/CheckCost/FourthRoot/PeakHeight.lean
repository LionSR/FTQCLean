/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.FourthRoot.Shortfall

/-!
# A largest-class bound near the minimum premium

Put `t = ⌊√k⌋` and `s = 3e + 360 - 23t`. In the range
`(s - 180)² ≤ 25t`, a peak with at least `3t+3` rows
cannot have a class of size `t+3`. Retaining the full
load in the cut keeps the additive allowance small.
-/

namespace StabCode.Work

/-- The price window used for all three thirds of a square interval. -/
structure PositionWindow (k e : ℕ) : Prop where
  size : 65536 ≤ k.sqrt
  lower : 800 ≤ slack k e
  upper : (slack k e - 180) ^ 2 ≤ 25 * k.sqrt

namespace PositionWindow

variable {k e r q L B z l J a : ℕ} (p : PositionWindow k e)
  (h : CappedProfile k e r q L B z l J)
include p

theorem mass : slack k e ^ 2 ≤ 33 * k.sqrt := by
  by_cases hs : slack k e ≤ 1470
  · have := p.size
    have := Nat.pow_le_pow_left hs 2
    omega
  have he := Nat.sub_add_cancel (show 180 ≤ slack k e by omega)
  nlinarith only [p.upper, he, congrArg (· ^ 2) he, le_of_not_ge hs,
    sq_nonneg ((slack k e : ℤ) - 1470)]

theorem small : 20 * slack k e ≤ k.sqrt := by
  by_contra! hn
  nlinarith only [p.mass, Nat.mul_le_mul_right k.sqrt p.size,
    Nat.pow_lt_pow_left hn (by decide : 2 ≠ 0), Nat.zero_le k.sqrt]

include h

theorem off_peak : B ^ 2 ≤ 40 * k.sqrt := by
  nlinarith only [Nat.pow_le_pow_left (h.shortfall_mass p.size p.small) 2,
    p.mass, Nat.zero_le k.sqrt]

private theorem charge {d : ℕ} (hd : d + 3 * k.sqrt = l) :
    J + 6 * (r - l) + 14 * d + 568 ≤ 2 * slack k e := by
  have := (h.offsets h.high (p.off_peak h) (a := 40) (b := 128)
    (by decide) (by decide)).2
  have := h.slack_eq
  have := h.charge
  have := h.visible_peak
  have := h.full
  have := h.rows
  omega

private theorem square {d : ℕ} (hd : d + 3 * k.sqrt = l) :
    J ^ 2 + 528 * B + 1464 * (r - l) + 21 * d ^ 2 + 112 * slack k e ≤
      4 * (slack k e - 180) ^ 2 := by
  let X := J + 6 * (r - l) + 132
  have hh := p.charge h hd
  have ht : J ^ 2 + 528 * B + 1464 * (r - l) ≤ X ^ 2 := by
    unfold X
    nlinarith only [h.net, Nat.zero_le (J * (r - l)), Nat.zero_le ((r - l) ^ 2),
      Nat.zero_le (r - l)]
  have ha := p.lower
  have he := Nat.sub_add_cancel (show 180 ≤ slack k e by omega)
  have hu := Nat.sub_add_cancel (show 436 ≤ 2 * slack k e by omega)
  have hx : X + 14 * d ≤ 2 * slack k e - 436 := by unfold X; omega
  nlinarith only [ht, ha, he, hu, congrArg (· ^ 2) he, congrArg (· ^ 2) hu,
    Nat.pow_le_pow_left hx 2, Nat.zero_le (X * d), Nat.zero_le (d ^ 2)]

/-- The continuous class estimate has a strict integer cutoff.
A class reaching the cutoff must pay for the first falling edge. -/
theorem height (hl : 3 * k.sqrt + 3 ≤ l) (ha : a + 2 * z ≤ l)
    (hm : 126 * a * l + 840 * l ≤ 21 * (5 * a ^ 2 + l ^ 2) +
      84 * (k + 2 * a) + 336 * e + J ^ 2 + 528 * B + 1464 * (r - l) + 1008) :
    a ≤ k.sqrt + 2 ∧
      (k.sqrt + 2 ≤ a → 112 * k.sqrt ≤ 84 * (k - k.sqrt ^ 2) + 4 * (slack k e - 180) ^ 2) := by
  by_cases hh : k.sqrt + 2 ≤ a
  · let d := l - 3 * k.sqrt
    let x := a - k.sqrt
    have hd : d + 3 * k.sqrt = l := Nat.sub_add_cancel (by omega)
    have hx : x + k.sqrt = a := Nat.sub_add_cancel (by omega)
    have hv : k - k.sqrt ^ 2 ≤ 2 * k.sqrt := Nat.sub_le_iff_le_add.mpr
      (by nlinarith only [Nat.lt_succ_sqrt' k])
    have hs : 168 * k.sqrt * x + 39312 ≤ 224 * k.sqrt + 84 * (k - k.sqrt ^ 2) +
        105 * x ^ 2 + 168 * x + 4 * (slack k e - 180) ^ 2 := by
      have hsq := p.square h hd
      rw [← hd] at hsq hm
      rw [← hx] at hm
      linarith only [hm, hsq, h.slack_eq, Nat.sub_add_cancel (Nat.sqrt_le' k),
        Nat.zero_le (x * d), Nat.zero_le d]
    have ht := p.size
    have he : x = 2 := by
      by_contra! hn
      have hu : x ≤ k.sqrt := by
        have := (h.offsets h.high (p.off_peak h) (a := 40) (b := 128)
          (by decide) (by decide)).2
        have := h.full
        have := p.small
        have := p.charge h hd
        omega
      have hg : 3 ≤ x := by omega
      nlinarith only [hs, p.upper, hv, ht, hg, Nat.mul_le_mul_left k.sqrt hg,
        mul_nonneg (show 0 ≤ (x : ℤ) - 3 by omega) (show 0 ≤ (k.sqrt : ℤ) - x by omega)]
    rw [he] at hs
    exact ⟨by omega, fun _ => by nlinarith only [hs]⟩
  omega

end PositionWindow

end StabCode.Work
