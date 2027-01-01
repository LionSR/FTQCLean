/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.FourthRoot.Cap

/-!
# Off-peak mass when a growing number of layers is saved

For a cap `3t-m` with `t = ⌊√k⌋`, the squared price correction
is of order `(m+1)t`. First bound the total excess away from
the peak by `11/10` of the slack. This keeps both the moment
and cut deficits linear in `m+1`.
-/

namespace StabCode.Work

variable {k e r q L B z l J m : ℕ}

namespace CappedProfile

variable (h : CappedProfile k e r q L B z l J)
include h

/-- A uniform concentration estimate throughout the smaller clock window. -/
theorem shortfall_mass (hk : 65536 ≤ k.sqrt) (hs : 20 * slack k e ≤ k.sqrt) :
    10 * B ≤ 11 * slack k e := by
  let s := slack k e
  have ht := h.slack_eq
  have hm := h.off_peak
  have hp := h.slack_ge
  have he := (h.concentrated_regime h.high).1
  have hb := (h.rigidity h.high).2.1
  have hx : 9 * (e + 3) ^ 2 + 1564 * e ≤ 529 * k + 46 * k.sqrt * s + s ^ 2 := by
    unfold s
    nlinarith only [ht, congrArg (· ^ 2) ht, hp, he, hk, Nat.sqrt_le' k]
  by_contra! hn
  have hy : 70 * (10 * B + 11 * s) ≤ 60 * (e + 3) := by unfold s; omega
  have hu : 0 ≤ ((10 : ℤ) * B - 11 * s) * (60 * (e + 3) - 70 * (10 * B + 11 * s)) :=
    mul_nonneg (by unfold s; omega) (by omega)
  have hw : 46 * k.sqrt * s + s ^ 2 + 70 * B ^ 2 ≥ 6 * (e + 3) * B := by
    linarith only [hm, hx]
  unfold s at *
  nlinarith only [hu, hw, hp, Nat.mul_le_mul_right (slack k e) hs,
    Nat.mul_le_mul_right (slack k e) hk, congrArg (· * slack k e) ht,
    Nat.zero_le (slack k e ^ 2)]

theorem shortfall_test (hk : 65536 * (m + 2) ≤ k.sqrt) (hl : l ≤ 3 * k.sqrt - m)
    (hs : slack k e ^ 2 ≤ (232 + 42 * m) * k.sqrt) :
    let U := 3 * k.sqrt - m
    let Y := 2 * slack k e + 74 * m - 158
    252 * k + 1848 * U ≤ 28 * U ^ 2 + Y ^ 2 + 36 * Y + 672 * e + 8668 := by
  have hu : 20 * slack k e ≤ k.sqrt := by
    by_contra! hn
    have hz : 400 * (232 + 42 * m) ≤ k.sqrt := by omega
    nlinarith only [hs, Nat.mul_le_mul_right k.sqrt hz,
      Nat.pow_lt_pow_left hn (by decide : 2 ≠ 0)]
  have hb : B ^ 2 ≤ (289 + 52 * m) * k.sqrt := by
    have hm := h.shortfall_mass (by omega) hu
    nlinarith only [Nat.pow_le_pow_left hm 2, hs, Nat.zero_le k.sqrt,
      Nat.zero_le (m * k.sqrt)]
  have he := h.slack_eq
  have hp := h.slack_ge
  apply h.at_cap (a := 82 + 9 * m) (b := 298 + 36 * m) hl hb
  · linarith only [Nat.zero_le m]
  · linarith only [Nat.zero_le m]
  · omega
  omega

end CappedProfile

end StabCode.Work
