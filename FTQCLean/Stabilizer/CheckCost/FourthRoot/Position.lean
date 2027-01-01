/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.FourthRoot.Lower
import FTQCLean.Stabilizer.CheckCost.FourthRoot.PeakHeight

/-!
# An obstruction depending on the payload, with all resources free

Write `t = ⌊√k⌋` and `u = k - t²`. At most `3t+2` rows
at the peak force a squared charge of `56t+252u` by the
edge count. At least `3t+3` force a class of size `t+2` and
a squared charge of `112t-84u` by the unit cut. The two
estimates coincide at `6u=t`. Keeping the endpoint counts
translates these estimates across the other two thirds and
reduces the additive allowance in three times the premium
from `360` to `180`.
-/

namespace StabCode.Work

variable {k e r q L B z l J : ℕ}

namespace CappedProfile

variable (h : CappedProfile k e r q L B z l J)

private theorem rounding (d : ℕ) :
    84 * (d + 128) ^ 2 ≤ (11 * d) ^ 2 + 4600000 := by
  nlinarith only [sq_nonneg ((37 : ℤ) * d - 10752)]

include h

private theorem low {j : ℕ} (hb : B ^ 2 ≤ 40 * k.sqrt) (hj : j ≤ 2)
    (hs : 800 ≤ slack k e) (hl : l ≤ 3 * k.sqrt + 2 + j) :
    56 * k.sqrt + 252 * (k - k.sqrt ^ 2) ≤ 4 * (slack k e - 180) ^ 2 + 168 * (j * k.sqrt) := by
  have he := h.slack_eq
  have hx := h.high
  let Y := 2 * slack k e - 476
  have hy : Y + 476 = 2 * slack k e := Nat.sub_add_cancel (by omega)
  have hc := Nat.sub_add_cancel (show 180 ≤ slack k e by omega)
  have ht := h.at_cap (a := 40) (b := 128) (Y := Y) hl hb (by decide) (by decide)
    (by omega) (by omega)
  nlinarith only [ht, he, hy, hs, hc, congrArg (· ^ 2) hy, Nat.sub_add_cancel (Nat.sqrt_le' k),
    congrArg (· ^ 2) hc, Nat.pow_le_pow_left hj 2, Nat.zero_le j]

private theorem large (hb : B ^ 2 ≤ 39 * k.sqrt) (hl : 3 * k.sqrt + 3 ≤ l)
    (hs : 4000 ≤ slack k e) :
    112 * k.sqrt ≤ 84 * (k - k.sqrt ^ 2) + 4 * slack k e ^ 2 := by
  obtain ⟨ha, hv⟩ := h.offsets h.high hb (a := 40) (b := 126) (by decide) (by decide)
  let d := l - 3 * k.sqrt
  let X := J + 6 * (r - l) + 132
  have hd : d + 3 * k.sqrt = l := Nat.sub_add_cancel (by omega)
  have he := h.slack_eq
  have hm := h.one_class (k.sqrt + 1) (by omega)
  have ht := h.rows
  have hh := h.full
  have hx : X + 11 * d + 324 ≤ 2 * slack k e := by
    have := h.load
    have := h.charge
    unfold X
    omega
  have ht' : J ^ 2 + 528 * B + 1464 * (r - l) ≤ X ^ 2 := by
    have := h.net
    unfold X
    nlinarith only [this, Nat.zero_le (J * (r - l)), Nat.zero_le ((r - l) ^ 2),
      Nat.zero_le (r - l)]
  have hz : (k.sqrt + 2) ^ 2 + z ^ 2 ≤ 2 * (k.sqrt + 2) * z + (d + 128) ^ 2 := by
    have := h.narrow
    nlinarith only [mul_nonneg (show 0 ≤ (d : ℤ) + 128 - (k.sqrt + 2 - (z : ℤ)) by omega)
      (show 0 ≤ (d : ℤ) + 128 + (k.sqrt + 2 - (z : ℤ)) by omega)]
  have hy : X ^ 2 + (11 * d) ^ 2 + 4600000 + 112 * slack k e ≤ 4 * slack k e ^ 2 := by
    have hn := Nat.pow_le_pow_left (show X + 11 * d ≤ 2 * slack k e - 324 by omega) 2
    have hu := Nat.sub_add_cancel (show 324 ≤ 2 * slack k e by omega)
    nlinarith only [hn, hu, congrArg (· ^ 2) hu, Nat.zero_le (X * d), hs]
  nlinarith only [hm, hl, he, hz, ht', hy, rounding d, Nat.sub_add_cancel (Nat.sqrt_le' k)]

theorem position (hk : 65536 ≤ k.sqrt) (hs : 4000 ≤ slack k e)
    (hu : slack k e ^ 2 ≤ 25 * k.sqrt) :
    min (56 * k.sqrt + 252 * (k - k.sqrt ^ 2))
      (112 * k.sqrt - 84 * (k - k.sqrt ^ 2)) ≤ 4 * slack k e ^ 2 := by
  have he : 20 * slack k e ≤ k.sqrt := by
    by_contra! hn
    nlinarith only [hu, Nat.mul_le_mul_right k.sqrt hk,
      Nat.pow_lt_pow_left hn (by decide : 2 ≠ 0), Nat.zero_le k.sqrt]
  have hb : B ^ 2 ≤ 39 * k.sqrt := by
    nlinarith only [Nat.pow_le_pow_left (h.shortfall_mass hk he) 2, hu, Nat.zero_le k.sqrt]
  by_cases hl : l ≤ 3 * k.sqrt + 2
  · have := h.low (j := 0) (by omega) (by decide) (by omega) hl
    have := Nat.pow_le_pow_left (Nat.sub_le (slack k e) 180) 2
    omega
  exact (min_le_right _ _).trans (by have := h.large hb (by omega) hs; omega)

end CappedProfile

namespace PositionWindow

variable (p : PositionWindow k e) (h : CappedProfile k e r q L B z l J)
include p h

private theorem endpoint_budget (hl : 3 * k.sqrt + 3 ≤ l) :
    560 * slack k e + J ^ 2 + 528 * B + 3816 * (r - l) ≤ 4 * (slack k e - 180) ^ 2 := by
  obtain ⟨a, hw, ha, hm⟩ := h.peak_cut
  have := (p.height h hl ha hm).1
  let X := J + 6 * (r - l) + 132
  have he : X + 610 ≤ 2 * slack k e := by
    have := h.slack_eq
    have := h.visible_peak
    have := h.rows
    unfold X
    omega
  have ht : J ^ 2 + 528 * B + 3816 * (r - l) ≤ X ^ 2 + 17172 := by
    unfold X
    nlinarith only [h.net, Nat.zero_le (J * (r - l)), sq_nonneg ((r - l : ℕ) - (31 : ℤ))]
  have hs := p.lower
  have hx := Nat.pow_le_pow_left (show X ≤ 2 * slack k e - 610 by omega) 2
  have hu := Nat.sub_add_cancel (show 610 ≤ 2 * slack k e by omega)
  have hd := Nat.sub_add_cancel (show 180 ≤ slack k e by omega)
  linarith only [ht, hx, hu, hd, congrArg (· ^ 2) hu, congrArg (· ^ 2) hd, hs]

theorem high {j : ℕ} (hj : j ≤ 2) (hc : HighCuts k e r B z l J)
    (hl : 3 * k.sqrt + 3 + j ≤ l) :
    112 * k.sqrt + 56 * (j * k.sqrt) ≤ 84 * (k - k.sqrt ^ 2) + 4 * (slack k e - 180) ^ 2 := by
  have hb := p.endpoint_budget h (by omega)
  rcases hc (by omega) with ⟨a, ha, he, hv, hm⟩ | ⟨he, ho⟩ | ho
  · obtain ⟨hx, hh⟩ := p.height h (by omega) hv hm
    rw [show j = 0 by omega, zero_mul, mul_zero, add_zero]
    exact hh ha
  · have := Nat.mul_le_mul_right k.sqrt (show j ≤ 1 by omega)
    omega
  have := Nat.mul_le_mul_right k.sqrt hj
  omega

theorem position {j : ℕ} (hj : j ≤ 2) (hc : HighCuts k e r B z l J) :
    min (56 * k.sqrt + 252 * (k - k.sqrt ^ 2) - 168 * (j * k.sqrt))
      (112 * k.sqrt + 56 * (j * k.sqrt) - 84 * (k - k.sqrt ^ 2)) ≤
      4 * (slack k e - 180) ^ 2 := by
  by_cases hl : l ≤ 3 * k.sqrt + 2 + j
  · have := h.low (p.off_peak h) hj p.lower hl
    omega
  have := p.high h hj hc (by omega)
  omega

end PositionWindow

/-- Three translated bounds. Use `j = 0, 1, 2` from left to right. -/
theorem premium_position_shift {j : ℕ} (hk : 65536 ≤ k.sqrt) (hj : j ≤ 2) :
    min (56 * k.sqrt + 252 * (k - k.sqrt ^ 2) - 168 * (j * k.sqrt))
      (112 * k.sqrt + 56 * (j * k.sqrt) - 84 * (k - k.sqrt ^ 2)) ≤
      4 * (slack k (premium k) - 180) ^ 2 := by
  by_cases hu : (slack k (premium k) - 180) ^ 2 ≤ 25 * k.sqrt
  · have hs : 800 ≤ slack k (premium k) := by
      by_contra! hn
      have := Nat.pow_lt_pow_left (Nat.add_lt_add_right hn 154) (by decide : 2 ≠ 0)
      have := premium_fourth_square k
      omega
    have p : PositionWindow k (premium k) := ⟨hk, hs, hu⟩
    obtain ⟨_, _, hb, hd, hl, hg⟩ := optimum k
    obtain ⟨_, _, _, _, _, _, _, h, hc⟩ :=
      profile_with_endpoints hb.isGeneratedBy hd hl hg (by have := Nat.sqrt_le_self k; omega)
        (by have := p.small; omega)
    exact p.position h hj hc
  omega

/-- The dependence between squares survives the optimization
over all lengths and all numbers of checks. -/
theorem premium_position (hk : 2 ^ 21 ≤ k.sqrt) :
    min (56 * k.sqrt + 252 * (k - k.sqrt ^ 2))
      (112 * k.sqrt - 84 * (k - k.sqrt ^ 2)) ≤ 4 * slack k (premium k) ^ 2 := by
  have := premium_position_shift (j := 0) (k := k) (by omega) (by decide)
  have := Nat.pow_le_pow_left (Nat.sub_le (slack k (premium k)) 180) 2
  omega

end StabCode.Work
