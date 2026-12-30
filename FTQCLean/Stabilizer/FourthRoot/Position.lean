/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.FourthRoot.Lower
import FTQCLean.Stabilizer.FourthRoot.Shortfall

/-!
# An obstruction depending on the payload, with all resources free

Write `t = ⌊√k⌋` and `u = k - t²`. At most `3t+2` rows
at the peak force a squared charge of `56t+252u` by the
edge count. At least `3t+3` force a class of size `t+2` and
a squared charge of `112t-84u` by the unit cut. The two
estimates coincide at `6u=t`.
-/

namespace StabCode.Work

variable {k e r q L B z l J : ℕ}

namespace CappedProfile

variable (h : CappedProfile k e r q L B z l J)

private theorem rounding (d : ℕ) :
    84 * (d + 128) ^ 2 ≤ (11 * d) ^ 2 + 4600000 := by
  nlinarith only [sq_nonneg ((37 : ℤ) * d - 10752)]

include h

private theorem low (hb : B ^ 2 ≤ 39 * k.sqrt) (hl : l ≤ 3 * k.sqrt + 2) :
    56 * k.sqrt + 252 * (k - k.sqrt ^ 2) ≤ 4 * slack k e ^ 2 := by
  have he := h.slack_eq
  have hp := h.slack_ge
  have hx := h.high
  let Y := 2 * slack k e - 180
  have hy : Y + 180 = 2 * slack k e := Nat.sub_add_cancel (by omega)
  have ht := h.at_cap (a := 40) (b := 126) (Y := Y) hl hb (by decide) (by decide)
    (by omega) (by omega)
  nlinarith only [ht, he, hy, hp, congrArg (· ^ 2) hy, Nat.sub_add_cancel (Nat.sqrt_le' k)]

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
  · exact (min_le_left _ _).trans (h.low hb hl)
  exact (min_le_right _ _).trans (by have := h.large hb (by omega) hs; omega)

end CappedProfile

/-- The dependence between squares survives the optimization
over all lengths and all numbers of checks. -/
theorem premium_position (hk : 2 ^ 21 ≤ k.sqrt) :
    min (56 * k.sqrt + 252 * (k - k.sqrt ^ 2))
      (112 * k.sqrt - 84 * (k - k.sqrt ^ 2)) ≤ 4 * slack k (premium k) ^ 2 := by
  by_cases hu : slack k (premium k) ^ 2 ≤ 25 * k.sqrt
  · have hs : 4000 ≤ slack k (premium k) := by
      by_contra! hn
      have := Nat.pow_lt_pow_left (Nat.add_lt_add_right hn 154) (by decide : 2 ≠ 0)
      have := premium_fourth_square k
      omega
    have he : 11 * slack k (premium k) ≤ k.sqrt := by
      by_contra! hn
      nlinarith only [hu, Nat.mul_le_mul_right k.sqrt hk,
        Nat.pow_lt_pow_left hn (by decide : 2 ≠ 0), Nat.zero_le k.sqrt]
    obtain ⟨_, _, hb, hd, hl, hg⟩ := optimum k
    obtain ⟨_, _, _, _, _, _, _, h, _⟩ :=
      capped_profile hb.isGeneratedBy hd hl hg
        (U := _) (fun _ => Finset.card_le_univ _) (by have := Nat.sqrt_le_self k; omega) he
    exact h.position (by omega) hs hu
  omega

end StabCode.Work
