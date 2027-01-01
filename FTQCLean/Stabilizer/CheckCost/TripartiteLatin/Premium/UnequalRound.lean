/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Premium.Contour

/-!
# A second square-root rounding at constant panel price

For outer parts `x-2h, x+2h`, the panel loses `2h²` positions
per list. First round `x` so the panel is slightly too large.
Then round the imbalance up to leave space for the residue.
The remaining area is now `O(b^(1/8))`.
-/

namespace Symp.Checks.TripartiteLatin

/-- Integer data on the line `5x + 6a = Y + 1`. The margin
in the third part will bound the number of internal triangles. -/
structure UnequalRound (k b x l w a h : ℕ) : Prop extends Range k b where
  balanced : quota k b ≤ 6 * b
  size : 512 ≤ x
  even : x = 2 * l
  lists : b + x = 3 * w
  price : 5 * x + 6 * a ≤ (7 * area k b).sqrt + 25
  wide : (7 * area k b).sqrt ≤ 8 * x
  margin : 2 * x + 15 * h + 9 ≤ 6 * a
  small : 2 * a ≤ x
  shift : h ≤ 5 * b.sqrt.sqrt.sqrt + 6
  room : 3 * x ^ 2 + 12 * x * a + 363 ≤ area k b + 2 * x + 12 * h ^ 2
  close : area k b + 2 * x + 12 * h ^ 2 ≤ 3 * x ^ 2 + 12 * x * a + 363 + 24 * h

namespace UnequalRound

variable {k b x l w a h Y s R f : ℕ}

private theorem first_root (he : R = (7 * f).sqrt) (ht : 4096 ≤ R)
    (hy : R + 19 ≤ Y) (hu : Y ≤ R + 24) :
    ∃ s, 384 ≤ s ∧ 8 * s ≤ R ∧ s ^ 2 ≤ 48 * R + 3117 ∧
      7 * f + s ^ 2 ≤ Y ^ 2 + 2541 ∧ Y ^ 2 + 2541 < 7 * f + (s + 1) ^ 2 := by
  have hl : R ^ 2 ≤ 7 * f := he.symm ▸ Nat.sqrt_le' _
  have hr : 7 * f < (R + 1) ^ 2 := he.symm ▸ Nat.lt_succ_sqrt' _
  let g := Y ^ 2 + 2541 - 7 * f
  have heq : g + 7 * f = Y ^ 2 + 2541 := Nat.sub_add_cancel
    (by nlinarith only [hr, Nat.pow_le_pow_left hy 2, ht])
  have hs : 384 ≤ g.sqrt := Nat.le_sqrt'.mpr
    (by nlinarith only [hr, heq, Nat.pow_le_pow_left hy 2, ht])
  have hx : g.sqrt ^ 2 ≤ 48 * R + 3117 := by
    nlinarith only [heq, hl, Nat.pow_le_pow_left hu 2, Nat.sqrt_le' g]
  have hw : 8 * g.sqrt ≤ R := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _)
    nlinarith only [hx, ht, Nat.mul_le_mul_right R ht]
  have := Nat.sqrt_le' g
  have : g < (g.sqrt + 1) ^ 2 := Nat.lt_succ_sqrt' g
  exact ⟨_, hs, hw, hx, by omega, by omega⟩

private theorem choose_width (b : ℕ) (hy : R + 19 ≤ Y)
    (hm : (Y + 1) % 6 = (4 * b) % 6) (hs : 384 ≤ s) (hw : 8 * s ≤ R) :
    ∃ x l w a, x = 2 * l ∧ b + x = 3 * w ∧ 5 * x + 6 * a = Y + 1 ∧
      7 * x + s ≤ Y + 41 ∧ Y ≤ 7 * x + s := by
  let u := (Y + 41 - s) / 14
  let l := u - (u + 2 * b) % 3
  let x := 2 * l
  have hx : 7 * x + s ≤ Y + 41 ∧ Y ≤ 7 * x + s := by unfold x l u; omega
  have he : b + x = 3 * ((b + x) / 3) := by unfold x l; omega
  exact ⟨x, l, _, (Y + 1 - 5 * x) / 6, rfl, he, by omega, hx⟩

/-- Round the remaining squared distance in steps of `84h²`.
Changing `h` affects neither the cost nor the number of endpoints. -/
private theorem second_root {d : ℕ} (hs : 384 ≤ s)
    (hd : d ≤ s) (hl : s ≤ d + 41)
    (h₁ : 7 * f + s ^ 2 ≤ Y ^ 2 + 2541) (h₂ : Y ^ 2 + 2541 < 7 * f + (s + 1) ^ 2) :
    ∃ h, 18 * h ≤ s ∧ h ≤ s.sqrt + 1 ∧
      Y ^ 2 + 2541 ≤ 7 * f + d ^ 2 + 84 * h ^ 2 ∧
      7 * f + d ^ 2 + 84 * h ^ 2 ≤ Y ^ 2 + 2541 + 168 * h := by
  let m := (Y ^ 2 + 2541 - (7 * f + d ^ 2)) / 84
  have hm : m ≤ s := by
    have hh : (s + 1) ^ 2 ≤ d ^ 2 + 84 * s + 1 := by
      nlinarith only [Nat.mul_le_mul_right s hl, Nat.mul_le_mul_right d hl, hd]
    unfold m
    omega
  have hp : 18 * (m.sqrt + 1) ≤ s := by
    by_contra! hn
    have hh : s - 18 ≤ 18 * m.sqrt := by omega
    nlinarith only [Nat.pow_le_pow_left hh 2, (Nat.sqrt_le' m).trans hm, hs,
      Nat.mul_le_mul_right s hs, congrArg (· ^ 2) (Nat.sub_add_cancel (show 18 ≤ s by omega))]
  have he := (Nat.pow_le_pow_left hd 2)
  have hx : 84 * m ≤ Y ^ 2 + 2541 - (7 * f + d ^ 2) := Nat.mul_div_le _ _
  have hu : Y ^ 2 + 2541 - (7 * f + d ^ 2) < 84 * (m + 1) := by unfold m; omega
  have := Nat.sqrt_le' m
  have : m < (m.sqrt + 1) ^ 2 := Nat.lt_succ_sqrt' m
  have : (m.sqrt + 1) ^ 2 = m.sqrt ^ 2 + 2 * m.sqrt + 1 := by nlinarith only
  exact ⟨_, hp, Nat.succ_le_succ (Nat.sqrt_le_sqrt hm), by omega, by omega⟩

private theorem small_shift (hb : 16 ≤ b.sqrt.sqrt) (hr : R ≤ 10 * b.sqrt)
    (hs : s ^ 2 ≤ 48 * R + 3117) (hh : h ≤ s.sqrt + 1) : h ≤ 5 * b.sqrt.sqrt.sqrt + 6 := by
  have hw : s ≤ 22 * b.sqrt.sqrt + 80 := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _)
    nlinarith only [hr, hs, Nat.lt_succ_sqrt' b.sqrt, Nat.zero_le b.sqrt.sqrt,
      Nat.zero_le (b.sqrt.sqrt ^ 2)]
  have hu : s.sqrt ≤ 5 * b.sqrt.sqrt.sqrt + 5 := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _)
    have hp : 4 ≤ b.sqrt.sqrt.sqrt := Nat.le_sqrt.mpr hb
    nlinarith only [hw, Nat.sqrt_le' s, Nat.lt_succ_sqrt' b.sqrt.sqrt,
      hp, Nat.mul_le_mul_right b.sqrt.sqrt.sqrt hp]
  omega

theorem choose (p : Range k b) (hq : quota k b ≤ 6 * b) (ht : 4096 ≤ (7 * area k b).sqrt) :
    ∃ x l w a h, UnequalRound k b x l w a h := by
  let R := (7 * area k b).sqrt
  have hr := p.balanced_root hq
  let j := (R + 21) / 2
  let Y := 2 * (j + (2 * b + 2 * j) % 3) - 1
  have hy : R + 19 ≤ Y ∧ Y ≤ R + 24 ∧ (Y + 1) % 6 = (4 * b) % 6 := by unfold Y j; omega
  obtain ⟨s, hs, hw, hg, h₁, h₂⟩ := first_root (f := area k b) rfl ht hy.1 hy.2.1
  obtain ⟨x, l, w, a, hl, hv, ha, hx, hu⟩ := choose_width b hy.1 hy.2.2 hs hw
  let d := Y - 7 * x
  have hd : d + 7 * x = Y := Nat.sub_add_cancel (by omega)
  obtain ⟨h, hm, hh, hf, hp⟩ := second_root hs (show d ≤ s by omega) (by omega) h₁ h₂
  have he : Y ^ 2 + 14 * x = d ^ 2 + 7 * (3 * x ^ 2 + 12 * x * a) := by
    nlinarith only [congrArg (· ^ 2) hd, congrArg (x * ·) hd, congrArg (x * ·) ha]
  change 4096 ≤ R at ht
  refine ⟨x, l, w, a, h, p, hq, ?_, hl, hv, ?_, ?_, ?_, ?_,
    small_shift p.scale.2.1 hr hg hh, ?_, ?_⟩
  all_goals omega

end UnequalRound

end Symp.Checks.TripartiteLatin
