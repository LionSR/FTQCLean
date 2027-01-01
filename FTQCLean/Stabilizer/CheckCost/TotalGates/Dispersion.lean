/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Tactic.Linarith

/-!
# Excluding a diffuse distribution at a small total gate count

Here `q` is the visible dimension, `L` the largest load,
`B` the remaining excess and `X` its largest summand. The
bounds are homogeneous. All four quantities are multiplied by
1000 to use integer endpoints for the intervals in the proof.
-/

namespace StabCode.Work.TotalGates

/-- Upper bound for a convex quadratic from its two endpoints. -/
private theorem endpoints {a b x w c M : ℤ} (hab : a < b) (ha : a ≤ x) (hb : x ≤ b)
    (hl : a ^ 2 + (w - a) * (w - a - c) < M) (hu : b ^ 2 + (w - b) * (w - b - c) < M) :
    x ^ 2 + (w - x) * (w - x - c) < M := by
  have hx := mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr ha)
  have hm := mul_nonneg (sub_nonneg.mpr hab.le) hx
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr hab.le)
  rcases ha.eq_or_lt with rfl | h
  · exact mul_lt_mul_of_pos_left hl (sub_pos.mpr hab)
  linarith only [hm, mul_lt_mul_of_pos_left hu (sub_pos.mpr h),
    mul_le_mul_of_nonneg_left hl.le (sub_nonneg.mpr hb)]

/-- Only the necessary inequalities from the two-site count. -/
structure Distribution (t q L B X : ℤ) : Prop where
  size : 0 < t
  active : 0 ≤ X
  peak : X ≤ L
  total : X ≤ B
  load : L ≤ q
  work : 5 * q + 2 * (L + B) ≤ 21420 * t
  capacity : 6000000 * t ^ 2 ≤ q ^ 2
  capped : 9000000 * t ^ 2 ≤ L * (L + B)
  other : 9000000 * t ^ 2 ≤ L ^ 2 + X * B
  joint : 882000000 * t ^ 2 + (7 * q - 3 * X) ^ 2 ≤
    147 * q ^ 2 + 98 * (B - X) ^ 2

namespace Distribution

variable {t q L B X : ℤ} (h : Distribution t q L B X)
include h

private theorem min_load {w l : ℤ} (hw : L + B ≤ w * t) (hl : w * l < 9000000) :
    l * t ≤ L := by
  have hh := mul_le_mul_of_nonneg_left hw (h.active.trans h.peak)
  have hp : 0 < w * t := by
    by_contra! hn
    nlinarith only [h.capped, hh, mul_nonpos_of_nonneg_of_nonpos (h.active.trans h.peak) hn,
      sq_pos_of_pos h.size]
  apply le_of_mul_le_mul_left _ hp
  nlinarith only [h.capped, hh, mul_le_mul_of_nonneg_right hl.le (sq_nonneg t)]

/-- Bound the excess after deleting the two largest sites. -/
private theorem remainder {w l u c : ℤ} (hw : L + B ≤ w * t) (hu : q ≤ u * t)
    (hl : l * t ≤ L) (hlu : l < u)
    (ha : l ^ 2 + (w - l) * (w - l - c) < 9000000)
    (hb : u ^ 2 + (w - u) * (w - u - c) < 9000000) :
    B - X ≤ c * t := by
  by_contra! hn
  have hh := endpoints (x := L) (w := w * t) (c := c * t) (M := 9000000 * t ^ 2)
    (mul_lt_mul_of_pos_right hlu h.size) hl (h.load.trans hu)
    (by nlinarith only [mul_lt_mul_of_pos_right ha (sq_pos_of_pos h.size)])
    (by nlinarith only [mul_lt_mul_of_pos_right hb (sq_pos_of_pos h.size)])
  have hv : X * B ≤ (w * t - L - c * t) * (w * t - L) :=
    mul_le_mul (by linarith) (by linarith) (h.active.trans h.total)
      (by linarith only [h.active, hw, hn])
  linarith only [h.other, hv, hh]

private theorem rule_out {w l u c x : ℤ} (hw : L + B ≤ w * t) (hu : q ≤ u * t)
    (hl : w * l < 9000000) (hlu : l < u) (hxu : x ≤ u)
    (hx : w ≤ 2 * x ∨ w ≤ l + x)
    (ha : l ^ 2 + (w - l) * (w - l - c) < 9000000)
    (hb : u ^ 2 + (w - u) * (w - u - c) < 9000000)
    (ht : 147 * u ^ 2 + 98 * c ^ 2 < 882000000 + (7 * u - 3 * x) ^ 2) :
    False := by
  have hp := h.min_load hw hl
  have hr := h.remainder hw hu hp hlu ha hb
  have hx' : X ≤ x * t := by
    rcases hx with hx | hx
    · linarith only [hw, h.total, h.peak, mul_le_mul_of_nonneg_right hx h.size.le]
    linarith only [hw, h.total, hp, mul_le_mul_of_nonneg_right hx h.size.le]
  have h₁ : q ^ 2 ≤ (u * t) ^ 2 := pow_le_pow_left₀
    ((h.active.trans h.peak).trans h.load) hu 2
  have h₂ : (B - X) ^ 2 ≤ (c * t) ^ 2 := pow_le_pow_left₀ (sub_nonneg.mpr h.total) hr 2
  have h₃ := mul_le_mul_of_nonneg_right hu h.active
  have h₄ := mul_nonneg (sub_nonneg.mpr hx')
    (show 0 ≤ 42 * (u * t) - 9 * (X + x * t) by
      linarith only [hx', h.active, mul_le_mul_of_nonneg_right hxu h.size.le])
  nlinarith only [h.joint, h₁, h₂, h₃, h₄, mul_lt_mul_of_pos_right ht (sq_pos_of_pos h.size)]

/-- Six adjacent intervals of possible visible dimensions.
The two-site estimate rules out each of them. -/
theorem many_rows : 2672 * t < q := by
  have hq : 2448 * t ≤ q := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) ((h.active.trans h.peak).trans h.load)
    nlinarith only [h.capacity, sq_nonneg t]
  have h₁ : 2515 * t < q := by
    by_contra! hu
    apply h.rule_out (w := 4590) (l := 1960) (x := 2295) (c := 790)
      (by linarith only [h.work, hq]) hu <;> decide
  have h₂ : 2575 * t < q := by
    by_contra! hu
    apply h.rule_out (w := 4423) (l := 2030) (x := 2212) (c := 570)
      (by linarith only [h.work, h₁, h.size]) hu <;> decide
  have h₃ : 2615 * t < q := by
    by_contra! hu
    apply h.rule_out (w := 4273) (l := 2100) (x := 2137) (c := 360)
      (by linarith only [h.work, h₂, h.size]) hu <;> decide
  have h₄ : 2642 * t < q := by
    by_contra! hu
    apply h.rule_out (w := 4173) (l := 2150) (x := 2023) (c := 220)
      (by linarith only [h.work, h₃, h.size]) hu <;> decide
  have h₅ : 2660 * t < q := by
    by_contra! hu
    apply h.rule_out (w := 4105) (l := 2190) (x := 1915) (c := 120)
      (by linarith only [h.work, h₄]) hu <;> decide
  by_contra! hu
  apply h.rule_out (w := 4060) (l := 2210) (x := 1850) (c := 50)
    (by linarith only [h.work, h₅]) hu <;> decide

/-- A cheap schedule must concentrate its excess on one site.
Use the visible dimension to exclude a large remainder and
then the work inequality with `q ≥ L` for the middle range. -/
theorem concentrated : B < 250 * t := by
  have hw : L + B ≤ 4030 * t := by linarith only [h.work, h.many_rows]
  have hl : 2220 * t ≤ L := h.min_load hw (by decide)
  have hb : 0 ≤ B := h.active.trans h.total
  have hm : 9000000 * t ^ 2 ≤ L ^ 2 + B ^ 2 := by
    linarith only [h.other, mul_le_mul_of_nonneg_right h.total hb]
  have hu : B ≤ 1360 * t := by
    by_contra! hh
    have hx := endpoints (x := L) (a := 2220 * t) (b := 2670 * t) (w := 4030 * t)
      (c := 0) (M := 9000000 * t ^ 2) (by linarith only [h.size]) hl
      (by linarith only [hh, hw]) (by nlinarith only [sq_pos_of_pos h.size])
      (by nlinarith only [sq_pos_of_pos h.size])
    have hB := pow_le_pow_left₀ hb (show B ≤ 4030 * t - L by linarith only [hw]) 2
    linarith only [hx, hB, hm]
  by_contra! hn
  have hh : 7 * L ≤ 21420 * t - 2 * B := by linarith only [h.work, h.load]
  have hs := pow_le_pow_left₀ (show 0 ≤ 7 * L by linarith only [hl, h.size]) hh 2
  have hc := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hn)
  nlinarith only [hs, hc, hm, mul_le_mul_of_nonneg_right hn h.size.le, sq_pos_of_pos h.size]

end Distribution

end StabCode.Work.TotalGates
