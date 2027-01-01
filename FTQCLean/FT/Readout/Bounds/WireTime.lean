/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Bounds.FirstWidth
import FTQCLean.FT.Readout.Bounds.PackedCurve

/-!
# The fastest saturated clock also minimizes wire-time

New result in the direct readout model. Charge one unit per
allocated physical qubit per two-qubit layer, including the data.
Slowing down can save control wires, but the resulting reduction
in cost cannot make up for holding the data longer. A strict
integer gap holds at every later deadline, even with arbitrary
choice of code and redundant measurements.
-/

open StabCode

namespace PauliReadout

variable {n r w T A G : ℕ}

private theorem length_square (hp : PackedWeight n r w) (hr : 16 ≤ r) :
    80 * r ^ 2 ≤ n := by
  suffices 240 * r ^ 2 + 8 ≤ 2 ^ r by have := hp.size; omega
  clear hp
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ r hr ih =>
    rw [pow_succ 2]
    nlinarith

private theorem first_ratio (hp : PackedWeight n r w) (hr : 16 ≤ r) :
    32 * (r * copiesNeeded w (firstClock r) + r * firstClock r) ≤ 31 * n := by
  let c := copiesNeeded w (firstClock r)
  have hd := degree_bounds r
  have hh : 4 * r ≤ 5 * (packedDegree r - 2) := by omega
  have hc : 4 * r * (c - 1) ≤ 5 * w := by
    apply (Nat.mul_le_mul_right _ hh).trans
    rw [mul_assoc]
    exact Nat.mul_le_mul_left 5 (le_trans (Nat.le_add_left _ _)
      (first_cut_strict hp (by omega)).le)
  have ht : r * firstClock r ≤ 2 * r ^ 2 := by
    have hu : firstClock r ≤ 2 * r := by unfold firstClock growth; omega
    exact (Nat.mul_le_mul_left r hu).trans_eq (by ring)
  have hm := length_square hp hr
  have hn : 16 * r ≤ r ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right r hr
  have hw := hp.weight
  rw [Nat.mul_sub, mul_one, mul_assoc] at hc
  unfold c at hc
  omega

/-- Guaranteed increase per layer, after paying for rounding. -/
def wireSlope (n r w : ℕ) :=
  n - (r * firstCopies r w + r * firstClock r)

theorem wireSlope_pos (hp : PackedWeight n r w) (hr : 16 ≤ r) :
    0 < wireSlope n r w ∧ n ≤ 32 * wireSlope n r w := by
  unfold wireSlope
  rw [firstCopies_eq hp (by omega)]
  have := hp.length
  have := first_ratio hp hr
  omega

/-- Even at the smallest rank, the duration beyond the first
cut is at least half the full duration. -/
private theorem half_clock (hr : 16 ≤ r) :
    firstClock r ≤ 2 * (packedDegree r - 2) := by
  have := degree_bounds r
  have h := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr
    (show 2 ^ 3 < packedDegree r by omega)
  unfold firstClock growth
  omega

private theorem clock_balance {L T y c b : ℕ} (ht : L < T) (hl : L ≤ 2 * y)
    (hb : b ≤ c) (hs : y * c ≤ y * b + (T - L) * b + y) :
    L * c ≤ T * b + (T - L) * (c + L) := by
  have hm := Nat.mul_le_mul_left (T - L) hb
  have hv := Nat.mul_le_mul_right L (show 1 ≤ T - L by omega)
  have hi : L * c ≤ L * b + 2 * ((T - L) * b) + L := by
    by_cases h : c ≤ b + 1
    · have := Nat.mul_le_mul_left L h
      rw [Nat.mul_add, mul_one] at this
      omega
    have hu := Nat.mul_le_mul_right (c - (b + 1)) hl
    have he := Nat.sub_add_cancel (show b + 1 ≤ c by omega)
    have ht₁ := congrArg (L * ·) he
    have ht₂ := congrArg (y * ·) he
    nlinarith only [hu, ht₁, ht₂, hs]
  rw [Nat.mul_add]
  have he : T * b = L * b + (T - L) * b := by
    rw [← Nat.add_mul, Nat.add_sub_of_le ht.le]
  omega

/-- Minimum physical-wire layers including the control registers. -/
def wireTime (n r w : ℕ) := (n + r * firstCopies r w) * firstClock r

theorem wireTime_gap (hp : PackedWeight n r w) (hr : 16 ≤ r)
    (h : Direct n (n - r) A G T) :
    wireTime n r w + (T - firstClock r) * wireSlope n r w ≤ (n + A) * T := by
  obtain ⟨ht, ha, _⟩ := (exact_budgets hp hr).mp h
  change r * copiesNeeded w T ≤ A at ha
  unfold wireTime wireSlope
  rw [firstCopies_eq hp (by omega)]
  rcases ht.eq_or_lt with he | hh
  · subst T
    simpa only [Nat.sub_self, zero_mul, add_zero] using
      Nat.mul_le_mul_right (firstClock r) (Nat.add_le_add_left ha n)
  have hb := copies_deadline (growth_suffices hp (by omega) le_rfl).1 ht
  have hm := clock_balance hh (half_clock hr) hb (first_savings hp (by omega) ht)
  have hu := Nat.mul_le_mul_left r hm
  have hx : r * copiesNeeded w (firstClock r) + r * firstClock r ≤ n := by
    have := first_ratio hp hr
    omega
  have he := congrArg ((T - firstClock r) * ·) (Nat.sub_add_cancel hx)
  have hi : (T - firstClock r) * n + firstClock r * n = T * n := by
    rw [← Nat.add_mul, Nat.sub_add_cancel ht]
  nlinarith only [hu, he, hi, Nat.mul_le_mul_right T ha]

/-- The first point is attainable on both hardware budgets. -/
theorem first_plan (hp : PackedWeight n r w) (hr : 16 ≤ r) :
    Direct n (n - r) (r * firstCopies r w) (r * (w + (firstCopies r w - 1))) (firstClock r) := by
  rw [firstCopies_eq hp (by omega)]
  exact exact_clock hp hr le_rfl

/-- The only minimizing depth and control count. -/
theorem wireTime_eq_iff (hp : PackedWeight n r w) (hr : 16 ≤ r)
    (h : Direct n (n - r) A G T) :
    (n + A) * T = wireTime n r w ↔ T = firstClock r ∧ A = r * firstCopies r w := by
  constructor
  · intro he
    have hg := wireTime_gap hp hr h
    rw [he] at hg
    have ht := (exact_budgets hp hr).mp h |>.1
    have hz : (T - firstClock r) * wireSlope n r w = 0 := by omega
    have := (mul_eq_zero.mp hz).resolve_right (wireSlope_pos hp hr).1.ne'
    obtain rfl : T = firstClock r := by omega
    have hh : 0 < firstClock r := lt_of_lt_of_le (by omega) (growth_half (by omega)).2
    exact ⟨rfl, Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_right hh he)⟩
  rintro ⟨rfl, rfl⟩
  rfl

/-- **Minimum wire-time budget**, allowing every direct circuit. -/
theorem wireTime_iff (hp : PackedWeight n r w) (hr : 16 ≤ r) (V : ℕ) :
    (∃ A G T, Direct n (n - r) A G T ∧ (n + A) * T ≤ V) ↔ wireTime n r w ≤ V := by
  constructor
  · rintro ⟨_, _, _, hx, hv⟩
    exact (Nat.le_add_right _ _).trans ((wireTime_gap hp hr hx).trans hv)
  intro hv
  exact ⟨_, _, _, first_plan hp hr, hv⟩

open Filter Topology

namespace Saturated

/-- **Optimal leading wire-time** for the whole register. -/
theorem wire_limit :
    Tendsto (fun r => (wireTime (packedLength r) r (packedWeight r) : ℝ) /
      ((r : ℝ) * packedLength r)) atTop (𝓝 (7 / 2)) := by
  have hh := (fastest_curve.1.const_add 1).mul first_limit
  norm_num at hh
  refine hh.congr' ?_
  filter_upwards [eventually_ge_atTop 16] with r hr
  have hp := packed_parameters (by omega : 4 ≤ r)
  have hn : 0 < packedLength r := lt_of_lt_of_le (by decide) hp.length
  have hr' : 0 < r := by omega
  rw [width_eq hr le_rfl, wireTime, firstCopies_eq hp (by omega)]
  push_cast
  field_simp

end Saturated

end PauliReadout
