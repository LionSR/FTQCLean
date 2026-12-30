/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Productive

/-!
# Pricing the fastest clock by a single cut

New result. At the shortest possible deadline one fixed cut
certifies the full row price, including the dyadic boundary
where the optimal group can be an exact power of two. The same
cut limits how many wires one can save at every later deadline.
-/

open StabCode

namespace PauliReadout

variable {n r w T : ℕ}

/-- Row demand exactly at the last useful doubling cut. -/
def firstCopies (r w : ℕ) :=
  (w - 2 ^ (growth r + 1)) ⌈/⌉ (packedDegree r - 2)

theorem first_cut (hp : PackedWeight n r w) (hr : 8 ≤ r) (ht : firstClock r ≤ T) :
    w ≤ 2 ^ (growth r + 1) + (T - (growth r + 2)) * copiesNeeded w T := by
  obtain ⟨hw, hj⟩ := growth_suffices hp hr ht
  have hh := growth_half hr
  exact (needed_sufficient hw).trans (throughput_le_cut (copies_pos _ _) (by omega) _)

theorem first_cut_strict (hp : PackedWeight n r w) (hr : 8 ≤ r) :
    2 ^ (growth r + 1) + (packedDegree r - 2) *
      (copiesNeeded w (firstClock r) - 1) < w := by
  let c := copiesNeeded w (firstClock r)
  have hd : 5 ≤ packedDegree r := by have := degree_bounds r; omega
  obtain ⟨_, hj⟩ := growth_suffices hp hr le_rfl
  by_cases hl : 2 ^ growth r < c
  · have hu : c ≤ 2 ^ (growth r + 1) := (Nat.clog_le_iff_le_pow (by decide)).mp hj
    have hh := growth_half hr
    have he := Nat.clog_mono_right 2 (Nat.sub_le c 1)
    have hc : 1 < c := lt_of_le_of_lt (Nat.one_le_pow (growth r) 2 (by decide)) hl
    have ht := (requires_needed w (firstClock r)).throughput_lt hc
      (he.trans_lt (hj.trans_lt (by omega)))
    have hi := throughput_interval (a := c - 1) (Nat.le_sub_one_of_lt hl)
      ((Nat.sub_le _ _).trans hu) (packedDegree r - 3)
    rw [show packedDegree r - 3 + (growth r + 1) + 2 = firstClock r by
      unfold firstClock; omega, show packedDegree r - 3 + 1 = packedDegree r - 2 by omega] at hi
    exact hi.symm.trans_lt ht
  have hz := growth_ge hr
  have he : Nat.clog 2 (packedDegree r) + growth r = r - 2 := by
    unfold growth at *
    omega
  have hw := (near_weight hp).2
  rw [← he, pow_add] at hw
  have hm := (Nat.mul_le_mul_right (2 ^ growth r)
    (Nat.le_pow_clog (by decide : 1 < 2) (packedDegree r))).trans hw
  have hc : c - 1 + 1 ≤ 2 ^ growth r := by have : 0 < c := copies_pos _ _; omega
  have hu := Nat.mul_le_mul_left (packedDegree r - 2) hc
  rw [Nat.mul_add, mul_one] at hu
  conv_rhs at hu => rw [Nat.sub_mul]
  rw [pow_succ]
  unfold c at *
  omega

/-- No maximum over cuts is needed to price the fastest clock. -/
theorem firstCopies_eq (hp : PackedWeight n r w) (hr : 8 ≤ r) :
    firstCopies r w = copiesNeeded w (firstClock r) := by
  have hd : 2 < packedDegree r := by have := degree_bounds r; omega
  have ht := first_cut hp hr le_rfl
  rw [show firstClock r - (growth r + 2) = packedDegree r - 2 by unfold firstClock; omega] at ht
  unfold firstCopies
  refine le_antisymm ((ceilDiv_le_iff_le_mul (by omega)).mpr ?_) ?_
  · omega
  by_contra! h
  have hu := (ceilDiv_le_iff_le_mul (show 0 < packedDegree r - 2 by omega)).mp
    (Nat.le_sub_one_of_lt h)
  have := first_cut_strict hp hr
  omega

/-- At later clocks the earlier price still gives an affine
constraint. The loss of less than one copy is pure rounding. -/
theorem first_savings (hp : PackedWeight n r w) (hr : 8 ≤ r) (ht : firstClock r ≤ T) :
    (packedDegree r - 2) * copiesNeeded w (firstClock r) ≤
      (packedDegree r - 2) * copiesNeeded w T +
        (T - firstClock r) * copiesNeeded w T + (packedDegree r - 2) := by
  have hh := lt_of_lt_of_le (first_cut_strict hp hr) (first_cut hp hr ht)
  have hd := degree_bounds r
  rw [show T - (growth r + 2) = packedDegree r - 2 + (T - firstClock r) by
    unfold firstClock at *; omega, Nat.add_mul, Nat.mul_sub, mul_one] at hh
  omega

end PauliReadout
