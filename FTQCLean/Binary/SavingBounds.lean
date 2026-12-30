/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.WeightFloor
import Mathlib.Data.Nat.Choose.Sum

/-!
# Two elementary estimates for the binary-layer deficit

Below the center, bound the entire deficit by a tilted count.
Above the center, first remove the total mass and first moment.
The remaining upper tail admits the same estimate tilted the
other way. Both estimates use `2k ≤ 2^k`.
-/

open Finset

namespace F2.WeightFloor

variable {r s : ℕ}

private theorem twice_le_pow (k : ℕ) : 2 * k ≤ 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rcases k with _ | k
    · decide
    rw [pow_succ]
    omega

/-- A bound on a low threshold using `(1+2)^r`. -/
theorem saving_small (hs : s ≤ r) :
    2 * 2 ^ (r - s) * saving r s ≤ 3 ^ r := by
  have he : 3 ^ r = ∑ j ∈ range (r + 1), 2 ^ (r - j) * r.choose j := by
    simpa only [one_pow, one_mul, Nat.cast_id, Nat.reduceAdd] using (add_pow (1 : ℕ) 2 r)
  rw [saving, mul_sum, he]
  refine le_trans ?_ (sum_le_sum_of_subset (range_mono (by omega : s ≤ r + 1)))
  refine sum_le_sum fun j hj => ?_
  rw [mem_range] at hj
  have hi := Nat.mul_le_mul_right (2 ^ (r - s)) (twice_le_pow (s - j))
  rw [← pow_add, show s - j + (r - s) = r - j by omega] at hi
  exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_right (r.choose j) hi)

private theorem unfolded (hs : s ≤ r) :
    saving r s = ∑ j ∈ range (r + 1), r.choose j * (s - j) := by
  refine sum_subset (range_mono (by omega : s ≤ r + 1)) fun j _ hj => ?_
  rw [Nat.sub_eq_zero_of_le (le_of_not_gt (mt mem_range.mpr hj)), mul_zero]

private theorem balance (hs : s ≤ r) :
    r * 2 ^ (r - 1) + saving r s =
      2 ^ r * s + ∑ j ∈ range (r + 1), (j - s) * r.choose j := by
  rw [← Nat.sum_range_mul_choose, unfolded hs, ← sum_add_distrib,
    ← Nat.sum_range_choose r, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  have he : j + (s - j) = s + (j - s) := by omega
  rw [mul_comm (r.choose j), ← add_mul, he, add_mul, mul_comm s]

/-- A bound on the excess over the affine part of the price,
using `(2+1)^r` and the exact first moment. -/
theorem saving_large (hs : s ≤ r) :
    2 * 2 ^ s * (r * 2 ^ (r - 1) + saving r s) ≤ 2 * 2 ^ s * (2 ^ r * s) + 3 ^ r := by
  have he : 3 ^ r = ∑ j ∈ range (r + 1), 2 ^ j * r.choose j := by
    simpa only [one_pow, mul_one, Nat.cast_id, Nat.reduceAdd] using (add_pow (2 : ℕ) 1 r)
  rw [balance hs, mul_add, he, mul_sum]
  refine Nat.add_le_add_left (sum_le_sum fun j _ => ?_) _
  rcases le_total j s with hj | hj
  · simp [Nat.sub_eq_zero_of_le hj]
  have hi := Nat.mul_le_mul_left (2 ^ s) (twice_le_pow (j - s))
  rw [← pow_add, Nat.add_sub_of_le hj] at hi
  exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_right (r.choose j) hi)

end F2.WeightFloor
