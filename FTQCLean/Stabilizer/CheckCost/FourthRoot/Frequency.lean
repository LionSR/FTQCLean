/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.FourthRoot.Thirds
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases

/-!
# Counting payloads above a gate threshold

Over a full square interval `t², ..., t² + 2t` there are three
intervals where demand is at least `56t+d`. The total number
of such payloads differs from `(42t-d)/21` by at most three.
The certificate only uses integer arithmetic.
-/

open Finset

namespace StabCode.Work

/-- Offsets in a square interval meeting the given excess demand. -/
def highOffsets (t d : ℕ) :=
  (range (2 * t + 1)).filter fun v => 56 * t + d ≤ positionDemand (t ^ 2 + v)

/-- The portion of the `j`-th third above the threshold. -/
def highInterval (t d j : ℕ) :=
  Icc ((d + 168 * (j * t) + 251) / 252) ((56 * t + 56 * (j * t) - d) / 84)

variable {t d i j v : ℕ}

theorem sqrt_offset (hv : v ≤ 2 * t) : (t ^ 2 + v).sqrt = t := by
  have hl : t ≤ (t ^ 2 + v).sqrt := Nat.le_sqrt'.mpr (Nat.le_add_right _ _)
  have hu : (t ^ 2 + v).sqrt < t + 1 := Nat.sqrt_lt'.mpr (by nlinarith)
  omega

namespace Thirds

variable (hd : 0 < d) (hu : d ≤ 42 * t)
include hd hu

theorem mem_interval :
    v ∈ highInterval t d j ↔ d + 168 * (j * t) ≤ 252 * v ∧ 84 * v + d ≤ 56 * t + 56 * (j * t) := by
  rw [highInterval, mem_Icc]
  omega

private theorem apart (hij : i < j) : Disjoint (highInterval t d i) (highInterval t d j) := by
  apply disjoint_left.mpr
  intro v hi hj
  have := (mem_interval hd hu).mp hi
  have := (mem_interval hd hu).mp hj
  have := Nat.mul_le_mul_right t hij
  rw [Nat.succ_mul] at this
  omega

private theorem inside (hj : j ≤ 2) (hv : v ∈ highInterval t d j) :
    v ∈ highOffsets t d := by
  obtain ⟨hl, hr⟩ := (mem_interval hd hu).mp hv
  have := Nat.mul_le_mul_right t hj
  have hm : v ≤ 2 * t := by omega
  rw [highOffsets, mem_filter, mem_range,
    demand_third (sqrt_offset hm) (j := j) (u := 3 * v - 2 * (j * t)) (by omega) (by omega)]
  omega

/-- The three intervals are disjoint above the minimum. -/
theorem offset_union :
    highOffsets t d = highInterval t d 0 ∪ highInterval t d 1 ∪ highInterval t d 2 := by
  ext v
  simp only [mem_union]
  constructor
  · intro hv
    obtain ⟨hm, hp⟩ := mem_filter.mp hv
    have hl : v ≤ 2 * t := Nat.le_of_lt_succ (mem_range.mp hm)
    have ht := sqrt_offset hl
    obtain ⟨j, u, hj, he, hw⟩ := square_third (t ^ 2 + v)
    rw [ht, Nat.add_sub_cancel_left] at he
    rw [ht] at hw
    rw [demand_third ht (j := j) (u := u) (by omega) hw] at hp
    have : v ∈ highInterval t d j := (mem_interval hd hu).mpr (by omega)
    rcases show j = 0 ∨ j = 1 ∨ j = 2 by omega with rfl | rfl | rfl <;> tauto
  rintro ((h | h) | h) <;> exact inside hd hu (by decide) h

theorem offset_card :
    #(highOffsets t d) = #(highInterval t d 0) + #(highInterval t d 1) + #(highInterval t d 2) := by
  rw [offset_union hd hu, card_union_of_disjoint (disjoint_union_left.mpr
    ⟨apart hd hu (by decide), apart hd hu (by decide)⟩), card_union_of_disjoint (apart hd hu
      (by decide))]

omit hd in
private theorem count_interval (j : ℕ) :
    42 * t ≤ 63 * #(highInterval t d j) + d + 63 ∧
    63 * #(highInterval t d j) + d ≤ 42 * t + 63 := by
  rw [highInterval, Nat.card_Icc]
  omega

end Thirds

theorem highOffsets_bounds (hu : d ≤ 42 * t) :
    42 * t ≤ 21 * #(highOffsets t d) + d + 63 ∧
    21 * #(highOffsets t d) + d ≤ 42 * t + 63 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have he : highOffsets t 0 = range (2 * t + 1) := by
      refine filter_true_of_mem fun v hv => ?_
      have := (demand_bounds (t ^ 2 + v)).1
      rwa [sqrt_offset (Nat.le_of_lt_succ (mem_range.mp hv))] at this
    rw [he, card_range]
    omega
  rw [Thirds.offset_card hd hu]
  have := Thirds.count_interval hu 0
  have := Thirds.count_interval hu 1
  have := Thirds.count_interval hu 2
  omega

/-- At demand `77t` the count is always at least `t`.
The only boundary corrections occur when `4 ∣ t`. -/
theorem highOffsets_half (ht : 0 < t) :
    #(highOffsets t (21 * t)) = t + if t % 12 = 0 then 3 else if t % 4 = 0 then 1 else 0 := by
  rw [Thirds.offset_card (by omega) (by omega)]
  simp only [highInterval, Nat.card_Icc, zero_mul, one_mul]
  generalize hr : t % 12 = r
  have hl : r < 12 := by omega
  have he : t = r + 12 * (t / 12) := by omega
  have h₄ : t % 4 = r % 4 := by omega
  rw [h₄, he]
  interval_cases r <;> norm_num <;> omega

end StabCode.Work
