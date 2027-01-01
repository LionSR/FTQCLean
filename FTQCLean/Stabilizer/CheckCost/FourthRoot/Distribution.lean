/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.FourthRoot.Frequency
import Mathlib.Data.Nat.Count
import Mathlib.Analysis.Real.Sqrt

/-!
# Distribution of the integer demand

At height `x` between 56 and 98, the certified fraction of
payloads tends to `(98-x)/42`. The error in each square
interval is bounded, so even a partial final interval only
costs order `√N` in the count up to `N`.
-/

open Filter Real Finset
open scoped Topology

namespace StabCode.Work

/-- Threshold for the position-dependent certificate. -/
abbrev highDemand (x : ℝ) (k : ℕ) : Prop := x * k.sqrt ≤ (positionDemand k : ℝ)

namespace Thirds

variable {x : ℝ} (hl : 56 ≤ x) (hu : x ≤ 98)
include hl hu

theorem count_step (t : ℕ) :
    |42 * (Nat.count (fun v => highDemand x (t ^ 2 + v)) (2 * t + 1) : ℝ) -
      (98 - x) * (2 * t + 1)| ≤ 170 := by
  let d := ⌈(x - 56) * t⌉₊
  have hd : d ≤ 42 * t := by
    unfold d
    rw [Nat.ceil_le]
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg t)]
  have he : Nat.count (fun v => highDemand x (t ^ 2 + v)) (2 * t + 1) = #(highOffsets t d) := by
    rw [Nat.count_eq_card_filter_range, highOffsets]
    apply congrArg Finset.card
    apply filter_congr
    intro v hv
    have ht : (t ^ 2 + v).sqrt = t := sqrt_offset (Nat.le_of_lt_succ (mem_range.mp hv))
    rw [highDemand, ht]
    have hh : 56 * t ≤ positionDemand (t ^ 2 + v) := by
      have hh := (demand_bounds (t ^ 2 + v)).1
      rwa [ht] at hh
    rw [add_comm (56 * t), ← Nat.le_sub_iff_add_le hh, Nat.ceil_le, Nat.cast_sub hh]
    push_cast
    constructor <;> intro h <;> linarith only [h]
  obtain ⟨ha, hb⟩ := highOffsets_bounds hd
  have ha' : 42 * (t : ℝ) ≤ 21 * #(highOffsets t d) + d + 63 := by exact_mod_cast ha
  have hb' : 21 * (#(highOffsets t d) : ℝ) + d ≤ 42 * t + 63 := by exact_mod_cast hb
  have he' : (x - 56) * t ≤ (d : ℝ) := Nat.le_ceil _
  have ht : (d : ℝ) < (x - 56) * t + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg (sub_nonneg.mpr hl) (Nat.cast_nonneg _))
  rw [he, abs_le]
  constructor <;> linarith only [ha', hb', he', ht, hl, hu]

theorem count_square (t : ℕ) :
    |42 * (Nat.count (highDemand x) (t ^ 2) : ℝ) - (98 - x) * (t : ℝ) ^ 2| ≤ 170 * (t : ℝ) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hh := count_step hl hu t
    rw [show (t + 1) ^ 2 = t ^ 2 + (2 * t + 1) by ring,
      Nat.count_add, abs_le]
    rw [abs_le] at ih hh
    push_cast
    constructor <;> linarith only [ih, hh]

/-- Explicit discrepancy for every prefix, even at a nonsquare cutoff. -/
theorem count_bound (N : ℕ) :
    |42 * (Nat.count (highDemand x) N : ℝ) - (98 - x) * N| ≤ 254 * ((N.sqrt : ℝ) + 1) := by
  let t := N.sqrt
  have ht : t ^ 2 ≤ N := Nat.sqrt_le' _
  have ht' : N ≤ (t + 1) ^ 2 := (Nat.lt_succ_sqrt' N).le
  have he : (t : ℝ) ^ 2 ≤ N := by exact_mod_cast ht
  have he' : (N : ℝ) ≤ ((t : ℝ) + 1) ^ 2 := by exact_mod_cast ht'
  have ha := (abs_le.mp (count_square hl hu t)).1
  have hb := (abs_le.mp (count_square hl hu (t + 1))).2
  push_cast at hb
  have hm := Nat.count_monotone (highDemand x)
  have hc : (Nat.count (highDemand x) (t ^ 2) : ℝ) ≤ Nat.count (highDemand x) N :=
    Nat.cast_le.mpr (hm ht)
  have hf : (Nat.count (highDemand x) N : ℝ) ≤ Nat.count (highDemand x) ((t + 1) ^ 2) :=
    Nat.cast_le.mpr (hm ht')
  have hv : 0 ≤ 98 - x := by linarith
  have hw := mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ 2 * (t : ℝ) + 1 by positivity)
  rw [abs_le]
  change -(254 * ((t : ℝ) + 1)) ≤ _ ∧ _ ≤ 254 * ((t : ℝ) + 1)
  constructor <;> linarith only [ha, hb, hc, hf, hw, mul_le_mul_of_nonneg_left he hv,
    mul_le_mul_of_nonneg_left he' hv]

theorem fraction_bound {N : ℕ} (hn : 1 ≤ N) :
    |(Nat.count (highDemand x) N : ℝ) / N - (98 - x) / 42| ≤ 13 / √(N : ℝ) := by
  have hp : (0 : ℝ) < N := by positivity
  have hs : 1 ≤ √(N : ℝ) := by simpa using sqrt_le_sqrt (show 1 ≤ (N : ℝ) by exact_mod_cast hn)
  have ht : |42 * (Nat.count (highDemand x) N : ℝ) - (98 - x) * N| ≤ 546 * √(N : ℝ) := by
    have := Real.nat_sqrt_le_real_sqrt (a := N)
    exact (count_bound hl hu N).trans (by linarith)
  have he : 13 / √(N : ℝ) * N = 13 * √(N : ℝ) := by
    rw [div_mul_eq_mul_div, div_eq_iff (by positivity), mul_assoc, Real.mul_self_sqrt hp.le]
  rw [abs_le] at ht ⊢
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hp, add_mul, neg_mul, he]
    linarith only [ht]
  rw [sub_le_iff_le_add, div_le_iff₀ hp, add_mul, he]
  linarith only [ht]

/-- Natural density of payloads passing the integer test.
This is an equality for the certificate. The optimal costs
can exceed the certified lower bounds. -/
theorem density :
    Tendsto (fun N : ℕ => (Nat.count (highDemand x) N : ℝ) / N) atTop (𝓝 ((98 - x) / 42)) := by
  have ht := (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop 13
  have ha := ht.const_sub ((98 - x) / 42)
  have hb := ht.const_add ((98 - x) / 42)
  rw [sub_zero] at ha
  rw [add_zero] at hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ha hb ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with N hn
    have := (abs_le.mp (fraction_bound hl hu hn)).1
    simp only [Function.comp_apply]
    linarith
  filter_upwards [eventually_ge_atTop 1] with N hn
  have := (abs_le.mp (fraction_bound hl hu hn)).2
  simp only [Function.comp_apply]
  linarith

end Thirds

end StabCode.Work
