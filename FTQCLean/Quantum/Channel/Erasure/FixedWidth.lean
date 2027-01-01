/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Erasure.Dispersion
import FTQCLean.Quantum.Channel.Erasure.Block

/-!
# Minimal physical width at fixed risk

Invert the position of the transition without assuming that adding a
physical use leaves the optimal fidelity unchanged. The actual minimum
is feasible and the preceding integer length is infeasible. These two
facts suffice to retain the exact coefficient of the square root.
-/

open Finset Filter Real FiniteCLT
open scoped Topology

namespace Capacity.Erasure

noncomputable section

variable {k n l : ℕ} {p ε : ℝ}

/-- Minimum physical width for a payload at fixed risk. -/
def width (k : ℕ) (p ε : ℝ) := sInf {n | k ∈ feasible n p ε}

theorem width_dyadic (k l : ℕ) (p : ℝ) : width k p (1 / 2 ^ l) = minimum k l p := rfl

theorem width_le (h : k ∈ feasible n p ε) : width k p ε ≤ n :=
  Nat.sInf_le h

theorem width_feasible (k : ℕ) (hp : 0 < p) (hp' : p < 1 / 2) (he : 0 < ε) :
    k ∈ feasible (width k p ε) p ε := by
  have ht := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  obtain ⟨l,hl⟩ := ((ht.const_div_atTop 1).eventually (gt_mem_nhds he)).exists
  obtain ⟨C,hC⟩ := minimum_valid k l hp hp'
  exact Nat.sInf_mem (s := {n | k ∈ feasible n p ε}) ⟨_,C,hC.trans hl.le⟩

theorem width_tends (hp : 0 < p) (hp' : p < 1 / 2) (he : 0 < ε) (he' : ε < 1) :
    Tendsto (fun k => width k p ε) atTop atTop := by
  refine tendsto_atTop.mpr fun m => ?_
  filter_upwards [eventually_gt_atTop ((range m).sup fun n => payload n p ε)] with k hk
  by_contra! h
  have ha := le_payload hp.le (by linarith) he' (width_feasible k hp hp' he)
  exact hk.not_ge (ha.trans (le_sup (f := fun n => payload n p ε) (mem_range.mpr h)))

private theorem ratio (hp : 0 < p) (hq : p < 1) :
    Tendsto (fun n => deviation (n - 1) p / deviation n p) atTop (𝓝 1) := by
  have ht := ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 1).const_sub 1
  have hs := ht.sqrt
  rw [sub_zero,sqrt_one] at hs
  refine hs.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hv := sqrt_pos_of_pos (mul_pos hp (sub_pos.mpr hq))
  have hn' : 0 < (n : ℝ) := by positivity
  rw [show 1 - 1 / (n : ℝ) = ((n-1 : ℕ) : ℝ) / n by
    rw [Nat.cast_sub hn,Nat.cast_one]; field_simp,
    sqrt_div (by positivity),deviation,deviation,mul_div_mul_right _ _ hv.ne']

private theorem predecessor (hn : 1 ≤ n) (k : ℕ) (hp : 0 < p) (hq : p < 1)
    {b : ℝ} (hb : position (n - 1) k p < b) :
    position n k p ≤ b * (deviation (n - 1) p / deviation n p) +
      ((1 - 2*p)/2) / deviation n p := by
  have hd := deviation_pos hn hp hq
  by_cases h : 1 < n
  · have hd' := deviation_pos (show 0 < n-1 by omega) hp hq
    have hu := (div_lt_iff₀ hd').mp hb
    rw [position,← mul_div_assoc,← add_div,div_le_div_iff_of_pos_right hd]
    unfold edge at *
    rw [Nat.cast_sub hn,Nat.cast_one] at hu
    linarith only [hu]
  have he : n = 1 := by omega
  subst n
  have ht : deviation (1-1) p = 0 := by simp [deviation]
  rw [ht,zero_div,mul_zero,zero_add,position,div_le_div_iff_of_pos_right hd,edge]
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) k]

theorem width_position (hp : 0 < p) (hp' : p < 1 / 2) (he : 0 < ε) (he' : ε < 1) :
    Tendsto (fun k => position (width k p ε) k p) atTop (𝓝 (quantile ε)) := by
  have hq : p < 1 := by linarith
  have ht := width_tends hp hp' he he'
  rw [tendsto_order]
  constructor
  · intro a ha
    filter_upwards [ht.eventually (feasible_above hp hp' he he' ha)] with k hk
    exact hk _ (width_feasible k hp hp' he)
  intro b hb
  obtain ⟨x,hx,hxb⟩ := exists_between hb
  have hh := ((ratio hp hq).const_mul x).add
    ((deviation_tends hp hq).const_div_atTop ((1 - 2*p)/2))
  rw [mul_one,add_zero] at hh
  obtain ⟨n₀,h₀⟩ := eventually_atTop.mp (feasible_of_above hp hp' he he' hx)
  filter_upwards [ht.eventually (eventually_gt_atTop n₀),
    ht.eventually (hh.eventually (gt_mem_nhds hxb))] with k hn hi
  have h : position (width k p ε - 1) k p < x := by
    by_contra! hu
    have hh := width_le (h₀ _ (by omega) _ hu)
    omega
  exact (predecessor (by omega) k hp hq h).trans_lt hi

/-- Twice the physical standard-deviation scale, expressed in terms
of the logical payload. -/
def physicalDeviation (k : ℕ) (p : ℝ) :=
  2 * deviation k p / ((1 - 2*p) * √(1 - 2*p))

/-- **Optimal fixed-error physical size.** The correction to `k/(1-2p)`
is `2 z √(kp(1-p)/(1-2p)³) + o(√k)` for the upper quantile `z`. -/
theorem width_limit (hp : 0 < p) (hp' : p < 1 / 2) (he : 0 < ε) (he' : ε < 1) :
    Tendsto (fun k => (width k p ε - (k : ℝ) / (1 - 2*p)) / physicalDeviation k p)
      atTop (𝓝 (quantile ε)) := by
  have ht := width_tends hp hp' he he'
  have hq : 0 < 1 - 2*p := by linarith
  have hv := width_position hp hp' he he'
  have hm : Tendsto (fun k : ℕ => (k : ℝ) / (width k p ε * (1 - 2*p))) atTop (𝓝 1) := by
    have hy := ((((hv.mul ((deviation_small p).comp ht)).const_mul 2).div_const
      (1 - 2*p)).const_sub 1)
    rw [mul_zero,mul_zero,zero_div,sub_zero] at hy
    refine hy.congr' ?_
    filter_upwards [ht.eventually (eventually_gt_atTop 0)] with k hk
    have hd := deviation_pos hk hp (by linarith)
    simp only [Function.comp_apply,position_eq]
    field_simp
    ring
  have hh := hv.div hm.sqrt (by simp)
  rw [sqrt_one,div_one] at hh
  refine hh.congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 0),eventually_gt_atTop 0] with k hn hk
  have h₁ : 0 < 1 - p := by linarith
  simp only [Pi.div_apply,position_eq,physicalDeviation,deviation]
  rw [sqrt_div (by positivity),sqrt_mul (x := (width k p ε : ℝ)) (by positivity)]
  field_simp

end

end Capacity.Erasure
