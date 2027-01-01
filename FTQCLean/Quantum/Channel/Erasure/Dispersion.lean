/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Erasure.CDF
import FTQCLean.Quantum.Channel.Erasure.Optimum

/-!
# Optimal fixed-error payload of the quantum erasure channel

For every fixed error in `(0,1)` the capacity line has a correction of
`2 √(n p (1-p))` times the upper Gaussian quantile. The two uniform
threshold statements also let us minimize length instead of maximizing
payload. Neither direction assumes a maximizing decoder at fixed size.
-/

open Finset Filter Real FiniteCLT
open scoped Topology

namespace Capacity.Erasure

open ErasurePair

noncomputable section

variable {p ε a b : ℝ}

theorem deviation_small (p : ℝ) :
    Tendsto (fun n : ℕ => deviation n p / n) atTop (𝓝 0) := by
  have ht := (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    |>.const_div_atTop (√(p * (1-p)))
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [deviation,Function.comp_apply]
  field_simp
  rw [sq_sqrt (by positivity)]

theorem deviation_tends (hp : 0 < p) (hp' : p < 1) :
    Tendsto (fun n => deviation n p) atTop atTop :=
  (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).atTop_mul_const
    (sqrt_pos_of_pos (mul_pos hp (sub_pos.mpr hp')))

/-- At every sufficiently large length, a feasible code must be on
the correct side of any position below the target quantile. -/
theorem feasible_above (hp : 0 < p) (hp' : p < 1 / 2)
    (he : 0 < ε) (he' : ε < 1) (ha : a < quantile ε) :
    ∀ᶠ n in atTop, ∀ k ∈ feasible n p ε, a < position n k p := by
  obtain ⟨x,hax,hx⟩ := exists_between ha
  have hu := upper_strict hx
  rw [quantile_spec he he'] at hu
  have hq : p < 1 := by linarith
  have ht := (tail_standard hp hq x).sub ((price_tends hp hp').const_div_atTop 3).sqrt
  rw [sqrt_zero,sub_zero] at ht
  have hs := (shift_small hp hp').eventually
    (gt_mem_nhds (sub_pos.mpr hax))
  filter_upwards [eventually_gt_atTop 0,ht.eventually (lt_mem_nhds hu),hs] with n hn ht' hs'
  rintro k ⟨C,hC⟩
  by_contra! hh
  have hd := deviation_pos hn hp hq
  have hb := (div_le_iff₀ hd).mp hh
  have hg := (div_lt_iff₀ hd).mp hs'
  have hc : edge n k + shift p n ≤ n * p + x * deviation n p := by
    linarith only [hb,hg]
  exact ht'.not_ge ((sub_le_sub_right (tail_antitone n hp.le hq.le hc) _).trans
    ((error_lower_code C hn hp hp').trans hC))

private theorem positive_threshold (hp : 0 < p) (x : ℝ) :
    ∀ᶠ n : ℕ in atTop, 0 < n * p + x * deviation n p := by
  have ht := ((deviation_small p).const_mul x).const_add p
  rw [mul_zero,add_zero] at ht
  filter_upwards [eventually_gt_atTop 0,ht.eventually (lt_mem_nhds hp)] with n hn hi
  have he := mul_pos (by positivity : 0 < (n : ℝ)) hi
  rw [mul_add,mul_left_comm _ x,mul_div_cancel₀ _ (by positivity)] at he
  exact he

/-- At every sufficiently large length, every integer payload on
the safe side of an upper quantile buffer can actually be encoded. -/
theorem feasible_of_above (hp : 0 < p) (hp' : p < 1 / 2)
    (he : 0 < ε) (he' : ε < 1) (hb : quantile ε < b) :
    ∀ᶠ n in atTop, ∀ k, b ≤ position n k p → k ∈ feasible n p ε := by
  obtain ⟨x,hx,hxb⟩ := exists_between hb
  have hu := upper_strict hx
  rw [quantile_spec he he'] at hu
  have hq : p < 1 := by linarith
  have ht := (tail_standard hp hq x).add ((price_tends hp hp').const_div_atTop 1)
  rw [add_zero] at ht
  have hs := (shift_small hp hp').eventually (gt_mem_nhds (sub_pos.mpr hxb))
  filter_upwards [eventually_gt_atTop 0,ht.eventually (gt_mem_nhds hu),hs,
    positive_threshold hp x] with n hn ht' hs' hx'
  intro k hh
  have hd := deviation_pos hn hp hq
  have ha := (le_div_iff₀ hd).mp hh
  have hg := (div_lt_iff₀ hd).mp hs'
  have hc : n * p + x * deviation n p ≤ edge n k - shift p n := by linarith only [ha,hg]
  obtain ⟨h₁,h₂⟩ := price_bounds hn hp hp'
  have hr : 0 ≤ shift p n := div_nonneg
    ((log_pos (h₁.trans_le h₂)).le.trans (log_le_slack hn hp hp' _))
      (mul_nonneg (by norm_num) (log_pos (by norm_num)).le)
  have hk : k ≤ n := by
    unfold edge at hc
    exact Nat.cast_le (α := ℝ) |>.mp <| by linarith only [hc,hx',hr]
  obtain ⟨C,hC⟩ := error_upper_code hn hk hp hp'
  exact ⟨C,hC.trans ((add_le_add_left (tail_antitone n hp.le hq.le hc) _).trans ht'.le)⟩

/-- **Fixed-error dispersion for the optimal payload.**
Equivalently, `k* = n(1-2p) - 2 √(np(1-p)) z + o(√n)`. -/
theorem payload_limit (hp : 0 < p) (hp' : p < 1 / 2) (he : 0 < ε) (he' : ε < 1) :
    Tendsto (fun n => position n (payload n p ε) p) atTop (𝓝 (quantile ε)) := by
  have hq : p < 1 := by linarith
  rw [tendsto_order]
  constructor
  · intro a ha
    filter_upwards [feasible_above hp hp' he he' ha] with n hi
    exact hi _ (attained n hp.le hq.le he.le he')
  intro b hb
  obtain ⟨x,hx,hxb⟩ := exists_between hb
  have ht := (deviation_tends hp hq).const_div_atTop (1/2)
  filter_upwards [feasible_of_above hp hp' he he' hx,
    ht.eventually (gt_mem_nhds (sub_pos.mpr hxb))] with n hi hj
  have hh : position n (payload n p ε + 1) p < x := by
    by_contra! h
    exact (Nat.lt_succ_self _).not_ge (le_payload hp.le hq.le he' (hi _ h))
  have hg : position n (payload n p ε) p =
      position n (payload n p ε + 1) p + 1 / 2 / deviation n p := by
    unfold position edge
    push_cast
    ring
  rw [hg]
  linarith only [hh,hj]

end

end Capacity.Erasure
