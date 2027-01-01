/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Erasure.Trim

/-!
# An explicit sub-Gaussian-scale correction for erasure thresholds

Fix `0<p<1/2` and the local dimension `d`. The interpolation cost can
be made of order `1/√n` by shifting the Singleton cutoff by
`O((log n)²)` log-dimension units. In particular, the shift is
negligible on the scale of binomial fluctuations.
-/

open Finset Filter Real DiskSampling
open scoped Topology

namespace Capacity.ErasurePair

noncomputable section

variable {p : ℝ} {n : ℕ}

/-- A convenient homogeneous upper bound on the price of a sample. -/
def price (p : ℝ) (n : ℕ) := (16 * exp 1 / probOdds p) * n

theorem price_bounds (hn : 0 < n) (hp : 0 < p) (hp' : p < 1 / 2) :
    1 < factor (segmentWidth p n) ∧ factor (segmentWidth p n) ≤ price p n := by
  have hr := probOdds_pos hp (by linarith)
  refine ⟨factor_gt_one (width_pos hp hp' _) (by
    linarith only [right_le hp hp' n,probOdds_lt_one hp']),?_⟩
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  unfold price factor segmentWidth
  field_simp
  linarith

/-- Shift in natural log dimension. -/
def slack (p : ℝ) (d n : ℕ) :=
  d + (log (price p n) / (-log (probOdds p)) + 2) * log (price p n)

theorem log_le_slack (hn : 0 < n) (hp : 0 < p) (hp' : p < 1 / 2) (d : ℕ) :
    log (price p n) ≤ slack p d n := by
  obtain ⟨h₁,h₂⟩ := price_bounds hn hp hp'
  have hf := log_pos (h₁.trans_le h₂)
  have hr := neg_pos.mpr (log_neg (probOdds_pos hp (by linarith)) (probOdds_lt_one hp'))
  exact (le_mul_of_one_le_left hf.le (by
    linarith [show 0 < log (price p n) / (-log (probOdds p)) by positivity] :
      1 ≤ log (price p n) / (-log (probOdds p)) + 2)).trans
        (le_add_of_nonneg_left (Nat.cast_nonneg d))

/-- Select the interpolation resolution as a function of block length. -/
theorem penalty_le (hn : 0 < n) (hp : 0 < p) (hp' : p < 1 / 2) (d : ℕ) :
    ∃ j, 0 < j ∧ penalty p n d j (slack p d n) ≤ 3 / price p n := by
  obtain ⟨h₁,h₂⟩ := price_bounds hn hp hp'
  have hf := log_pos (h₁.trans_le h₂)
  have hf' := zero_lt_one.trans (h₁.trans_le h₂)
  have hr' := probOdds_pos hp (by linarith)
  have hr := neg_pos.mpr (log_neg hr' (probOdds_lt_one hp'))
  let x := log (price p n) / (-log (probOdds p))
  let j := ⌊x⌋₊ + 1
  have hx : 0 ≤ x := by unfold x; positivity
  have hj : x < j := by unfold j; push_cast; exact Nat.lt_floor_add_one x
  have hj' : (j : ℝ) ≤ x + 1 := by
    unfold j
    push_cast
    exact add_le_add_left (Nat.floor_le hx) 1
  have hu : probOdds p ^ j ≤ exp (-log (price p n)) := by
    have he := (div_lt_iff₀ hr).mp hj
    rw [← exp_log (by positivity : 0 < probOdds p ^ j),log_pow,exp_le_exp]
    linarith only [he]
  have hv : factor (segmentWidth p n) ^ j * exp (d - slack p d n) ≤ exp (-log (price p n)) := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_lt_one.trans h₁).le h₂ j)
      (exp_pos _).le).trans ?_
    rw [← exp_log (by positivity : 0 < price p n ^ j),log_pow,← Real.exp_add,exp_le_exp]
    unfold slack
    unfold x at hj'
    linarith only [mul_le_mul_of_nonneg_right hj' hf.le]
  rw [exp_neg,exp_log hf'] at hu hv
  refine ⟨j,Nat.succ_pos _,?_⟩
  rw [penalty,div_eq_mul_inv]
  linarith only [hu,hv]

/-- All codes obey this finite high-loss converse. -/
theorem shifted_tail {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {M : ℕ}
    (C : CapacityCode (erasureChannel α p) n M)
    (hn : 0 < n) (hp : 0 < p) (hp' : p < 1 / 2) :
    (∑ S : Finset (Fin n) with beyond (Fintype.card α) n M
      (slack p (Fintype.card α) n) S, erasureWeight p S) -
      √(3 / price p n) ≤ 1 - C.fidelity := by
  obtain ⟨j,hj,he⟩ := penalty_le hn hp hp' (Fintype.card α)
  exact (sub_le_sub_left (sqrt_le_sqrt he) _).trans (tail_sub_le C hn hp hp' hj _)

theorem price_tends (hp : 0 < p) (hp' : p < 1 / 2) :
    Tendsto (price p) atTop atTop := by
  have := probOdds_pos hp (by linarith)
  exact tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)

theorem slack_small (hp : 0 < p) (hp' : p < 1 / 2) (d : ℕ) :
    Tendsto (fun n : ℕ => slack p d n / √n) atTop (𝓝 0) := by
  let b := 16 * exp 1 / probOdds p
  let v := -log (probOdds p)
  have hb : 0 < b := div_pos (by positivity) (probOdds_pos hp (by linarith))
  have hs := Real.tendsto_sqrt_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have h₀ := hs.const_div_atTop ((d : ℝ) + (log b)^2/v + 2 * log b)
  have h₁ := (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hs).const_mul
    (4 * log b / v + 4)
  have h₂ := ((isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero.comp hs).const_mul
    (4 / v)
  have h := (h₀.add h₁).add h₂
  simp only [mul_zero,add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have he : log (price p n) = log b + 2 * log √(n : ℝ) := by
    rw [log_sqrt (by positivity)]
    unfold price
    rw [log_mul hb.ne' (by positivity)]
    ring
  simp only [Function.comp_apply,id_eq,slack,he,v]
  ring

end

end Capacity.ErasurePair
