/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Memory.CheckBudget.Truncated
import FTQCLean.FT.Memory.BlockSize.Margin

/-!
# A finite design rule close to the minimum check fraction

Take a cutoff at `⌊np(1+u)⌋`, where `u>0` is a free margin.
A tilt of the exact pair count costs `np[2+(1+u)log(9/p)]` nats.
The count tail has exponent at least `np u²/(2+u)`. Both estimates
are valid at finite block length. The extra bit from counting
unordered pairs pays for rounding the check count down.
-/

open Finset Real BernoulliShift IsLocalStochastic.Count

noncomputable section

namespace StabCode.Memory.Tilt

variable {n s k : ℕ} {p u z : ℝ}

/-- Exponent per expected fault. -/
def gain (u : ℝ) := u ^ 2 / (2 + u)

/-- Check nats per expected fault sufficient for both terms. -/
def cost (p u : ℝ) := 2 + (1 + u) * (log p⁻¹ + 2 * log 3) + gain u

theorem gain_pos (hu : 0 < u) : 0 < gain u := by unfold gain; positivity

theorem cost_pos (hp : 0 < p) (hp' : p ≤ 1) (hu : 0 < u) : 0 < cost p u := by
  have h₀ : 0 ≤ log p⁻¹ := log_nonneg (by rw [← one_div]; exact (one_le_div hp).mpr hp')
  have h₁ := gain_pos hu
  unfold cost
  positivity

/-- Use the ordinary binomial theorem after tilting the square-root
pair polynomial by `z/3`. -/
theorem ball_tilt (n s : ℕ) (hs : s ≤ n) (hz : 0 < z) (hz' : z ≤ 1) :
    partialBall n s z ≤ exp (n * z ^ 2 - s * log (z / 3)) := by
  rw [exp_sub, exp_natCast_mul s, exp_log (by positivity),
    le_div_iff₀ (by positivity),
    partialBall, sum_mul]
  have hh : (1 + z ^ 2) ^ n ≤ exp (n * z ^ 2) := by
    rw [exp_natCast_mul]
    exact pow_le_pow_left₀ (by positivity) (by rw [add_comm]; exact add_one_le_exp _) _
  refine le_trans ?_ hh
  rw [add_comm (1 : ℝ) (z ^ 2), add_pow]
  refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg
    (range_mono (Nat.succ_le_succ hs)) (fun _ _ _ => by positivity))
  intro j hj
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  have h₁ := pow_le_pow_of_le_one (by positivity : 0 ≤ z / 3) (by linarith) hj'
  refine (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans_eq ?_
  rw [mul_assoc, ← mul_pow, show 3 * z * (z / 3) = z ^ 2 by ring, one_pow]
  ring

theorem pairs_bound (hz : 0 < z) (hz' : z ≤ 1) (hs : s ≤ n)
    (hc : (s : ℝ) ≤ n * z ^ 2 * (1 + u)) :
    (partialBall n s z) ^ 2 ≤
      exp (n * z ^ 2 * (2 + (1 + u) * (log (z ^ 2)⁻¹ + 2 * log 3))) := by
  have hh := pow_le_pow_left₀ (partialBall_nonneg _ _ hz.le) (ball_tilt _ _ hs hz hz') 2
  rw [← exp_natCast_mul, Nat.cast_ofNat] at hh
  refine hh.trans (exp_le_exp.mpr ?_)
  have hl : log (z / 3) ≤ 0 := log_nonpos (by positivity) (by linarith)
  have hv := mul_le_mul_of_nonpos_right hc hl
  rw [log_div hz.ne' (by norm_num)] at hv ⊢
  rw [log_inv, log_pow]
  push_cast
  linarith only [hv]

theorem tail (hp : 0 ≤ p) (hp' : p ≤ 1) (hu : 0 ≤ u)
    (hs : s < n) (hc : n * p * (1 + u) ≤ s + (1 : ℝ)) :
    sharp n (s + 1) p ≤ exp (-(n * p * gain u)) := by
  obtain ⟨w, hw, he⟩ := (greatest_tail (X := Fin n) (by simpa using hs)
    (Nat.succ_pos s) hp hp').1
  have hh := hw.count_exponential hp (r := ((s + 1 : ℕ) : ℝ)) hu
  simp only [Nat.cast_le, Fintype.card_fin] at hh he
  rw [he, Nat.cast_add, Nat.cast_one] at hh
  refine hh.trans (exp_le_exp.mpr ?_)
  have hl : gain u ≤ (1 + u) * log (1 + u) - u := by
    have h := le_log_one_add_of_nonneg hu
    refine le_trans ?_ (sub_le_sub_right
      (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1 + u)) _)
    unfold gain
    rw [add_comm u 2]
    field_simp
    linarith
  have hv := mul_le_mul_of_nonneg_right hc (log_nonneg (by linarith : 1 ≤ 1 + u))
  linarith only [hv, mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ n * p)]

variable {J B : Type*} [Fintype J] [DecidableEq J] [DecidableEq B] {ε : ℝ}

/-- **Two-inequality design rule.** The rate and reliability tests
are separated. No factorials or binomial coefficients are needed. -/
theorem works (block : J → B) (hn : 0 < n) (hk : k ≤ n)
    (hp : 0 < p) (hu : 0 < u) (hx : p * (1 + u) < 1)
    (hr : n * p * cost p u ≤ ((n - k : ℕ) + (1 : ℝ)) * log 2)
    (he : Fintype.card J * (2 * exp (-(n * p * gain u))) ≤ ε) :
    Stores n k block p ε := by
  let s := ⌊n * p * (1 + u)⌋₊
  have hp' : p ≤ 1 := by nlinarith
  have hs : s < n := Nat.floor_lt (by positivity : 0 ≤ n * p * (1 + u)) |>.mpr
    (by rw [mul_assoc]; exact mul_lt_of_lt_one_right (by positivity) hx)
  have hlo : (s : ℝ) ≤ n * p * (1 + u) := Nat.floor_le (by positivity)
  have hup : n * p * (1 + u) ≤ (s : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  have hz := sqrt_pos.mpr hp
  have hz' := sqrt_le_one.mpr hp'
  have hb := pairs_bound (s := s) (u := u) hz hz' hs.le (by rwa [sq_sqrt hp.le])
  rw [sq_sqrt hp.le] at hb
  have hpair : partialBall n s (√p) ^ 2 / 2 ^ (n - k + 1) ≤ exp (-(n * p * gain u)) := by
    refine (div_le_div_of_nonneg_right hb (by positivity)).trans ?_
    conv_lhs => rhs; rw [← exp_log (by norm_num : (0 : ℝ) < 2), ← exp_natCast_mul]
    rw [← exp_sub, exp_le_exp, Nat.cast_add, Nat.cast_one]
    unfold cost at hr
    linarith only [hr]
  rw [← sq_sqrt hp.le]
  refine stores_of_partialBall block hk hs hz.le hz' ?_
  rw [sq_sqrt hp.le]
  refine le_trans ?_ he
  rw [two_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (tail hp.le hp' hu.le hs hup) hpair)
    (Nat.cast_nonneg _)

/-- Number of check rows to reserve. The count is rounded down. -/
def rows (n : ℕ) (p u : ℝ) := ⌊n * p * cost p u / log 2⌋₊

/-- Block length for an arbitrary number `m` of block-rounds. -/
def plan (m : ℕ) (p u ε : ℝ) := ⌈log (2 * m / ε) / (p * gain u)⌉₊

theorem plan_bounds {m : ℕ} (hm : 1 ≤ m) (hp : 0 < p) (hu : 0 < u)
    (he : 0 < ε) (he' : ε < 1) :
    1 ≤ plan m p u ε ∧
    (plan m p u ε : ℝ) < log (2 * m / ε) / (p * gain u) + 1 ∧
    m * (2 * exp (-(plan m p u ε * p * gain u))) ≤ ε := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hl : 0 < log (2 * m / ε) := log_pos ((one_lt_div he).mpr (by linarith))
  have hg := gain_pos hu
  refine ⟨Nat.ceil_pos.mpr (by positivity), Nat.ceil_lt_add_one (by positivity), ?_⟩
  have ht : log (2 * m / ε) / (p * gain u) ≤ plan m p u ε := Nat.le_ceil _
  rw [div_le_iff₀ (by positivity), ← mul_assoc] at ht
  have hb := exp_le_exp.mpr (neg_le_neg ht)
  rw [exp_neg (log _), exp_log (by positivity), inv_div] at hb
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (by norm_num :
    (0 : ℝ) ≤ 2)) (Nat.cast_nonneg _)).trans_eq ?_
  field_simp

/-- A feasible plan with a positive payload and a check fraction
at most `p·cost(p,u)/log 2`. -/
theorem plan_works [Nonempty J] (block : J → B) (hp : 0 < p) (hu : 0 < u)
    (hx : p * (1 + u) < 1) (hr : p * cost p u < log 2) (he : 0 < ε) (he' : ε < 1) :
    let n := plan (Fintype.card J) p u ε
    0 < n - rows n p u ∧ Stores n (n - rows n p u) block p ε ∧
      (rows n p u : ℝ) / n ≤ p * cost p u / log 2 := by
  intro n
  obtain ⟨hn, _, hv⟩ := plan_bounds (Fintype.card_pos (α := J)) hp hu he he'
  have hl := log_pos (by norm_num : (1 : ℝ) < 2)
  have hc := cost_pos hp (by nlinarith : p ≤ 1) hu
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hlt : rows n p u < n := by
    rw [rows, Nat.floor_lt (by positivity), div_lt_iff₀ hl, mul_assoc]
    exact mul_lt_mul_of_pos_left hr hn'
  refine ⟨Nat.sub_pos_of_lt hlt, works block hn (Nat.sub_le _ _) hp hu hx ?_ hv, ?_⟩
  · rw [Nat.sub_sub_self hlt.le, ← div_le_iff₀ hl]
    exact (Nat.lt_floor_add_one _).le
  rw [div_le_iff₀ hn', div_mul_eq_mul_div, mul_comm _ (n : ℝ), ← mul_assoc]
  exact Nat.floor_le (by positivity)

end StabCode.Memory.Tilt
