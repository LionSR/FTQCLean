/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Qudit.SplitPower
import FTQCLean.Quantum.Code.Qudit.RedundancyBounds

/-!
# Quantitative estimates for split power checks

New finite bounds on the explicit budget. The main term counts the
independent positive powers, each charged at one logarithm of the
block length. The extra cost is at most linear in the radius times
the maximum digit sum plus an absolute constant per error.
-/

open Real

namespace QCode.PowerChecks

open Redundancy

variable {q n t d e : ℕ}

/-- Uniform check-count estimate before normalizing by any logarithm. -/
theorem count_bounds (hq : 2 ≤ q) (t : ℕ) :
    let c := (2 - 2 / (q : ℝ) ^ 2) * t
    (count q 2 t : ℝ) ≤ c ∧ c ≤ count q 2 t + (1 : ℝ) := by
  have ha := count_le hq t
  have hb : (2 * q ^ 2 - 2) * t ≤ q ^ 2 * (count q 2 t + 1) := by
    by_cases ht : t = 0
    · simp [ht]
    have hv := Nat.div_le_self (2 * t - 1) (q ^ 2)
    have he : count q 2 t + 1 = 2 * t - (2 * t - 1) / q ^ 2 := by
      rw [count]
      generalize (2 * t - 1) / q ^ 2 = j at hv ⊢
      omega
    rw [he,Nat.sub_mul,Nat.mul_sub,show q ^ 2 * (2 * t) = 2 * q ^ 2 * t by ring]
    exact Nat.sub_le_sub_left ((Nat.mul_div_le _ _).trans (Nat.sub_le _ _)) _
  have he : 2 ≤ 2 * q ^ 2 := by nlinarith
  have hq' : (0 : ℝ) < q ^ 2 := by positivity
  dsimp only
  rw [sub_div' hq'.ne',div_mul_eq_mul_div,le_div_iff₀ hq',div_le_iff₀ hq',
    mul_comm (count q 2 t : ℝ),mul_comm ((count q 2 t : ℝ) + 1)]
  constructor
  · exact_mod_cast ha
  · exact_mod_cast hb

private theorem remainder (hq : 2 ≤ q) (ht : 1 ≤ t) (he : e ≤ q ^ d) :
    min e (sufficient q e t) ≤ t * (2 * d + 10) := by
  by_cases ht' : 2 * t ≤ e
  · refine min_le_of_right_le ?_
    have h : (e : ℝ) / t ≤ (q : ℝ) ^ d :=
      (div_le_self (by positivity : (0 : ℝ) ≤ e) (by exact_mod_cast ht : (1 : ℝ) ≤ t)).trans
        (by exact_mod_cast he)
    have he' : 0 < e := by omega
    have h' := logb_le_power hq (by positivity) h
    have hu := (sufficient_location hq ht ht').2
    have hu' : (sufficient q e t : ℝ) ≤ t * (2 * (d : ℝ) + 10) := by
      unfold location at hu
      linarith only [hu,mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg (α := ℝ) t)]
    exact_mod_cast hu'
  · exact min_le_of_left_le (by nlinarith)

theorem splitCost_le (hq : 2 ≤ q) (ht : 1 ≤ t) (n : ℕ) :
    splitCost q n t ≤ count q 2 t * Nat.clog q n + t * (4 * maxDigits q t + 16) := by
  have he := remainder (e := n % q ^ dimension q t) hq ht
    (Nat.mod_lt n (by positivity : 0 < q ^ dimension q t)).le
  have hm := Nat.mul_le_mul_left (count q 2 t) (evenDegree_bounds q n).2
  have hc : count q 2 t ≤ 2 * t := (Nat.sub_le _ _).trans (Nat.sub_le _ _)
  rw [dimension] at he
  simp only [splitCost,dimension]
  nlinarith only [he,hm,hc,ht]

private theorem digits_real (hq : 2 ≤ q) (ht : 1 ≤ t) :
    (maxDigits q t : ℝ) ≤ q * (logb q t + 2) := by
  have hq' : 1 < (q : ℝ) := by exact_mod_cast hq
  have h2 := logb_le_logb_of_le hq' (by norm_num : (0 : ℝ) < 2)
    (by exact_mod_cast hq : (2 : ℝ) ≤ q)
  rw [logb_self_eq_one hq'] at h2
  have h := clog_upper hq (2 * t)
  rw [Nat.cast_mul,Nat.cast_ofNat,logb_mul (by norm_num) (by positivity)] at h
  have hc : maxDigits q t ≤ q * Nat.clog q (2 * t) :=
    (maxDigits_le hq t).trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  exact le_trans (by exact_mod_cast hc :
    (maxDigits q t : ℝ) ≤ (q : ℝ) * Nat.clog q (2 * t))
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

/-- A two-sided estimate for the computable certificate. The residual
term has no dependence on the block length. -/
theorem splitCost_bounds (hq : 2 ≤ q) (ht : 1 ≤ t) (hn : 1 ≤ n) :
    let base := count q 2 t * logb q ((n : ℝ) / t)
    base ≤ splitCost q n t ∧ (splitCost q n t : ℝ) ≤
      base + t * ((4 * q + 2) * logb q t + (8 * q + 18)) := by
  have hq' : 1 < (q : ℝ) := by exact_mod_cast hq
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hlt := logb_nonneg hq' ht'
  rw [logb_div (by positivity) (by positivity)]
  dsimp only
  constructor
  · have he : count q 2 t * Nat.clog q n ≤ splitCost q n t :=
      (Nat.mul_le_mul_left _ (evenDegree_bounds q n).1).trans
        ((Nat.le_add_left _ 2).trans (Nat.le_add_right _ _))
    have h := logb_le_power hq (by positivity : (0 : ℝ) < n)
      (by exact_mod_cast Nat.le_pow_clog hq n : (n : ℝ) ≤ (q : ℝ) ^ Nat.clog q n)
    exact le_trans (mul_le_mul_of_nonneg_left (by linarith : logb q n - logb q t ≤
      (Nat.clog q n : ℝ)) (by positivity)) (by exact_mod_cast he)
  · have hu : (splitCost q n t : ℝ) ≤
        count q 2 t * (Nat.clog q n : ℝ) + t * (4 * (maxDigits q t : ℝ) + 16) := by
      exact_mod_cast splitCost_le hq ht n
    have hc : (count q 2 t : ℝ) ≤ 2 * t := by
      exact_mod_cast (show count q 2 t ≤ 2 * t from (Nat.sub_le _ _).trans (Nat.sub_le _ _))
    linarith only [hu,hc,mul_le_mul_of_nonneg_left (digits_real hq ht) (Nat.cast_nonneg (α := ℝ) t),
      mul_le_mul_of_nonneg_left (clog_upper hq n) (Nat.cast_nonneg (α := ℝ) (count q 2 t)),
      mul_le_mul_of_nonneg_right hc hlt]

end QCode.PowerChecks
