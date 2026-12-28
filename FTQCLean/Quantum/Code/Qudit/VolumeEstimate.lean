/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Qudit.HammingBound
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Elementary volume bounds for sparse errors

For an alphabet of size `q`, the Pauli volume of radius `t` lies
between `((q²−1)n/t)^t` and `e^t ((q²−1)n/t)^t`. The upper estimate
uses the tilted binomial sum. For the lower estimate, keep the last
shell and use the product formula for the binomial coefficient.
-/

open Finset Real

namespace QCode

variable {q n t : ℕ}

private theorem choose_lower (ht : 1 ≤ t) (hn : t ≤ n) :
    ((n : ℝ) / t) ^ t ≤ n.choose t := by
  induction t,ht using Nat.le_induction generalizing n with
  | base => simp
  | succ t ht ih =>
    obtain _ | n := n
    · omega
    have ht' : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
    have hn' : (t : ℝ) ≤ n := by exact_mod_cast (by omega : t ≤ n)
    have h1 : ((n : ℝ) + 1) / (t + 1) ≤ (n : ℝ) / t := by
      rw [div_le_div_iff₀ (by positivity) ht']
      linarith
    have he : ((n : ℝ) + 1) * n.choose t = (n + 1).choose (t + 1) * ((t : ℝ) + 1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq n t
    push_cast
    rw [pow_succ',div_mul_eq_mul_div,div_le_iff₀ (by positivity),← he]
    exact mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (by positivity) h1 _).trans (ih (by omega))) (by positivity)

private theorem tilt {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hn : t ≤ n) (c : ℕ) :
    (∑ i ∈ range (t + 1), (c : ℝ) ^ i * n.choose i) * a ^ t ≤ (c * a + 1) ^ n := by
  rw [sum_mul,add_pow]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (range_mono (by omega : t + 1 ≤ n + 1)) (fun _ _ _ => by positivity))
  refine sum_le_sum fun i hi => ?_
  rw [one_pow,mul_one,mul_pow,mul_right_comm]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ha ha' (Nat.le_of_lt_succ (mem_range.mp hi)))
      (by positivity)) (by positivity)

/-- A uniform lower bound, with the full alphabet factor. -/
theorem quditVolume_lower (q : ℕ) (ht : 1 ≤ t) (hn : t ≤ n) :
    (((q ^ 2 - 1 : ℕ) : ℝ) * ((n : ℝ) / t)) ^ t ≤ quditVolume q t n := by
  rw [quditVolume,mul_pow,Nat.cast_sum]
  refine le_trans ?_ (single_le_sum (fun _ _ => Nat.cast_nonneg _)
    (mem_range.mpr (Nat.lt_succ_self t)))
  rw [Nat.cast_mul,Nat.cast_pow]
  exact mul_le_mul_of_nonneg_left (choose_lower ht hn) (by positivity)

/-- A uniform upper bound, within `exp t` of the lower bound. -/
theorem quditVolume_upper (hq : 2 ≤ q) (ht : 1 ≤ t) (hn : t ≤ n) :
    (quditVolume q t n : ℝ) ≤ exp t * (((q ^ 2 - 1 : ℕ) : ℝ) * ((n : ℝ) / t)) ^ t := by
  let c := q ^ 2 - 1
  have hc0 : 1 ≤ c := by
    unfold c
    have : 4 ≤ q ^ 2 := by nlinarith
    omega
  have hc : (1 : ℝ) ≤ c := by exact_mod_cast hc0
  have ht' : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have hn' : (t : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hc' : 0 < (c : ℝ) := by linarith
  let a := (t : ℝ) / (c * (n : ℝ))
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ 1 := (div_le_one (by positivity : 0 < c * (n : ℝ))).mpr
    (hn'.trans (le_mul_of_one_le_left hn0.le hc))
  have he : exp (c * a) ^ n = exp t := by
    rw [← exp_natCast_mul]
    congr 1
    unfold a
    field_simp
  have hv : (quditVolume q t n : ℝ) * a ^ t ≤ exp t := by
    rw [quditVolume,Nat.cast_sum,← he]
    simp only [Nat.cast_mul,Nat.cast_pow]
    exact (tilt ha.le ha' hn c).trans
      (pow_le_pow_left₀ (by positivity) (add_one_le_exp _) _)
  have hinv : (c : ℝ) * ((n : ℝ) / t) = a⁻¹ := by unfold a; field_simp
  change _ ≤ exp t * ((c : ℝ) * ((n : ℝ) / t)) ^ t
  rw [hinv,inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  exact hv

end QCode
