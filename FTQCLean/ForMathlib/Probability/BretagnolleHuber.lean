/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The Bretagnolle–Huber inequality

For strictly positive probability vectors `p, q` on a finite set, with Kullback–Leibler
divergence `KL(p ‖ q) = ∑ pᵢ log (pᵢ / qᵢ)`:

* `BretagnolleHuber.bhattacharyya_ge`: the Bhattacharyya coefficient `∑ √(pᵢ qᵢ)` is at least
  `exp (-KL / 2)` (weighted AM–GM);
* `BretagnolleHuber.sum_min_ge`: the overlap `∑ min (pᵢ, qᵢ)` is at least `exp (-KL) / 2`
  (Cauchy–Schwarz);
* `BretagnolleHuber.tv_le`: hence the total variation distance satisfies
  `TV(p, q) ≤ 1 - exp (-KL) / 2` — unlike Pinsker's inequality this stays informative when the
  divergence is large, which is what minimax lower bounds for bandits use.
-/

open Finset Real

namespace BretagnolleHuber

variable {ι : Type*} [Fintype ι] (p q : ι → ℝ)

/-- The Kullback–Leibler divergence. -/
noncomputable def kl : ℝ := ∑ i, p i * Real.log (p i / q i)

/-- Total variation distance. -/
noncomputable def tv : ℝ := (1 / 2) * ∑ i, |p i - q i|

variable {p q}

theorem bhattacharyya_ge (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (hsum : ∑ i, p i = 1) :
    Real.exp (-kl p q / 2) ≤ ∑ i, Real.sqrt (p i * q i) := by
  have h := Real.geom_mean_le_arith_mean_weighted (s := univ) p (fun i => Real.sqrt (q i / p i))
    (fun i _ => (hp i).le) hsum (fun i _ => Real.sqrt_nonneg _)
  have e1 : ∏ i, Real.sqrt (q i / p i) ^ p i = Real.exp (-kl p q / 2) := by
    rw [show ∏ i, Real.sqrt (q i / p i) ^ p i =
        ∏ i, Real.exp (Real.log (Real.sqrt (q i / p i)) * p i) from prod_congr rfl fun i _ =>
          Real.rpow_def_of_pos (Real.sqrt_pos.mpr (div_pos (hq i) (hp i))) _, ← Real.exp_sum]
    congr 1
    rw [kl, neg_div, sum_div, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [Real.log_sqrt (div_pos (hq i) (hp i)).le, Real.log_div (hq i).ne' (hp i).ne',
      Real.log_div (hp i).ne' (hq i).ne']
    ring
  have e2 : ∀ i, p i * Real.sqrt (q i / p i) = Real.sqrt (p i * q i) := fun i => by
    have hs := Real.sqrt_pos.mpr (hp i)
    rw [Real.sqrt_div' _ (hp i).le, mul_div_assoc', div_eq_iff hs.ne', Real.sqrt_mul (hp i).le]
    rw [mul_right_comm, Real.mul_self_sqrt (hp i).le]
  rw [e1] at h
  simpa only [e2] using h

/-- **Bretagnolle–Huber**: the overlap is at least `exp (-KL) / 2`. -/
theorem sum_min_ge (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (hsp : ∑ i, p i = 1)
    (hsq : ∑ i, q i = 1) : Real.exp (-kl p q) / 2 ≤ ∑ i, min (p i) (q i) := by
  have hb := bhattacharyya_ge hp hq hsp
  -- Cauchy–Schwarz with `√(p q) = √min · √max`
  have hcs := sum_mul_sq_le_sq_mul_sq univ (fun i => Real.sqrt (min (p i) (q i)))
    (fun i => Real.sqrt (max (p i) (q i)))
  have e : ∀ i, Real.sqrt (min (p i) (q i)) * Real.sqrt (max (p i) (q i)) =
      Real.sqrt (p i * q i) := fun i => by
    rw [← Real.sqrt_mul (le_min (hp i).le (hq i).le), min_mul_max]
  simp only [e] at hcs
  have hmin : ∀ i, Real.sqrt (min (p i) (q i)) ^ 2 = min (p i) (q i) :=
    fun i => Real.sq_sqrt (le_min (hp i).le (hq i).le)
  have hmax : ∀ i, Real.sqrt (max (p i) (q i)) ^ 2 = max (p i) (q i) :=
    fun i => Real.sq_sqrt (le_max_of_le_left (hp i).le)
  simp only [hmin, hmax] at hcs
  have hsumm : ∑ i, max (p i) (q i) = 2 - ∑ i, min (p i) (q i) := by
    have : ∀ i, max (p i) (q i) = p i + q i - min (p i) (q i) := fun i => by
      rw [← min_add_max (p i) (q i)]; ring
    simp only [this, sum_sub_distrib, sum_add_distrib, hsp, hsq]
    ring
  rw [hsumm] at hcs
  have hm0 : 0 ≤ ∑ i, min (p i) (q i) := sum_nonneg fun i _ => le_min (hp i).le (hq i).le
  have hexp : Real.exp (-kl p q) = Real.exp (-kl p q / 2) ^ 2 := by
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have hb0 : 0 ≤ Real.exp (-kl p q / 2) := (Real.exp_pos _).le
  have : Real.exp (-kl p q / 2) ^ 2 ≤ (∑ i, Real.sqrt (p i * q i)) ^ 2 := by gcongr
  rw [hexp]
  nlinarith

/-- **Total variation is bounded away from `1`** by the KL divergence. -/
theorem tv_le (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (hsp : ∑ i, p i = 1)
    (hsq : ∑ i, q i = 1) : tv p q ≤ 1 - Real.exp (-kl p q) / 2 := by
  have h := sum_min_ge hp hq hsp hsq
  have e : ∀ i, |p i - q i| = p i + q i - 2 * min (p i) (q i) := fun i => by
    rcases le_total (p i) (q i) with hle | hle
    · rw [min_eq_left hle, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right hle, abs_of_nonneg (by linarith)]; ring
  simp only [tv, e, sum_sub_distrib, sum_add_distrib, hsp, hsq, ← mul_sum]
  linarith

end BretagnolleHuber
