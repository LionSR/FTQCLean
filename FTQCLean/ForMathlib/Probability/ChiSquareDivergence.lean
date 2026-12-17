/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Learning.EstimationBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen

/-!
# Comparisons for the `χ²`-divergence

For probability vectors `q, p` on a finite set with `p > 0`, the `χ²`-divergence
`χ²(q ‖ p) = ∑ (q - p)² / p` (`EstimationBounds.chi2`) dominates the other standard divergences.

* `chi2_eq`: `χ²(q ‖ p) = ∑ q² / p - 1`;
* `l1_sq_le_chi2`: `(∑ |q - p|)² ≤ χ²(q ‖ p)`, so the total variation distance is at most
  `√χ² / 2`;
* `kl_le_chi2`: `KL(q ‖ p) ≤ χ²(q ‖ p)` (from `log x ≤ x - 1`);
* `kl_le_log_one_add_chi2`: the sharper `KL(q ‖ p) ≤ log (1 + χ²(q ‖ p))` (Jensen's inequality
  for the concave logarithm under the weights `q`);
* `chi2_le_of_ratio`: if `q ≤ c p` pointwise then `χ²(q ‖ p) ≤ c - 1`.

## References

* A. B. Tsybakov, *Introduction to Nonparametric Estimation*, §2.4 (Springer, 2009).
* Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, §7.6.
-/

open Finset Real

namespace ChiSquare

open EstimationBounds

variable {Ω : Type*} [Fintype Ω] {p q : Ω → ℝ}

/-- `χ²(q ‖ p) = ∑ q² / p - 1`. -/
theorem chi2_eq (hp : ∀ ω, 0 < p ω) (hp1 : ∑ ω, p ω = 1) (hq1 : ∑ ω, q ω = 1) :
    chi2 q p = ∑ ω, q ω ^ 2 / p ω - 1 := by
  have h : ∀ ω, (q ω - p ω) ^ 2 / p ω = q ω ^ 2 / p ω - 2 * q ω + p ω := by
    intro ω
    have := (hp ω).ne'
    field_simp
    ring
  simp only [chi2, h, sum_add_distrib, sum_sub_distrib, ← mul_sum, hp1, hq1]
  ring

theorem chi2_nonneg (hp : ∀ ω, 0 < p ω) : 0 ≤ chi2 q p :=
  sum_nonneg fun ω _ => div_nonneg (sq_nonneg _) (hp ω).le

/-- **Total variation is controlled by `χ²`**: `(∑ |q - p|)² ≤ χ²(q ‖ p)`. -/
theorem l1_sq_le_chi2 (hp : ∀ ω, 0 < p ω) (hp1 : ∑ ω, p ω = 1) :
    (∑ ω, |q ω - p ω|) ^ 2 ≤ chi2 q p := by
  have hcs := sum_mul_sq_le_sq_mul_sq univ (fun ω => Real.sqrt (p ω))
    (fun ω => |q ω - p ω| / Real.sqrt (p ω))
  have h1 : ∀ ω, Real.sqrt (p ω) * (|q ω - p ω| / Real.sqrt (p ω)) = |q ω - p ω| := by
    intro ω
    have := Real.sqrt_pos.2 (hp ω)
    field_simp
  have h2 : ∀ ω, Real.sqrt (p ω) ^ 2 = p ω := fun ω => Real.sq_sqrt (hp ω).le
  have h3 : ∀ ω, (|q ω - p ω| / Real.sqrt (p ω)) ^ 2 = (q ω - p ω) ^ 2 / p ω := by
    intro ω
    rw [div_pow, sq_abs, h2]
  simp only [h1, h2, h3, hp1, one_mul] at hcs
  exact hcs

/-- **`KL ≤ χ²`**. -/
theorem kl_le_chi2 (hp : ∀ ω, 0 < p ω) (hq : ∀ ω, 0 ≤ q ω) (hp1 : ∑ ω, p ω = 1)
    (hq1 : ∑ ω, q ω = 1) : ∑ ω, q ω * Real.log (q ω / p ω) ≤ chi2 q p := by
  rw [chi2_eq hp hp1 hq1, ← hq1, ← sum_sub_distrib]
  refine sum_le_sum fun ω _ => ?_
  rcases (hq ω).eq_or_lt with h0 | hpos
  · rw [← h0]; simp
  · have hl := Real.log_le_sub_one_of_pos (div_pos hpos (hp ω))
    have := (hp ω).ne'
    calc q ω * Real.log (q ω / p ω) ≤ q ω * (q ω / p ω - 1) :=
          mul_le_mul_of_nonneg_left hl hpos.le
      _ = q ω ^ 2 / p ω - q ω := by field_simp

/-- **`KL ≤ log (1 + χ²)`**. -/
theorem kl_le_log_one_add_chi2 (hp : ∀ ω, 0 < p ω) (hq : ∀ ω, 0 ≤ q ω) (hp1 : ∑ ω, p ω = 1)
    (hq1 : ∑ ω, q ω = 1) :
    ∑ ω, q ω * Real.log (q ω / p ω) ≤ Real.log (1 + chi2 q p) := by
  classical
  rw [chi2_eq hp hp1 hq1, add_sub_cancel]
  set t := univ.filter (fun ω => 0 < q ω)
  have hsplit : ∀ g : Ω → ℝ, (∀ ω, q ω = 0 → g ω = 0) → ∑ ω, g ω = ∑ ω ∈ t, g ω := by
    intro g hg
    rw [← sum_filter_add_sum_filter_not univ (fun ω => 0 < q ω)]
    have : ∑ ω ∈ univ.filter (fun ω => ¬ 0 < q ω), g ω = 0 := by
      refine sum_eq_zero fun ω hω => hg ω ?_
      simp only [mem_filter, mem_univ, true_and, not_lt] at hω
      exact le_antisymm hω (hq ω)
    rw [this, add_zero]
  have hw1 : ∑ ω ∈ t, q ω = 1 := by rw [← hsplit q (fun ω h => h), hq1]
  have hJ := (strictConcaveOn_log_Ioi.concaveOn).le_map_sum (t := t) (w := q)
    (p := fun ω => q ω / p ω) (fun ω _ => hq ω) hw1
    (fun ω hω => by
      simp only [t, mem_filter, mem_univ, true_and] at hω
      exact Set.mem_Ioi.2 (div_pos hω (hp ω)))
  simp only [smul_eq_mul] at hJ
  rw [hsplit (fun ω => q ω * Real.log (q ω / p ω)) (fun ω h => by simp [h]),
    hsplit (fun ω => q ω ^ 2 / p ω) (fun ω h => by simp [h])]
  have : ∑ ω ∈ t, q ω ^ 2 / p ω = ∑ ω ∈ t, q ω * (q ω / p ω) := by
    refine sum_congr rfl fun ω _ => ?_
    ring
  rw [this]
  exact hJ

/-- **Bounded likelihood ratio**: `q ≤ c p` gives `χ²(q ‖ p) ≤ c - 1`. -/
theorem chi2_le_of_ratio {c : ℝ} (hp : ∀ ω, 0 < p ω) (hq : ∀ ω, 0 ≤ q ω)
    (hp1 : ∑ ω, p ω = 1) (hq1 : ∑ ω, q ω = 1) (hc : ∀ ω, q ω ≤ c * p ω) :
    chi2 q p ≤ c - 1 := by
  rw [chi2_eq hp hp1 hq1]
  have : ∑ ω, q ω ^ 2 / p ω ≤ ∑ ω, c * q ω := by
    refine sum_le_sum fun ω _ => ?_
    rw [div_le_iff₀ (hp ω)]
    nlinarith [hq ω, hc ω]
  rw [← mul_sum, hq1, mul_one] at this
  linarith

end ChiSquare
