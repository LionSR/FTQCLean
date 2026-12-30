/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Coding.ShannonEntropy

/-!
# Entropy from overlap with a weighted cap

If mass at least `m` can be kept from a probability distribution
while capping coordinate `i` at `u * c i`, the Shannon entropy
plus the mean of `log c` is at least `m log (m / u)`. Neither a
finite-alphabet correction nor a binary entropy penalty is required.
-/

open Finset Real

namespace DiscreteEntropy

variable {ι : Type*} [Fintype ι] {p c : ι → ℝ} {m u : ℝ}

private theorem overlap_cost {p c x : ℝ} (hp : p ≤ 1) (hc : 1 ≤ c)
    (hm : 0 < m) (hu : 0 < u) (hx : 0 ≤ x) (hle : x ≤ p) (hx' : x ≤ u * c) :
    x * log (m / u) ≤ negMulLog p + p * log c + (m * p - x) := by
  rcases hx.eq_or_lt with rfl | hx
  · rw [zero_mul, sub_zero]
    exact add_nonneg (add_nonneg (negMulLog_nonneg hle hp)
      (mul_nonneg hle (log_nonneg hc))) (mul_nonneg hm.le hle)
  have hp' := hx.trans_le hle
  have hc' := zero_lt_one.trans_le hc
  have h₁ := negMulLog_add_mul_log_le hx.le (mul_pos hm hp').le (fun _ => mul_pos hm hp')
  rw [negMulLog, log_mul hm.ne' hp'.ne'] at h₁
  have h₂ := log_le_log hx hx'
  rw [log_mul hu.ne' hc'.ne'] at h₂
  have h₃ := log_nonpos hp'.le hp
  rw [log_div hm.ne' hu.ne', negMulLog]
  linarith only [h₁, mul_le_mul_of_nonneg_left h₂ hx.le, mul_le_mul_of_nonpos_right hle h₃,
    mul_le_mul_of_nonneg_right hle (log_nonneg hc)]

/-- **Weighted entropy bound.** The coefficients `c` can cover
different communication costs on different branches. -/
theorem mul_log_le_H_add (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
    (hc : ∀ i, 1 ≤ c i) (hm : 0 ≤ m) (hu : 0 < u)
    (h : m ≤ ∑ i, min (p i) (u * c i)) :
    m * log (m / u) ≤ H p + ∑ i, p i * log (c i) := by
  rcases le_total m u with hle | hle
  · refine (mul_nonpos_of_nonneg_of_nonpos hm
      (log_nonpos (div_nonneg hm hu.le) ((div_le_one hu).2 hle))).trans ?_
    exact add_nonneg (H_nonneg hp ht) (sum_nonneg fun i _ => mul_nonneg (hp i) (log_nonneg (hc i)))
  have hm' := hu.trans_le hle
  have hl := log_nonneg ((one_le_div hu).2 hle)
  have h₁ := sum_le_sum (s := univ) fun i _ =>
    overlap_cost ((single_le_sum (fun j _ => hp j) (mem_univ i)).trans_eq ht)
      (hc i) hm' hu (le_min (hp i) (mul_nonneg hu.le (zero_le_one.trans (hc i))))
      (min_le_left _ _) (min_le_right _ _)
  rw [← sum_mul, sum_add_distrib, sum_add_distrib, sum_sub_distrib, ← mul_sum, ht, mul_one] at h₁
  unfold H
  exact (mul_le_mul_of_nonneg_right h hl).trans
    (h₁.trans (add_le_of_nonpos_right (sub_nonpos.2 h)))

/-- **Shortlist characterization of overlap.** The smallest
upper bound is attained by charging the cap precisely where
the corresponding probability exceeds it. -/
theorem le_sum_min_iff [DecidableEq ι] :
    m ≤ ∑ i, min (p i) (c i) ↔
      ∀ S : Finset ι, m ≤ ∑ i ∈ S, c i + ∑ i ∈ Sᶜ, p i := by
  constructor
  · intro h S
    refine h.trans ?_
    rw [← sum_add_sum_compl S (fun i => min (p i) (c i))]
    exact add_le_add (sum_le_sum fun i _ => min_le_right _ _)
      (sum_le_sum fun i _ => min_le_left _ _)
  · intro h
    let S := univ.filter fun i => c i < p i
    rw [← sum_add_sum_compl S (fun i => min (p i) (c i))]
    refine (h S).trans_eq (congrArg₂ (· + ·) (sum_congr rfl ?_) (sum_congr rfl ?_))
    · exact fun i hi => (min_eq_right (mem_filter.1 hi).2.le).symm
    · intro i hi
      exact (min_eq_left (by simpa [S] using hi)).symm

end DiscreteEntropy
