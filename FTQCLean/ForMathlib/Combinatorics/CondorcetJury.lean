/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The Condorcet jury theorem

A jury of `2m + 1` voters decides between two options by majority; each voter is independently
correct with probability `p`. The probability that the majority is correct is the binomial tail
`maj p m = ∑_{k > m} C(2m+1, k) p^k (1-p)^{2m+1-k}`.

* `CondorcetJury.maj_succ`: the exact increment
  `maj p (m+1) = maj p m + C(2m+1, m) (p(1-p))^{m+1} (2p - 1)`,
  obtained by adding the two new voters one at a time (the majority changes only when the
  first `2m+1` voters are split `m+1 : m` or `m : m+1`).
* `CondorcetJury.maj_strictMono`: for `1/2 < p < 1` a larger jury is strictly more reliable.
* `CondorcetJury.one_sub_maj_le`: `1 - maj p m ≤ 2 (4p(1-p))^m` for `p ≥ 1/2`.
* `CondorcetJury.tendsto_maj`: for `p > 1/2` the majority is correct with probability `→ 1`.
-/

namespace CondorcetJury

open Finset Filter Topology

variable (p : ℝ)

/-- Probability of exactly `k` successes among `n` independent trials. -/
noncomputable def b (n k : ℕ) : ℝ := n.choose k * p ^ k * (1 - p) ^ (n - k)

/-- Probability of at least `j` successes among `n` trials. -/
noncomputable def T (n j : ℕ) : ℝ := ∑ k ∈ Ico j (n + 1), b p n k

/-- Probability that the majority of `2m + 1` voters is correct. -/
noncomputable def maj (m : ℕ) : ℝ := T p (2 * m + 1) (m + 1)

lemma b_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n k : ℕ) : 0 ≤ b p n k := by
  unfold b
  have : 0 ≤ 1 - p := by linarith
  positivity

/-- Pascal's rule for the binomial distribution: condition on the last trial. -/
lemma b_succ_succ (n k : ℕ) : b p (n + 1) (k + 1) = (1 - p) * b p n (k + 1) + p * b p n k := by
  unfold b
  rw [Nat.choose_succ_succ]
  push_cast
  rcases lt_trichotomy k n with h | rfl | h
  · obtain ⟨d, rfl⟩ : ∃ d, n = k + 1 + d := ⟨n - (k + 1), by omega⟩
    rw [show k + 1 + d - (k + 1) = d by omega, show k + 1 + d - k = d + 1 by omega,
      Nat.succ_eq_add_one]
    ring
  · simp [Nat.choose_succ_self]
    ring
  · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega : n < k + 1)]
    simp

lemma b_eq_zero {n k : ℕ} (h : n < k) : b p n k = 0 := by simp [b, Nat.choose_eq_zero_of_lt h]

lemma T_eq_add {n j : ℕ} (h : j ≤ n) : T p n j = b p n j + T p n (j + 1) := by
  unfold T
  rw [sum_eq_sum_Ico_succ_bot (by omega)]

/-- At least `j + 1` successes in `n + 1` trials: at least `j + 1` in the first `n`, or exactly
`j` followed by a success. -/
lemma T_succ {n j : ℕ} (h : j ≤ n) : T p (n + 1) (j + 1) = T p n (j + 1) + p * b p n j := by
  have hshift : T p (n + 1) (j + 1) = ∑ k ∈ Ico j (n + 1), b p (n + 1) (k + 1) := by
    unfold T
    rw [sum_Ico_add' (fun k => b p (n + 1) k) j (n + 1) 1]
  have hup : ∑ k ∈ Ico j (n + 1), b p n (k + 1) = T p n (j + 1) := by
    rw [sum_Ico_add' (fun k => b p n k) j (n + 1) 1, sum_Ico_succ_top (by omega),
      b_eq_zero p (by omega : n < n + 1), add_zero]
    rfl
  rw [hshift]
  simp only [b_succ_succ, sum_add_distrib, ← mul_sum, hup]
  change (1 - p) * T p n (j + 1) + p * T p n j = _
  rw [T_eq_add p h]
  ring

/-- **The exact increment** of the majority's reliability when the jury grows by two. -/
theorem maj_succ (m : ℕ) :
    maj p (m + 1) = maj p m + (2 * m + 1).choose m * (p * (1 - p)) ^ (m + 1) * (2 * p - 1) := by
  unfold maj
  rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by ring, show m + 1 + 1 = m + 1 + 1 from rfl,
    T_succ p (by omega : m + 1 ≤ 2 * m + 1 + 1), T_succ p (by omega : m + 1 ≤ 2 * m + 1),
    T_eq_add p (by omega : m + 1 ≤ 2 * m + 1), b_succ_succ p (2 * m + 1) m]
  unfold b
  rw [Nat.choose_symm_half, show 2 * m + 1 - (m + 1) = m by omega,
    show 2 * m + 1 - m = m + 1 by omega, mul_pow]
  ring

lemma maj_le_succ {p : ℝ} (hp : 1 / 2 ≤ p) (hp1 : p ≤ 1) (m : ℕ) : maj p m ≤ maj p (m + 1) := by
  rw [maj_succ]
  have : 0 ≤ p * (1 - p) := mul_nonneg (by linarith) (by linarith)
  have : 0 ≤ 2 * p - 1 := by linarith
  have : 0 ≤ ((2 * m + 1).choose m : ℝ) * (p * (1 - p)) ^ (m + 1) * (2 * p - 1) := by positivity
  linarith

/-- **Condorcet: bigger juries are more reliable** (`1/2 < p < 1`). -/
theorem maj_strictMono {p : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) : StrictMono (maj p) := by
  refine strictMono_nat_of_lt_succ fun m => ?_
  rw [maj_succ]
  have : 0 < p * (1 - p) := mul_pos (by linarith) (by linarith)
  have : 0 < 2 * p - 1 := by linarith
  have : (0 : ℝ) < (2 * m + 1).choose m := by exact_mod_cast Nat.choose_pos (by omega)
  have : 0 < ((2 * m + 1).choose m : ℝ) * (p * (1 - p)) ^ (m + 1) * (2 * p - 1) := by positivity
  linarith

/-- The failure probability is the lower tail. -/
lemma one_sub_maj (m : ℕ) : 1 - maj p m = ∑ k ∈ range (m + 1), b p (2 * m + 1) k := by
  have htot : ∑ k ∈ range (2 * m + 1 + 1), b p (2 * m + 1) k = 1 := by
    have := (add_pow p (1 - p) (2 * m + 1)).symm
    rw [add_sub_cancel, one_pow] at this
    rw [← this]
    refine sum_congr rfl fun k _ => ?_
    unfold b
    ring
  rw [← htot, ← sum_range_add_sum_Ico _ (by omega : m + 1 ≤ 2 * m + 1 + 1)]
  unfold maj T
  ring

/-- **Exponential tail bound**: `1 - maj p m ≤ 2 (4p(1-p))^m` for `1/2 ≤ p ≤ 1`. -/
theorem one_sub_maj_le {p : ℝ} (hp : 1 / 2 ≤ p) (hp1 : p ≤ 1) (m : ℕ) :
    1 - maj p m ≤ 2 * (4 * p * (1 - p)) ^ m := by
  set q := 1 - p with hq
  have hq0 : 0 ≤ q := by linarith
  have hq1 : q ≤ 1 := by linarith
  have hqq : q * q ≤ p * q := mul_le_mul_of_nonneg_right (by linarith) hq0
  have hterm : ∀ k ∈ range (m + 1), b p (2 * m + 1) k ≤ (2 * m + 1).choose k * (p * q) ^ m := by
    intro k hk
    rw [mem_range] at hk
    unfold b
    rw [← hq, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    obtain ⟨d, rfl⟩ : ∃ d, m = k + d := ⟨m - k, by omega⟩
    have e : p ^ k * q ^ (2 * (k + d) + 1 - k) = (p * q) ^ k * (q * q) ^ d * q := by
      rw [show 2 * (k + d) + 1 - k = k + 2 * d + 1 by omega]
      ring_nf
    have hpq : 0 ≤ p * q := mul_nonneg (by linarith) hq0
    rw [e, pow_add]
    calc (p * q) ^ k * (q * q) ^ d * q ≤ (p * q) ^ k * (p * q) ^ d * 1 := by gcongr
      _ = (p * q) ^ k * (p * q) ^ d := mul_one _
  calc 1 - maj p m = ∑ k ∈ range (m + 1), b p (2 * m + 1) k := one_sub_maj p m
    _ ≤ ∑ k ∈ range (m + 1), ((2 * m + 1).choose k : ℝ) * (p * q) ^ m := sum_le_sum hterm
    _ ≤ ∑ k ∈ range (2 * m + 1 + 1), ((2 * m + 1).choose k : ℝ) * (p * q) ^ m :=
        sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (by omega)) fun _ _ _ => by
          have : 0 ≤ p * q := mul_nonneg (by linarith) hq0
          positivity
    _ = 2 ^ (2 * m + 1) * (p * q) ^ m := by
        rw [← sum_mul]
        congr 1
        exact_mod_cast Nat.sum_range_choose (2 * m + 1)
    _ = 2 * (4 * p * q) ^ m := by
        rw [pow_succ, pow_mul, mul_pow, show (4 : ℝ) = 2 ^ 2 by norm_num]
        ring_nf

/-- **The Condorcet jury theorem.** If each voter is correct with probability `p > 1/2`, the
majority of `2m + 1` voters is correct with probability tending to `1`. -/
theorem tendsto_maj {p : ℝ} (hp : 1 / 2 < p) (hp1 : p ≤ 1) :
    Tendsto (maj p) atTop (𝓝 1) := by
  have hr0 : 0 ≤ 4 * p * (1 - p) := by nlinarith
  have hr1 : 4 * p * (1 - p) < 1 := by nlinarith
  have hlim : Tendsto (fun m : ℕ => 2 * (4 * p * (1 - p)) ^ m) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul 2
  have hfail : Tendsto (fun m => 1 - maj p m) atTop (𝓝 0) := by
    refine squeeze_zero (fun m => ?_) (fun m => one_sub_maj_le hp.le hp1 m) hlim
    rw [one_sub_maj]
    exact sum_nonneg fun k _ => b_nonneg (by linarith) hp1 _ _
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hfail

end CondorcetJury
