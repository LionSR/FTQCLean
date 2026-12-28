/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Coding.Hamming
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Data.Nat.Choose.Sum

/-!
# Entropy bounds on binomial coefficients and on the volume of Hamming balls

Explicit, non-asymptotic forms of the estimate `log (n choose j) ≈ n * h(j / n)`:
`exp (n * h(j / n)) / (n + 1) ≤ n choose j ≤ exp (n * h(j / n))`, where `h` is the binary
entropy in natural units (`Real.binEntropy`), and the analogous bounds on the volume of a
Hamming ball over an alphabet of `q` letters in terms of the `q`-ary entropy
(`Real.qaryEntropy`, also in natural units). The asymptotic forms of the Hamming and
Gilbert-Varshamov bounds and their quantum versions follow from these.

In the book's notation, with logarithms to base `q`: the function `h_q` of equation (4.22) is
`Real.binEntropy x / Real.log q`, and `x * log_q (q - 1) + h_q x` is
`Real.qaryEntropy q x / Real.log q`.

Source: Gottesman, Lemma 4.17 and equations (4.21) to (4.29), pp. 72 to 73; used again in
Section 7.1 (equation (7.2)) and Section 7.2.

## Main statements

* `Nat.choose_le_exp_binEntropy`, `Nat.exp_binEntropy_le_succ_mul_choose`: the two bounds on a
  binomial coefficient.
* `Nat.abs_log_choose_sub_le`: Lemma 4.17 with an explicit error term.
* `hammingBallCard_le_exp_qaryEntropy`: the volume of a ball of radius `t ≤ n * (1 - 1 / q)`.
* `exp_qaryEntropy_le_succ_mul_hammingBallCard`: the matching lower bound.
-/

open Real Finset

namespace Nat

/-- The terms of the binomial expansion of `(p + (1 - p)) ^ n` sum to one. -/
theorem sum_choose_mul_pow_mul_one_sub_pow (n : ℕ) (p : ℝ) :
    ∑ k ∈ range (n + 1), (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) = 1 := by
  have h := add_pow p (1 - p) n
  rw [add_sub_cancel, one_pow] at h
  exact (sum_congr rfl fun k _ ↦ by ring).trans h.symm

/-- Consecutive terms of the binomial expansion of `(p + (1 - p)) ^ n`:
`b (k + 1) * ((k + 1) * (1 - p)) = b k * ((n - k) * p)`. -/
theorem choose_succ_mul_pow_mul_one_sub_pow {n k : ℕ} (hk : k < n) (p : ℝ) :
    (n.choose (k + 1) : ℝ) * p ^ (k + 1) * (1 - p) ^ (n - (k + 1)) * ((k + 1) * (1 - p)) =
      (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) * (((n - k : ℕ) : ℝ) * p) := by
  have h : ((n.choose (k + 1) * (k + 1) : ℕ) : ℝ) = ((n.choose k * (n - k) : ℕ) : ℝ) := by
    rw [choose_succ_right_eq]
  push_cast at h
  rw [show (1 - p) ^ (n - k) = (1 - p) ^ (n - (k + 1)) * (1 - p) by
    rw [← pow_succ]; congr 1; omega]
  linear_combination (p ^ k * p * (1 - p) ^ (n - (k + 1)) * (1 - p)) * h

/-- At `p = j / n`, the exponential of `n` times the binary entropy of `p` is the inverse of
`p ^ j * (1 - p) ^ (n - j)`. -/
theorem exp_binEntropy_mul_pow_mul_one_sub_pow {n j : ℕ} (hj : j ≤ n) :
    exp (n * binEntropy (j / n)) * ((j / n : ℝ) ^ j * (1 - j / n) ^ (n - j)) = 1 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · simp
  rcases hj.eq_or_lt with rfl | hjn
  · have : (j : ℝ) ≠ 0 := by positivity
    simp [this]
  have hn : (0 : ℝ) < n := by exact_mod_cast hj0.trans hjn
  set p : ℝ := j / n with hp
  have hp0 : 0 < p := by positivity
  have hp1 : 0 < 1 - p := by
    rw [hp, sub_pos, div_lt_one hn]; exact_mod_cast hjn
  have hnp : (n : ℝ) * p = j := by rw [hp]; field_simp
  have hnq : (n : ℝ) * (1 - p) = ((n - j : ℕ) : ℝ) := by
    rw [Nat.cast_sub hj, mul_sub, hnp, mul_one]
  have : (n : ℝ) * binEntropy p = j * Real.log p⁻¹ + ((n - j : ℕ) : ℝ) * Real.log (1 - p)⁻¹ := by
    rw [binEntropy, mul_add, ← mul_assoc, ← mul_assoc, hnp, hnq]
  rw [this, exp_add, exp_natCast_mul, exp_natCast_mul, exp_log (by positivity),
    exp_log (by positivity), inv_pow, inv_pow]
  field_simp

/-- The terms of the binomial expansion of `(p + (1 - p)) ^ n` are nonnegative for
`0 ≤ p ≤ 1`. -/
theorem choose_mul_pow_mul_one_sub_pow_nonneg (n k : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) := by
  have : 0 ≤ 1 - p := by linarith
  positivity

/-- At `p = j / n`, the terms of the binomial expansion of `(p + (1 - p)) ^ n` decrease after the
term `j`. -/
private theorem choose_mul_pow_le_of_le {n j k : ℕ} (hjk : j ≤ k) (hk : k ≤ n) :
    (n.choose k : ℝ) * (j / n : ℝ) ^ k * (1 - j / n) ^ (n - k) ≤
      (n.choose j : ℝ) * (j / n : ℝ) ^ j * (1 - j / n) ^ (n - j) := by
  induction k, hjk using Nat.le_induction with
  | base => rfl
  | succ k hjk ih =>
    refine le_trans ?_ (ih (by omega))
    have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hp1 : 0 < 1 - (j / n : ℝ) := by
      rw [sub_pos, div_lt_one hn]; exact_mod_cast (by omega : j < n)
    have hle : ((n - k : ℕ) : ℝ) * (j / n) ≤ ((k : ℝ) + 1) * (1 - j / n) := by
      rw [Nat.cast_sub (by omega)]
      have : (j : ℝ) ≤ k := by exact_mod_cast hjk
      have hnp : (n : ℝ) * (j / n) = j := by field_simp
      nlinarith
    refine le_of_mul_le_mul_right ?_ (by positivity : 0 < ((k : ℝ) + 1) * (1 - j / n))
    rw [choose_succ_mul_pow_mul_one_sub_pow (by omega)]
    exact mul_le_mul_of_nonneg_left hle
      (choose_mul_pow_mul_one_sub_pow_nonneg n k (by positivity) (by linarith))

/-- At `p = j / n`, the term `j` of the binomial expansion of `(p + (1 - p)) ^ n` is the largest
one. -/
theorem choose_mul_pow_le_choose_mul_pow {n j k : ℕ} (hj : j ≤ n) (hk : k ≤ n) :
    (n.choose k : ℝ) * (j / n : ℝ) ^ k * (1 - j / n) ^ (n - k) ≤
      (n.choose j : ℝ) * (j / n : ℝ) ^ j * (1 - j / n) ^ (n - j) := by
  rcases le_total j k with hjk | hkj
  · exact choose_mul_pow_le_of_le hjk hk
  · -- exchange the two outcomes: `p ↦ 1 - p`, `k ↦ n - k`
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Nat.le_zero.1 hj, Nat.le_zero.1 hk]
    have h := choose_mul_pow_le_of_le (Nat.sub_le_sub_left hkj n) (Nat.sub_le n k)
    have hp : (((n - j : ℕ) : ℝ) / n) = 1 - j / n := by
      rw [Nat.cast_sub hj]; field_simp
    simpa only [hp, sub_sub_cancel, Nat.choose_symm hj, Nat.choose_symm hk, Nat.sub_sub_self hj,
      Nat.sub_sub_self hk, mul_right_comm] using h

/-- For `j ≤ n`, the ratio `j / n` is at most one. -/
theorem cast_div_cast_le_one {n j : ℕ} (hj : j ≤ n) : (j / n : ℝ) ≤ 1 :=
  div_le_one_of_le₀ (by exact_mod_cast hj) n.cast_nonneg

/-- For `j ≤ n`, `n * (j / n) = j`, also when `n = 0`. -/
theorem cast_mul_cast_div_cast {n j : ℕ} (hj : j ≤ n) : (n : ℝ) * (j / n) = j := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Nat.le_zero.1 hj]
  · field_simp

/-- For `0 ≤ p ≤ 1`, each term of the binomial expansion of `(p + (1 - p)) ^ n` is at most
one. -/
theorem choose_mul_pow_le_one {n k : ℕ} (hk : k ≤ n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) ≤ 1 :=
  (single_le_sum (f := fun i ↦ (n.choose i : ℝ) * p ^ i * (1 - p) ^ (n - i))
    (fun i _ ↦ choose_mul_pow_mul_one_sub_pow_nonneg n i hp0 hp1)
    (mem_range.2 (by omega))).trans_eq (sum_choose_mul_pow_mul_one_sub_pow n p)

/-- A binomial coefficient is at most the exponential of `n` times the binary entropy of
`j / n` (Gottesman, Lemma 4.17, p. 72, upper half). -/
theorem choose_le_exp_binEntropy {n j : ℕ} (hj : j ≤ n) :
    (n.choose j : ℝ) ≤ exp (n * binEntropy (j / n)) := by
  have h1 := exp_binEntropy_mul_pow_mul_one_sub_pow hj
  have h2 := choose_mul_pow_le_one hj (p := (j / n : ℝ)) (by positivity)
    (cast_div_cast_le_one hj)
  calc (n.choose j : ℝ)
      = exp (n * binEntropy (j / n)) * (n.choose j * (j / n : ℝ) ^ j * (1 - j / n) ^ (n - j)) +
          n.choose j * (1 - exp (n * binEntropy (j / n)) *
            ((j / n : ℝ) ^ j * (1 - j / n) ^ (n - j))) := by ring
    _ ≤ exp (n * binEntropy (j / n)) := by
        rw [h1, sub_self, mul_zero, add_zero]
        exact mul_le_of_le_one_right (exp_pos _).le h2

/-- A binomial coefficient is at least the exponential of `n` times the binary entropy of
`j / n`, divided by `n + 1` (Gottesman, Lemma 4.17, p. 72, lower half). -/
theorem exp_binEntropy_le_succ_mul_choose {n j : ℕ} (hj : j ≤ n) :
    exp (n * binEntropy (j / n)) ≤ (n + 1) * (n.choose j : ℝ) := by
  have h1 := exp_binEntropy_mul_pow_mul_one_sub_pow hj
  have h2 : (1 : ℝ) ≤ (n + 1) * (n.choose j * (j / n : ℝ) ^ j * (1 - j / n) ^ (n - j)) := by
    calc (1 : ℝ) = _ := (sum_choose_mul_pow_mul_one_sub_pow n (j / n)).symm
      _ ≤ ∑ _k ∈ range (n + 1), (n.choose j * (j / n : ℝ) ^ j * (1 - j / n) ^ (n - j)) :=
          sum_le_sum fun k hk ↦ choose_mul_pow_le_choose_mul_pow hj
            (Nat.lt_succ_iff.1 (mem_range.1 hk))
      _ = _ := by simp
  calc exp (n * binEntropy (j / n)) = exp (n * binEntropy (j / n)) * 1 := (mul_one _).symm
    _ ≤ exp (n * binEntropy (j / n)) *
        ((n + 1) * (n.choose j * (j / n : ℝ) ^ j * (1 - j / n) ^ (n - j))) :=
        mul_le_mul_of_nonneg_left h2 (exp_pos _).le
    _ = (n + 1) * n.choose j *
        (exp (n * binEntropy (j / n)) * ((j / n : ℝ) ^ j * (1 - j / n) ^ (n - j))) := by ring
    _ = (n + 1) * (n.choose j : ℝ) := by rw [h1, mul_one]

/-- The entropy estimate of a binomial coefficient with an explicit error term:
`|log (n choose j) - n * h(j / n)| ≤ log (n + 1)` for all `j ≤ n`
(Gottesman, Lemma 4.17, p. 72).

**Book ambiguity:** the book states the estimate with an error `o(n)` and does not say how `j`
depends on `n`, and derives it from Stirling's formula. The estimate holds uniformly in
`j ≤ n` with error at most `log (n + 1)`, which is the statement here; in the book's
notation, with logarithms to base `q`, both sides are divided by `log q`. -/
theorem abs_log_choose_sub_le {n j : ℕ} (hj : j ≤ n) :
    |Real.log (n.choose j : ℝ) - (n : ℝ) * binEntropy (j / n)| ≤ Real.log ((n : ℝ) + 1) := by
  have hc : (0 : ℝ) < n.choose j := Nat.cast_pos.2 (choose_pos hj)
  have hup := Real.log_le_log hc (choose_le_exp_binEntropy hj)
  have hlow := Real.log_le_log (exp_pos _) (exp_binEntropy_le_succ_mul_choose hj)
  rw [Real.log_exp] at hup hlow
  rw [Real.log_mul (by positivity) hc.ne'] at hlow
  have : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith [n.cast_nonneg (α := ℝ)])
  rw [abs_sub_le_iff]
  constructor <;> linarith

end Nat

/-- For `t ≤ n` and `q ≥ 2`, `exp (n * H_q(t / n)) = (q - 1) ^ t * exp (n * h(t / n))`. -/
theorem exp_qaryEntropy_eq {q n t : ℕ} (hq : 2 ≤ q) (ht : t ≤ n) :
    exp (n * qaryEntropy q (t / n)) = ((q : ℝ) - 1) ^ t * exp (n * binEntropy (t / n)) := by
  have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  rw [qaryEntropy, mul_add, ← mul_assoc, Nat.cast_mul_cast_div_cast ht, exp_add, exp_natCast_mul]
  push_cast
  rw [exp_log hq1]

/-- The volume of a Hamming ball as a real number. -/
theorem cast_hammingBallCard {q : ℕ} (hq : 1 ≤ q) (n t : ℕ) :
    (hammingBallCard q n t : ℝ) = ∑ j ∈ range (t + 1), ((q : ℝ) - 1) ^ j * n.choose j := by
  simp [hammingBallCard, Nat.cast_sub hq]

/-- The volume of a Hamming ball of radius `t` in words of length `n` over `q` letters is at
most `exp (n * H_q(t / n))`, provided `t / n ≤ 1 - 1 / q`
(used for Gottesman, Theorem 4.18, p. 73, and Theorem 7.4). -/
theorem hammingBallCard_le_exp_qaryEntropy {q n t : ℕ} (hq : 2 ≤ q) (ht : t * q + n ≤ n * q) :
    (hammingBallCard q n t : ℝ) ≤ exp (n * qaryEntropy q (t / n)) := by
  have htn : t ≤ n := by nlinarith
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have htR : (t : ℝ) * q + n ≤ n * q := by exact_mod_cast ht
  set p : ℝ := t / n with hp
  have hnp : (n : ℝ) * p = t := Nat.cast_mul_cast_div_cast htn
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := Nat.cast_div_cast_le_one htn
  have hpq : p ≤ ((q : ℝ) - 1) * (1 - p) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [hp]; simp; linarith
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    refine le_of_mul_le_mul_left ?_ hnR
    rw [show (n : ℝ) * (((q : ℝ) - 1) * (1 - p)) = ((q : ℝ) - 1) * (n - n * p) by ring, hnp]
    nlinarith
  have h1 := Nat.exp_binEntropy_mul_pow_mul_one_sub_pow htn
  rw [← hp] at h1
  set E := exp (n * binEntropy p)
  rw [exp_qaryEntropy_eq hq htn, cast_hammingBallCard (by omega)]
  have hterm : ∀ j ∈ range (t + 1), ((q : ℝ) - 1) ^ j * n.choose j * (p ^ t * (1 - p) ^ (n - t)) ≤
      ((q : ℝ) - 1) ^ t * (n.choose j * p ^ j * (1 - p) ^ (n - j)) := by
    intro j hj
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (mem_range.1 hj))
    have hq1 : 0 ≤ (q : ℝ) - 1 := by linarith
    have h1p : 0 ≤ 1 - p := by linarith
    have hpow : p ^ m ≤ (((q : ℝ) - 1) * (1 - p)) ^ m := pow_le_pow_left₀ hp0 hpq m
    rw [show n - j = n - (j + m) + m by omega]
    calc ((q : ℝ) - 1) ^ j * n.choose j * (p ^ (j + m) * (1 - p) ^ (n - (j + m)))
        = (((q : ℝ) - 1) ^ j * n.choose j * p ^ j * (1 - p) ^ (n - (j + m))) * p ^ m := by ring
      _ ≤ (((q : ℝ) - 1) ^ j * n.choose j * p ^ j * (1 - p) ^ (n - (j + m))) *
          (((q : ℝ) - 1) * (1 - p)) ^ m := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = _ := by rw [mul_pow]; ring
  calc ∑ j ∈ range (t + 1), ((q : ℝ) - 1) ^ j * n.choose j
      = E * ∑ j ∈ range (t + 1),
          ((q : ℝ) - 1) ^ j * n.choose j * (p ^ t * (1 - p) ^ (n - t)) := by
        rw [mul_sum]
        exact sum_congr rfl fun j _ ↦ by
          rw [show E * (((q : ℝ) - 1) ^ j * n.choose j * (p ^ t * (1 - p) ^ (n - t))) =
            ((q : ℝ) - 1) ^ j * n.choose j * (E * (p ^ t * (1 - p) ^ (n - t))) by ring, h1,
            mul_one]
    _ ≤ E * (((q : ℝ) - 1) ^ t *
          ∑ j ∈ range (t + 1), (n.choose j * p ^ j * (1 - p) ^ (n - j))) := by
        refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
        rw [mul_sum]
        exact sum_le_sum hterm
    _ ≤ E * (((q : ℝ) - 1) ^ t * 1) := by
        have hq1 : 0 ≤ (q : ℝ) - 1 := by linarith
        gcongr
        exact (sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega))
          fun i _ _ ↦ Nat.choose_mul_pow_mul_one_sub_pow_nonneg n i hp0 hp1).trans_eq
          (Nat.sum_choose_mul_pow_mul_one_sub_pow n p)
    _ = ((q : ℝ) - 1) ^ t * E := by ring

/-- The volume of a Hamming ball of radius `t ≤ n` is at least `exp (n * H_q(t / n)) / (n + 1)`
(used for Gottesman, Theorem 4.16, p. 72, and Theorem 7.1, p. 109). -/
theorem exp_qaryEntropy_le_succ_mul_hammingBallCard {q n t : ℕ} (hq : 2 ≤ q) (ht : t ≤ n) :
    exp (n * qaryEntropy q (t / n)) ≤ (n + 1) * (hammingBallCard q n t : ℝ) := by
  have hq1 : (0 : ℝ) ≤ (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hball : ((q : ℝ) - 1) ^ t * n.choose t ≤ hammingBallCard q n t := by
    rw [cast_hammingBallCard (by omega)]
    exact single_le_sum (f := fun j ↦ ((q : ℝ) - 1) ^ j * n.choose j)
      (fun j _ ↦ by positivity) (self_mem_range_succ t)
  rw [exp_qaryEntropy_eq hq ht]
  calc ((q : ℝ) - 1) ^ t * exp (n * binEntropy (t / n))
      ≤ ((q : ℝ) - 1) ^ t * ((n + 1) * n.choose t) :=
        mul_le_mul_of_nonneg_left (Nat.exp_binEntropy_le_succ_mul_choose ht) (by positivity)
    _ = (n + 1) * (((q : ℝ) - 1) ^ t * n.choose t) := by ring
    _ ≤ (n + 1) * (hammingBallCard q n t : ℝ) := by gcongr

/-! ### Monotonicity of `n ↦ n * binEntropy (k / n)` -/

namespace Real

/-- For `k > 0`, the function `n ↦ n * binEntropy (k / n)` is strictly increasing on `[k, ∞)`
(used to bound `n * h(k / n)` from above when `n ≤ n'`; corrects the misprint in
Fawzi–Grospellier–Leverrier, arXiv:1808.03821v1, proof of Theorem 13, which calls it decreasing). -/
theorem strictMonoOn_mul_binEntropy_div {k : ℝ} (hk : 0 < k) :
    StrictMonoOn (fun n : ℝ ↦ n * binEntropy (k / n)) (Set.Ici k) := by
  let g : ℝ → ℝ := fun n ↦ -k * log k + n * log n - (n - k) * log (n - k)
  have hEq : ∀ n ∈ Set.Ici k, n * binEntropy (k / n) = g n := by
    intro n hn
    have hnk : k ≤ n := hn
    have hn0 : 0 < n := hk.trans_le hnk
    rcases hnk.eq_or_lt with rfl | hlt
    · simp [g, div_self hn0.ne']
    · have hsub : 0 < n - k := sub_pos.2 hlt
      have h1 : 1 - k / n = (n - k) / n := by field_simp
      rw [binEntropy, h1, inv_div, inv_div, mul_add, ← mul_assoc, ← mul_assoc,
        mul_div_cancel₀ _ hn0.ne', mul_div_cancel₀ _ hn0.ne',
        log_div hn0.ne' hk.ne', log_div hn0.ne' hsub.ne']
      simp only [g]
      ring
  have hcont : ContinuousOn g (Set.Ici k) := by
    have hc1 : Continuous fun n : ℝ ↦ n * log n := continuous_mul_log
    have hc2 : Continuous fun n : ℝ ↦ (n - k) * log (n - k) :=
      continuous_mul_log.comp (continuous_id.sub continuous_const)
    exact ((continuous_const.add hc1).sub hc2).continuousOn
  have hderiv : ∀ n ∈ interior (Set.Ici k), 0 < deriv g n := by
    intro n hn
    rw [interior_Ici] at hn
    have hlt : k < n := hn
    have hn0 : 0 < n := hk.trans hlt
    have hsub : 0 < n - k := sub_pos.2 hlt
    have hd1 : HasDerivAt (fun x : ℝ ↦ x * log x) (log n + 1) n := by
      have h := (hasDerivAt_id' n).fun_mul (hasDerivAt_log hn0.ne')
      simpa [mul_inv_cancel₀ hn0.ne', add_comm] using h
    have hd2 : HasDerivAt (fun x : ℝ ↦ (x - k) * log (x - k)) (log (n - k) + 1) n := by
      have hlin : HasDerivAt (fun x : ℝ ↦ x - k) 1 n := by
        simpa using (hasDerivAt_id' n).fun_sub (hasDerivAt_const n k)
      have hlog : HasDerivAt (fun x : ℝ ↦ log (x - k)) (1 / (n - k)) n :=
        hlin.log hsub.ne'
      have h := hlin.fun_mul hlog
      simpa [mul_inv_cancel₀ hsub.ne', add_comm] using h
    have hdg : HasDerivAt g (log n - log (n - k)) n := by
      have h := ((hasDerivAt_const n (-k * log k)).fun_add hd1).fun_sub hd2
      convert h using 1
      ring
    rw [hdg.deriv]
    exact sub_pos.2 (log_lt_log hsub (by linarith))
  have hgMono : StrictMonoOn g (Set.Ici k) :=
    strictMonoOn_of_deriv_pos (convex_Ici k) hcont hderiv
  intro x hx y hy hxy
  dsimp only
  rw [hEq x hx, hEq y hy]
  exact hgMono hx hy hxy

/-- For `k > 0`, `n ↦ n * binEntropy (k / n)` is not antitone on `[k, ∞)` (counterexample at
`n = k < 2 * k`). -/
theorem not_antitoneOn_mul_binEntropy_div {k : ℝ} (hk : 0 < k) :
    ¬ AntitoneOn (fun n : ℝ ↦ n * binEntropy (k / n)) (Set.Ici k) := by
  intro hanti
  have hmem1 : k ∈ Set.Ici k := Set.mem_Ici.2 le_rfl
  have hmem2 : 2 * k ∈ Set.Ici k := Set.mem_Ici.2 (by linarith)
  have hle := hanti hmem1 hmem2 (by linarith)
  have hlt := strictMonoOn_mul_binEntropy_div hk hmem1 hmem2 (by linarith)
  linarith

end Real
