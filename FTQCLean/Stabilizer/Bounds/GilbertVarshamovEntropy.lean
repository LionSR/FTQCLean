/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Bounds.Counting
import FTQCLean.ForMathlib.Combinatorics.BinomialEntropy
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# The quantum Gilbert–Varshamov bound in entropy form

**Theorem 7.1, eq. (7.2)** (Gottesman, p. 109): for large `n`, an `((n, 2 ^ k, d))` code exists
if `k / n ≤ 1 - (d / n) log₂ 3 - h(d / n)`, with `h` the binary entropy of eq. (4.22). Multiplied
by `n log 2`, the condition reads `k log 2 + n (x log 3 + h(x)) ≤ n log 2` with `x = d / n` and
natural logarithms, and `x log 3 + h(x)` is the `4`-ary entropy `Real.qaryEntropy 4 x`. The form
proved here has no error term: the condition gives a stabilizer code for every `n`, which is
stronger than the book's "for large `n`".

The argument bounds the volume of the Hamming ball of radius `d` over `4` letters by
`exp (n qaryEntropy 4 (d / n))` (`hammingBallCard_le_exp_qaryEntropy`, valid for `d ≤ 3 n / 4`)
and applies the counting form (7.1), `StabCode.exists_distGE_of_gilbertVarshamov`. No
hypothesis on `d` is needed: when `d / n > 3 / 4` the condition forces `k = 0`, because
`qaryEntropy 4 x ≥ log 2` there (`Real.log_two_le_qaryEntropy_four`), and a stabilizer with no
encoded qubit has distance `⊤`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 7.1, Theorem 7.1, eq. (7.2), with eq. (4.22).

## Main statements

* `Real.log_two_le_qaryEntropy_four`: `log 2 ≤ qaryEntropy 4 x` for `x > 3 / 4`.
* `StabCode.exists_distGE_of_qaryEntropy`: eq. (7.2) multiplied by `n log 2`.
* `StabCode.exists_distGE_of_rate_le`: eq. (7.2) as printed, with binary logarithms.

These statements supersede `StabCode.exists_distGE_of_gilbertVarshamov_entropy`, whose
hypotheses `k ≤ n` and `d / n ≤ 3 / 4` both follow from the entropy inequality: the bound (7.2)
needs no side condition, and the restriction to `d / n ≤ 3 / 4` is not an erratum of the book.
-/

open Real Finset

namespace Real

/-- The `4`-ary entropy is at least `log 2` above `3 / 4`; on `(3 / 4, 1]` because
`(3 / 4) log 3 > log 2`, and above `1` (where `binEntropy` is the extension of Mathlib) by the
inequality `log t ≥ 1 - 1 / t`, with equality at `x = 3 / 2`. -/
theorem log_two_le_qaryEntropy_four {x : ℝ} (hx : 3 / 4 < x) : log 2 ≤ qaryEntropy 4 x := by
  have h3 : log (((4 : ℕ) : ℤ) - 1 : ℤ) = log 3 := by norm_num
  rw [qaryEntropy, h3]
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  have h16 : 4 * log 2 ≤ 3 * log 3 := by
    have h := log_le_log (show (0 : ℝ) < 2 ^ 4 by norm_num) (show (2 : ℝ) ^ 4 ≤ 3 ^ 3 by norm_num)
    rw [log_pow, log_pow] at h
    push_cast at h
    exact h
  rcases le_or_gt x 1 with hx1 | hx1
  · have hb := binEntropy_nonneg (by linarith) hx1
    nlinarith
  · have hx0 : 0 < x := by linarith
    have hy : 0 < x - 1 := by linarith
    have hb : binEntropy x = -(x * log x) + (x - 1) * log (x - 1) := by
      rw [binEntropy, log_inv, log_inv, show (1 - x) = -(x - 1) by ring, log_neg_eq_log]
      ring
    have h1 := one_sub_inv_le_log_of_pos (x := 3 * (x - 1) / x) (by positivity)
    rw [log_div (by positivity) hx0.ne', log_mul (by norm_num) hy.ne'] at h1
    have h1' : (x - 1) * (1 - (3 * (x - 1) / x)⁻¹) = x - 1 - x / 3 := by
      field_simp
    have h2 := one_sub_inv_le_log_of_pos (x := 3 / (2 * x)) (by positivity)
    rw [log_div (by norm_num) (by positivity), log_mul (by norm_num) hx0.ne'] at h2
    have h2' : 1 - (3 / (2 * x))⁻¹ = 1 - 2 * x / 3 := by
      field_simp
    rw [h2'] at h2
    have h1m := mul_le_mul_of_nonneg_left h1 hy.le
    rw [h1'] at h1m
    rw [hb]
    nlinarith

end Real

namespace StabCode

variable {ι : Type*} [Fintype ι]

/-- **Quantum Gilbert–Varshamov bound, entropy form** (Gottesman, Theorem 7.1, eq. (7.2),
p. 109): on `n` qubits, if `k log 2 + n (x log 3 + h(x)) ≤ n log 2` for `x = d / n`, that is
`k / n ≤ 1 - (d / n) log₂ 3 - h₂(d / n)`, there is a stabilizer with `k` encoded qubits and
distance at least `d`. The `4`-ary entropy `qaryEntropy 4 x` is `x log 3 + binEntropy x`. -/
theorem exists_distGE_of_qaryEntropy {k d : ℕ}
    (h : k * log 2 + Fintype.card ι * qaryEntropy 4 (d / Fintype.card ι) ≤
      Fintype.card ι * log 2) :
    ∃ S : StabCode ι, S.numLogical = k ∧ S.DistGE d := by
  set n := Fintype.card ι
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · obtain ⟨S, hS, -⟩ := exists_distGE_of_gilbertVarshamov (ι := ι) (k := 0) (d := 0)
      (Nat.zero_le _) (by simp)
    exact ⟨S, hS, le_distance_iff.1 (by rw [distance_eq_top_iff.2 hS]; exact le_top)⟩
  have hn : 0 < n := by
    by_contra hn0
    have : n = 0 := by omega
    rw [this] at h
    have hk : (0 : ℝ) < k := by exact_mod_cast hkpos
    norm_num at h
    nlinarith
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hkpos
  have hq : qaryEntropy 4 (d / n) < log 2 := by
    by_contra hc
    push Not at hc
    nlinarith
  have hd : d * 4 + n ≤ n * 4 := by
    by_contra hc
    have hx : (3 : ℝ) / 4 < d / n := by
      rw [lt_div_iff₀ hnR]
      have : (n : ℝ) * 4 < d * 4 + n := by exact_mod_cast not_le.1 hc
      linarith
    exact absurd (Real.log_two_le_qaryEntropy_four hx) (not_le.2 hq)
  have hdn : d ≤ n := by omega
  have hqnn : 0 ≤ qaryEntropy 4 (d / n) := by
    have h3 : log (((4 : ℕ) : ℤ) - 1 : ℤ) = log 3 := by norm_num
    rw [qaryEntropy, h3]
    have := binEntropy_nonneg (p := d / n) (by positivity) (Nat.cast_div_cast_le_one hdn)
    have : 0 ≤ log 3 := log_nonneg (by norm_num)
    positivity
  have hk : k ≤ n := by
    have : (k : ℝ) * log 2 ≤ n * log 2 := by nlinarith
    exact_mod_cast le_of_mul_le_mul_right this hl2
  refine exists_distGE_of_gilbertVarshamov hk ?_
  have hball := hammingBallCard_le_exp_qaryEntropy (q := 4) (t := d) (n := n) (by norm_num) hd
  have hR : (2 : ℝ) ^ k * hammingBallCard 4 n d ≤ (2 : ℝ) ^ n :=
    calc (2 : ℝ) ^ k * hammingBallCard 4 n d
        ≤ (2 : ℝ) ^ k * exp (n * qaryEntropy 4 (d / n)) := by gcongr
      _ = exp (k * log 2 + n * qaryEntropy 4 (d / n)) := by
        rw [exp_add, ← log_pow, exp_log (by positivity)]
      _ ≤ exp (n * log 2) := exp_le_exp.2 h
      _ = (2 : ℝ) ^ n := by rw [← log_pow, exp_log (by positivity)]
  have hN : 2 ^ k * hammingBallCard 4 n d ≤ 2 ^ n := by exact_mod_cast hR
  refine le_trans (Nat.mul_le_mul_left _ ?_) hN
  rw [hammingBallCard]
  refine le_trans (le_of_eq (sum_congr rfl fun j _ => by rw [mul_comm])) ?_
  exact sum_le_sum_of_subset (range_subset_range.2 (Nat.le_succ d))

/-- **Quantum Gilbert–Varshamov bound, as printed** (Gottesman, Theorem 7.1, eq. (7.2), p. 109):
on `n > 0` qubits, if `k / n ≤ 1 - (d / n) log₂ 3 - h(d / n)`, with `h` the binary entropy of
eq. (4.22) in bits, there is a stabilizer with `k` encoded qubits and distance at least `d`. This
holds for every `n`, not only for large `n`. -/
theorem exists_distGE_of_rate_le {k d : ℕ} (hn : 0 < Fintype.card ι)
    (h : (k : ℝ) / Fintype.card ι ≤ 1 - (d : ℝ) / Fintype.card ι * logb 2 3 -
      binEntropy ((d : ℝ) / Fintype.card ι) / log 2) :
    ∃ S : StabCode ι, S.numLogical = k ∧ S.DistGE d := by
  refine exists_distGE_of_qaryEntropy ?_
  set n := Fintype.card ι
  set x : ℝ := (d : ℝ) / n
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  have h3 : log (((4 : ℕ) : ℤ) - 1 : ℤ) = log 3 := by norm_num
  rw [qaryEntropy, h3]
  rw [logb, div_le_iff₀ hnR] at h
  have key : (k : ℝ) * log 2 ≤ (n * log 2 - n * (x * log 3) - n * binEntropy x) := by
    have e : (1 - x * (log 3 / log 2) - binEntropy x / log 2) * n * log 2 =
        n * log 2 - n * (x * log 3) - n * binEntropy x := by
      field_simp
    rw [← e]
    exact mul_le_mul_of_nonneg_right h hl2.le
  linarith

end StabCode
