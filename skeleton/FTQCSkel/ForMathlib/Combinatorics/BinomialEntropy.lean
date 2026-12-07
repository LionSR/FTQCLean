/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.ForMathlib.Coding.Hamming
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

open Real

namespace Nat

-- SKEL unit=formathlib.entropy size=M route=1 = (p + (1 - p))^n ≥ the term j, with p = j / n
/-- A binomial coefficient is at most the exponential of `n` times the binary entropy of
`j / n` (Gottesman, Lemma 4.17, p. 72, upper half). -/
theorem choose_le_exp_binEntropy {n j : ℕ} (hj : j ≤ n) :
    (n.choose j : ℝ) ≤ exp (n * binEntropy (j / n)) := by
  sorry

-- SKEL unit=formathlib.entropy size=M route=the term j is the largest term of (p + (1 - p))^n
/-- A binomial coefficient is at least the exponential of `n` times the binary entropy of
`j / n`, divided by `n + 1` (Gottesman, Lemma 4.17, p. 72, lower half). -/
theorem exp_binEntropy_le_succ_mul_choose {n j : ℕ} (hj : j ≤ n) :
    exp (n * binEntropy (j / n)) ≤ (n + 1) * (n.choose j : ℝ) := by
  sorry

-- SKEL unit=formathlib.entropy size=S route=logarithms of the two bounds above
/-- The entropy estimate of a binomial coefficient with an explicit error term:
`|log (n choose j) - n * h(j / n)| ≤ log (n + 1)` for all `j ≤ n`
(Gottesman, Lemma 4.17, p. 72).

**Book ambiguity:** the book states the estimate with an error `o(n)` and does not say how `j`
depends on `n`, and derives it from Stirling's formula. The estimate holds uniformly in
`j ≤ n` with error at most `log (n + 1)`, which is the statement here; in the book's
notation, with logarithms to base `q`, both sides are divided by `log q`. -/
theorem abs_log_choose_sub_le {n j : ℕ} (hj : j ≤ n) :
    |Real.log (n.choose j : ℝ) - (n : ℝ) * binEntropy (j / n)| ≤ Real.log ((n : ℝ) + 1) := by
  sorry

end Nat

-- SKEL unit=formathlib.entropy size=M route=1 ≥ the terms j ≤ t of (p + (1 - p))^n with p = t / n
/-- The volume of a Hamming ball of radius `t` in words of length `n` over `q` letters is at
most `exp (n * H_q(t / n))`, provided `t / n ≤ 1 - 1 / q`
(used for Gottesman, Theorem 4.18, p. 73, and Theorem 7.4). -/
theorem hammingBallCard_le_exp_qaryEntropy {q n t : ℕ} (hq : 2 ≤ q) (ht : t * q + n ≤ n * q) :
    (hammingBallCard q n t : ℝ) ≤ exp (n * qaryEntropy q (t / n)) := by
  sorry

-- SKEL unit=formathlib.entropy size=S route=keep the term j = t, exp_binEntropy_le_succ_mul_choose
/-- The volume of a Hamming ball of radius `t ≤ n` is at least `exp (n * H_q(t / n)) / (n + 1)`
(used for Gottesman, Theorem 4.16, p. 72, and Theorem 7.1, p. 109). -/
theorem exp_qaryEntropy_le_succ_mul_hammingBallCard {q n t : ℕ} (hq : 2 ≤ q) (ht : t ≤ n) :
    exp (n * qaryEntropy q (t / n)) ≤ (n + 1) * (hammingBallCard q n t : ℝ) := by
  sorry
