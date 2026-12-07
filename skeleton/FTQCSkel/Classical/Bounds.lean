/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.Classical.Linear
import FTQCSkel.ForMathlib.Combinatorics.BinomialEntropy

/-!
# The Hamming bound and the Gilbert-Varshamov bound

The Hamming (sphere-packing) bound and the Gilbert-Varshamov bound for codes over an arbitrary
finite alphabet, and perfect codes.

The exact bounds are stated with the volume `hammingBallCard q n t` of a Hamming ball. The
asymptotic forms are stated as inequalities valid for every length, with natural logarithms:
dividing by `n * log q` gives the book's form.

Source: Gottesman, Sections 4.5.1 and 4.5.2 (Theorems 4.16 and 4.18, Definition 4.14).

## Main definitions

* `ClassicalCode.IsPerfect C t`: equality in the Hamming bound (Definition 4.14).

## Main statements

* `ClassicalCode.hamming_bound`, `ClassicalCode.hamming_bound_entropy`: Theorem 4.16.
* `ClassicalCode.gilbert_varshamov`, `ClassicalCode.gilbert_varshamov_entropy`,
  `LinearCode.gilbert_varshamov`: Theorem 4.18 and the remark on linear codes after it.
* `LinearCode.isPerfect_one_iff`: the perfect codes of distance 3.
-/

open Finset Function Module

namespace ClassicalCode

variable {α ι : Type*} [Fintype ι] [Fintype α] [DecidableEq α]

/-! ### The Hamming bound -/

-- SKEL unit=classical.bounds size=M route=disjoint balls of radius t, card_hammingDist_le
/-- The Hamming bound: a code of distance at least `2 * t + 1` with `K` words of length `n`
over `q` letters satisfies `K * ∑ j ≤ t, (q - 1) ^ j * (n choose j) ≤ q ^ n`
(Gottesman, Theorem 4.16, equation (4.20), p. 72). -/
theorem hamming_bound {C : ClassicalCode α ι} {t : ℕ}
    (hC : ((2 * t + 1 : ℕ) : ℕ∞) ≤ minDist C) :
    C.ncard * hammingBallCard (Fintype.card α) (Fintype.card ι) t ≤
      Fintype.card α ^ Fintype.card ι := by
  sorry

-- SKEL unit=classical.bounds size=M route=hamming_bound, lower bound on the ball volume
/-- The entropy form of the Hamming bound, valid for every length:
`log K + n * H_q(t / n) ≤ n * log q + log (n + 1)`, with `H_q` the `q`-ary entropy in natural
units (Gottesman, Theorem 4.16, equation (4.21), p. 72).

**Book erratum:** equation (4.21) is printed without an error term, as
`log_q K / n ≤ 1 - (t / n) log_q (q - 1) - h_q (t / n)` "for large `n`". As printed it is
false: the binary Hamming codes violate it for every `r ≥ 3` (for the [7,4,3] code the left
side is `4 / 7` and the right side is about `0.41`). The inequality holds with the additional
term `log_q (n + 1) / n` on the right, which is what is stated here after multiplication by
`n * log q`. -/
theorem hamming_bound_entropy {C : ClassicalCode α ι} {t : ℕ} (hα : 2 ≤ Fintype.card α)
    (ht : t ≤ Fintype.card ι) (hC : ((2 * t + 1 : ℕ) : ℕ∞) ≤ minDist C) :
    Real.log C.ncard +
        Fintype.card ι * Real.qaryEntropy (Fintype.card α) (t / Fintype.card ι) ≤
      Fintype.card ι * Real.log (Fintype.card α) + Real.log ((Fintype.card ι : ℝ) + 1) := by
  sorry

/-- A code of distance at least `2 * t + 1` is perfect if it meets the Hamming bound with
equality: the balls of radius `t` around the codewords cover all words
(Gottesman, Definition 4.14, p. 73). -/
def IsPerfect (C : ClassicalCode α ι) (t : ℕ) : Prop :=
  ((2 * t + 1 : ℕ) : ℕ∞) ≤ minDist C ∧
    C.ncard * hammingBallCard (Fintype.card α) (Fintype.card ι) t =
      Fintype.card α ^ Fintype.card ι

-- SKEL unit=classical.bounds size=M route=disjoint balls cover all words iff the counts agree
/-- A code of distance at least `2 * t + 1` is perfect if and only if every word is within
distance `t` of a codeword (Gottesman, text after Definition 4.14, p. 73). -/
theorem isPerfect_iff_forall_exists {C : ClassicalCode α ι} {t : ℕ}
    (hC : ((2 * t + 1 : ℕ) : ℕ∞) ≤ minDist C) :
    IsPerfect C t ↔ ∀ y : ι → α, ∃ x ∈ C, hammingDist x y ≤ t := by
  sorry

/-! ### The Gilbert-Varshamov bound -/

-- SKEL unit=classical.bounds size=M route=induction on K: K - 1 balls of radius d miss a word
/-- The Gilbert-Varshamov bound: if `K * ∑ j ≤ d, (q - 1) ^ j * (n choose j) ≤ q ^ n`, there is
a code with `K` words of length `n` over `q` letters and distance at least `d + 1`
(Gottesman, Theorem 4.18, equation (4.30), p. 73, with `d + 1` in place of the book's `d`).

**Book ambiguity:** the book claims a code of distance `d`; the proof gives distance at least
`d`, which is the statement here. -/
theorem gilbert_varshamov (α ι : Type*) [Fintype ι] [Fintype α] [DecidableEq α] {K d : ℕ}
    (h : K * hammingBallCard (Fintype.card α) (Fintype.card ι) d ≤
      Fintype.card α ^ Fintype.card ι) :
    ∃ C : ClassicalCode α ι, C.ncard = K ∧ ((d + 1 : ℕ) : ℕ∞) ≤ minDist C := by
  sorry

-- SKEL unit=classical.bounds size=M route=gilbert_varshamov, upper bound on the ball volume
/-- The entropy form of the Gilbert-Varshamov bound, valid for every length: if
`d / n ≤ 1 - 1 / q` and `log K + n * H_q(d / n) ≤ n * log q`, there is a code with `K` words
and distance at least `d` (Gottesman, Theorem 4.18, equation (4.31), p. 73).

**Book erratum:** equation (4.31) is printed without the restriction `d / n ≤ 1 - 1 / q`.
Without it the statement is false: for `q = 2` and `d = n` it would give a binary code with
`2 ^ n` words and distance `n`. With the restriction it holds for every `n`, not only for
large `n`. -/
theorem gilbert_varshamov_entropy (α ι : Type*) [Fintype ι] [Fintype α] [DecidableEq α]
    {K d : ℕ} (hα : 2 ≤ Fintype.card α)
    (hd : d * Fintype.card α + Fintype.card ι ≤ Fintype.card ι * Fintype.card α)
    (h : Real.log K + Fintype.card ι * Real.qaryEntropy (Fintype.card α) (d / Fintype.card ι) ≤
      Fintype.card ι * Real.log (Fintype.card α)) :
    ∃ C : ClassicalCode α ι, C.ncard = K ∧ (d : ℕ∞) ≤ minDist C := by
  sorry

end ClassicalCode

namespace LinearCode

variable {K ι : Type*} [Field K] [DecidableEq K] [Fintype ι]

-- SKEL unit=classical.bounds size=M route=count generator matrices with a light nonzero codeword
/-- The Gilbert-Varshamov bound for linear codes: if
`q ^ k * ∑ j ≤ d, (q - 1) ^ j * (n choose j) ≤ q ^ n`, there is a linear code of dimension `k`
and distance at least `d + 1` (Gottesman, remark after Theorem 4.18, p. 74, stated there
without proof for `q = 2`). -/
theorem gilbert_varshamov (K ι : Type*) [Field K] [Fintype K] [DecidableEq K] [Fintype ι]
    {k d : ℕ}
    (h : Fintype.card K ^ k * hammingBallCard (Fintype.card K) (Fintype.card ι) d ≤
      Fintype.card K ^ Fintype.card ι) :
    ∃ C : LinearCode K ι, finrank K C = k ∧
      ((d + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set (ι → K)) := by
  sorry

-- SKEL unit=classical.bounds size=S route=unfold IsPerfect; q ^ k * (1 + (q - 1) n) = q ^ n
/-- A linear code of dimension `n - r` and distance at least 3 is perfect if and only if
`1 + (q - 1) * n = q ^ r` (Gottesman, text after Definition 4.14, p. 73). -/
theorem isPerfect_one_iff [Fintype K] (C : LinearCode K ι) {r : ℕ}
    (hr : finrank K C + r = Fintype.card ι)
    (hC : (3 : ℕ∞) ≤ ClassicalCode.minDist (C : Set (ι → K))) :
    ClassicalCode.IsPerfect (C : Set (ι → K)) 1 ↔
      1 + (Fintype.card K - 1) * Fintype.card ι = Fintype.card K ^ r := by
  sorry

end LinearCode
