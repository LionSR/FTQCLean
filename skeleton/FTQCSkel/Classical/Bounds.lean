/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.Classical.Dual
import FTQCSkel.ForMathlib.Combinatorics.BinomialEntropy

/-!
# Bounds on classical codes

The Hamming (sphere-packing) bound, the Gilbert-Varshamov bound and the Singleton bound for
codes over an arbitrary finite alphabet, perfect codes, maximum distance separable (MDS)
codes, and the theorem that the dual of a linear MDS code is MDS.

The exact bounds are stated with the volume `hammingBallCard q n t` of a Hamming ball. The
asymptotic forms are stated as inequalities valid for every length, with natural logarithms:
dividing by `n * log q` gives the book's form.

Source: Gottesman, Section 4.5 (Theorems 4.16, 4.18, 4.19 and 4.20, Definitions 4.14 and
4.15).

## Main definitions

* `ClassicalCode.IsPerfect C t`: equality in the Hamming bound (Definition 4.14).
* `ClassicalCode.IsMDS C`: equality in the Singleton bound (Definition 4.15).

## Main statements

* `ClassicalCode.hamming_bound`, `ClassicalCode.hamming_bound_entropy`: Theorem 4.16.
* `ClassicalCode.gilbert_varshamov`, `ClassicalCode.gilbert_varshamov_entropy`,
  `LinearCode.gilbert_varshamov`: Theorem 4.18 and the remark on linear codes after it.
* `ClassicalCode.singleton_bound`, `LinearCode.singleton_bound`: Theorem 4.19.
* `LinearCode.IsMDS.dual`: Theorem 4.20.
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

/-! ### The Singleton bound -/

-- SKEL unit=classical.bounds size=M route=deleting d coordinates is injective on C
/-- The Singleton bound: a code of distance at least `d + 1` with `K` words of length `n ≥ d`
over `q` letters satisfies `K * q ^ d ≤ q ^ n`
(Gottesman, Theorem 4.19, p. 74, in the general form its proof gives). -/
theorem singleton_bound {C : ClassicalCode α ι} {d : ℕ} (hd : d ≤ Fintype.card ι)
    (hC : ((d + 1 : ℕ) : ℕ∞) ≤ minDist C) :
    C.ncard * Fintype.card α ^ d ≤ Fintype.card α ^ Fintype.card ι := by
  sorry

-- SKEL unit=classical.bounds size=S route=singleton_bound at d + 1 = minDist, compare exponents
/-- The Singleton bound for a code with `q ^ k` words and at least two words:
`d + k ≤ n + 1`, that is, `n - k ≥ d - 1` (Gottesman, Theorem 4.19, equation (4.32), p. 74).

**Book erratum:** the proof writes the parameters of the code as `(n, q ^ K, d)`; it is
`(n, q ^ k, d)`. The hypothesis that the code has at least two words is implicit in the book,
which does not define the distance otherwise. -/
theorem minDist_add_le_of_ncard_eq_pow {C : ClassicalCode α ι} {k : ℕ}
    (hK : C.ncard = Fintype.card α ^ k) (hC : C.Nontrivial) :
    minDist C + k ≤ Fintype.card ι + 1 := by
  sorry

/-- A code with `q ^ k` words is maximum distance separable (MDS) if it meets the Singleton
bound with equality: `d + k = n + 1` (Gottesman, Definition 4.15, p. 75). -/
def IsMDS (C : ClassicalCode α ι) : Prop :=
  ∃ k : ℕ, C.ncard = Fintype.card α ^ k ∧ minDist C + k = Fintype.card ι + 1

end ClassicalCode

namespace LinearCode

variable {K ι : Type*} [Field K] [DecidableEq K] [Fintype ι]

-- SKEL unit=classical.bounds size=M route=a nonzero codeword vanishing on k - 1 chosen coordinates
/-- The Singleton bound for a nonzero linear code: `d + k ≤ n + 1`
(Gottesman, Theorem 4.19, p. 74). It holds over every field. -/
theorem singleton_bound (C : LinearCode K ι) (hC : C ≠ ⊥) :
    ClassicalCode.minDist (C : Set (ι → K)) + finrank K C ≤ Fintype.card ι + 1 := by
  sorry

/-- A linear code is MDS if `d + k = n + 1` (Gottesman, Definition 4.15, p. 75). -/
def IsMDS (C : LinearCode K ι) : Prop :=
  ClassicalCode.minDist (C : Set (ι → K)) + finrank K C = Fintype.card ι + 1

-- SKEL unit=classical.bounds size=S route=the number of words is q ^ finrank and q ≥ 2
/-- A linear code is MDS if and only if its set of codewords is MDS. -/
theorem isMDS_iff [Fintype K] (C : LinearCode K ι) :
    IsMDS C ↔ ClassicalCode.IsMDS (C : Set (ι → K)) := by
  sorry

-- SKEL unit=classical.bounds size=M route=projection of C to any k coordinates is a bijection
/-- The dual of a linear MDS code of dimension `k < n` has distance `k + 1`
(Gottesman, Theorem 4.20, p. 75).

**Book ambiguity:** the theorem is stated for MDS codes in general, but the dual exists only
for linear codes, and the range of `k` is not given. The code must be linear, and `k < n`: for
`k = n` the code is everything and its dual is zero. (`0 < k` holds for every MDS code with the
conventions of this library.) -/
theorem IsMDS.minDist_dual {C : LinearCode K ι} (hC : IsMDS C)
    (hk : finrank K C < Fintype.card ι) :
    ClassicalCode.minDist (C.dual : Set (ι → K)) = (finrank K C + 1 : ℕ) := by
  sorry

/-- The dual of a linear MDS code of dimension `k < n` is MDS
(Gottesman, Theorem 4.20, p. 75). -/
theorem IsMDS.dual {C : LinearCode K ι} (hC : IsMDS C) (hk : finrank K C < Fintype.card ι) :
    IsMDS C.dual := by
  have h1 := finrank_dual_add_finrank C
  rw [IsMDS, hC.minDist_dual hk]
  have h2 : finrank K C + 1 + finrank K C.dual = Fintype.card ι + 1 := by omega
  exact_mod_cast h2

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
