/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.Classical.Dual

/-!
# The Singleton bound and maximum distance separable codes

The Singleton bound for codes over an arbitrary finite alphabet and for linear codes over any
field, maximum distance separable (MDS) codes, and the theorem that the dual of a linear MDS
code is MDS.

Source: Gottesman, Sections 4.5.3 and 4.5.4 (Theorems 4.19 and 4.20, Definition 4.15).

## Main definitions

* `ClassicalCode.IsMDS C`, `LinearCode.IsMDS C`: equality in the Singleton bound
  (Definition 4.15).

## Main statements

* `ClassicalCode.singleton_bound`, `LinearCode.singleton_bound`: Theorem 4.19.
* `LinearCode.IsMDS.minDist_dual`, `LinearCode.IsMDS.dual`: Theorem 4.20.
-/

open Finset Function Module

namespace ClassicalCode

variable {α ι : Type*} [Fintype ι] [Fintype α] [DecidableEq α]

/-! ### The Singleton bound -/

-- SKEL unit=classical.mds size=M route=deleting d coordinates is injective on C
/-- The Singleton bound: a code of distance at least `d + 1` with `K` words of length `n ≥ d`
over `q` letters satisfies `K * q ^ d ≤ q ^ n`
(Gottesman, Theorem 4.19, p. 74, in the general form its proof gives). -/
theorem singleton_bound {C : ClassicalCode α ι} {d : ℕ} (hd : d ≤ Fintype.card ι)
    (hC : ((d + 1 : ℕ) : ℕ∞) ≤ minDist C) :
    C.ncard * Fintype.card α ^ d ≤ Fintype.card α ^ Fintype.card ι := by
  sorry

-- SKEL unit=classical.mds size=S route=singleton_bound at d + 1 = minDist, compare exponents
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

-- SKEL unit=classical.mds size=M route=a nonzero codeword vanishing on k - 1 chosen coordinates
/-- The Singleton bound for a nonzero linear code: `d + k ≤ n + 1`
(Gottesman, Theorem 4.19, p. 74). It holds over every field. -/
theorem singleton_bound (C : LinearCode K ι) (hC : C ≠ ⊥) :
    ClassicalCode.minDist (C : Set (ι → K)) + finrank K C ≤ Fintype.card ι + 1 := by
  sorry

/-- A linear code is MDS if `d + k = n + 1` (Gottesman, Definition 4.15, p. 75). -/
def IsMDS (C : LinearCode K ι) : Prop :=
  ClassicalCode.minDist (C : Set (ι → K)) + finrank K C = Fintype.card ι + 1

-- SKEL unit=classical.mds size=S route=the number of words is q ^ finrank and q ≥ 2
/-- A linear code is MDS if and only if its set of codewords is MDS
(Gottesman, Definition 4.15, p. 75). -/
theorem isMDS_iff [Fintype K] (C : LinearCode K ι) :
    IsMDS C ↔ ClassicalCode.IsMDS (C : Set (ι → K)) := by
  sorry

-- SKEL unit=classical.mds size=M route=projection of C to any k coordinates is a bijection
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

end LinearCode
