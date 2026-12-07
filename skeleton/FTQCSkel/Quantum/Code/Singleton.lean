/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.Quantum.Code.Erasure

/-!
# The quantum Singleton bound

A code of dimension at least two and distance `d` on `n` sites has `n > 2 (d - 1)`: otherwise
the sites split into two sets, each of which could be erased and restored from the other, and
the encoded state would be cloned. The quantum Singleton bound sharpens this to
`K q^(2 (d - 1)) ≤ q^n` for sites of dimension `q`.

Source: Gottesman, Section 7.2, Theorem 7.3 and Lemma 7.4 (p. 112).

## Main statements

* `QCode.two_mul_add_one_le_card_of_distGE`: Lemma 7.4, for any register and any dimension at
  least two of the code.
* `QCode.singleton_bound`: Theorem 7.3.
* `QCode.singleton_bound_pow`: the same for `K = q^k`: `k + 2 δ ≤ n`.
-/

open Matrix

namespace QCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*} [Fintype α] [DecidableEq α]

-- SKEL unit=quantum.singleton size=L route=if `card ι ≤ 2 * δ`, cover the sites by two sets `A`,
--   `B` of at most `δ` sites; by `detects_supportedOperators_iff_reducedOn` the reduced states
--   on `A` and on `B` do not depend on the codeword; for orthogonal unit codewords `ψ`, `φ`
--   the cross terms `Tr_B |ψ⟩⟨φ|` vanish, so the supports of the reduced states of `ψ` and
--   `φ` on `B` are orthogonal and equal, hence zero
/-- A code of dimension at least two and distance at least `δ + 1` has more than `2 δ` sites
(Gottesman, Lemma 7.4, p. 112, which states `n - 1 ≥ 2 (d - 1)` for an `((n, q, d))_q` code).
The register may have any local dimensions.

**Book ambiguity:** the lemma is stated for codes of dimension `q`; the proof uses only that
the dimension is at least two, and for dimension one the statement is false. -/
theorem two_mul_add_one_le_card_of_distGE {X : ι → Type*} [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] {Q : QCode (∀ i, X i)} {δ : ℕ}
    (hK : 2 ≤ Module.finrank ℂ Q) (h : DistGE Q (δ + 1)) : 2 * δ + 1 ≤ Fintype.card ι := by
  sorry

-- SKEL unit=quantum.singleton size=XL route=split the sites into `A`, `B` of `δ` sites
--   each and the rest `C` (possible by `two_mul_add_one_le_card_of_distGE`); purify the
--   maximally mixed state of the code with a reference `R`; correctability of the erasure of
--   `A` gives `S(RA) = S(R) + S(A)`, likewise for `B`; purity and subadditivity give
--   `S(R) ≤ S(C) ≤ log |C|`. Needs von Neumann entropy with subadditivity
/-- **Quantum Singleton bound** (Gottesman, Theorem 7.3, p. 112): a code on `n` sites of local
dimension `q`, of dimension `K ≥ 2` and distance at least `δ + 1`, satisfies
`K * q^(2 δ) ≤ q^n`; for `K = q^k` and `d = δ + 1` this is `n - k ≥ 2 (d - 1)`.

**Book erratum:** the theorem is stated without a condition on the dimension. It is false for
codes of dimension one (`k = 0`): a product state is a code of dimension one in which every
operator is detectable. The hypothesis `2 ≤ K` is necessary. -/
theorem singleton_bound {Q : QCode (ι → α)} {δ : ℕ} (hK : 2 ≤ Module.finrank ℂ Q)
    (h : DistGE Q (δ + 1)) :
    Module.finrank ℂ Q * Fintype.card α ^ (2 * δ) ≤ Fintype.card α ^ Fintype.card ι := by
  sorry

/-- The quantum Singleton bound in the form of the book (Gottesman, Theorem 7.3, p. 112): a
code on `n` sites of local dimension `q ≥ 2` that encodes `k ≥ 1` systems of dimension `q`
with distance at least `δ + 1` satisfies `k + 2 δ ≤ n`. -/
theorem singleton_bound_pow {Q : QCode (ι → α)} {k δ : ℕ} (hq : 2 ≤ Fintype.card α)
    (hk : 1 ≤ k) (hK : Module.finrank ℂ Q = Fintype.card α ^ k) (h : DistGE Q (δ + 1)) :
    k + 2 * δ ≤ Fintype.card ι := by
  have h2 : 2 ≤ Module.finrank ℂ Q := by
    rw [hK]
    calc 2 ≤ Fintype.card α := hq
      _ = Fintype.card α ^ 1 := (pow_one _).symm
      _ ≤ Fintype.card α ^ k := Nat.pow_le_pow_right (by omega) hk
  have h3 := singleton_bound h2 h
  rw [hK, ← pow_add] at h3
  exact (Nat.pow_le_pow_iff_right hq).mp h3

end QCode
