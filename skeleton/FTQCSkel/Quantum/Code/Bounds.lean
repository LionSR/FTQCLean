/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.Quantum.Code.Distance
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Data.Nat.Choose.Basic

/-!
# Degenerate codes and bounds for general quantum codes

A code that corrects a set of errors is *degenerate* for it when some nonzero error in the
span of the set annihilates the code, so that distinct errors act in the same way on
codewords. For a nondegenerate code the images of the code under a basis of the errors are
linearly independent subspaces, which gives the quantum Hamming bound. The quantum Singleton
bound holds for all codes of dimension at least two.

Source: Gottesman, Definition 2.2 (p. 37), Definition 2.5 (p. 38), Theorem 7.2 (p. 111),
Lemma 7.4 and Theorem 7.3 (p. 112).

## Main definitions

* `QCode.IsDegenerate Q 𝓔`: some nonzero element of the span of `𝓔` annihilates `Q`.
* `QCode.IsDegenerateFor Q t`: `Q` is degenerate for the `t`-site errors (Definition 2.5).

## Main statements

* `QCode.isDegenerate_iff_rank_lt`: for a linearly independent family of errors, degeneracy
  means that the matrix `C` of the error-correction conditions has rank less than the number
  of errors (the form of Definition 2.2).
* `QCode.Corrects.finrank_mul_finrank_span_le`: the Hamming bound for an arbitrary error set:
  `K * dim (span 𝓔) ≤ dim` of the space the errors map into.
* `finrank_siteErrors`: the number of independent errors of weight at most `t`.
* `QCode.hamming_bound`: Theorem 7.2.
* `QCode.two_mul_add_one_le_card_of_distGE`: Lemma 7.4.
* `QCode.singleton_bound`: Theorem 7.3.
-/

open Matrix

namespace QCode

section Degenerate

variable {m n : Type*} [Fintype n]

/-- The code `Q` is degenerate for the set `𝓔` of errors: some nonzero error in the span of
`𝓔` annihilates every codeword. For a code that corrects `𝓔` and a linearly independent
`𝓔`, this is the condition that the matrix `C` of the error-correction conditions has rank
less than the number of errors (Gottesman, Definition 2.2, p. 37; see
`QCode.isDegenerate_iff_rank_lt`). The definition depends only on the span of `𝓔`, which is
what the second sentence of Definition 2.2 asks for.

For the zero code the matrix `C` is not determined; with this definition the zero code is
degenerate for every error set with a nonzero element. -/
def IsDegenerate (Q : QCode n) (𝓔 : Set (Matrix m n ℂ)) : Prop :=
  ∃ E ∈ Submodule.span ℂ 𝓔, E ≠ 0 ∧ ∀ ψ ∈ Q, E *ᵥ ψ = 0

@[simp]
theorem isDegenerate_span_iff {Q : QCode n} {𝓔 : Set (Matrix m n ℂ)} :
    IsDegenerate Q (Submodule.span ℂ 𝓔 : Set (Matrix m n ℂ)) ↔ IsDegenerate Q 𝓔 := by
  rw [IsDegenerate, IsDegenerate, Submodule.span_eq]

variable [Fintype m]

-- SKEL unit=quantum.degenerate size=M route=`C` is positive semidefinite, so `rank C < |κ|`
--   iff some `x ≠ 0` has `star x ⬝ᵥ C *ᵥ x = 0`, iff `∑ b, x b • E b` annihilates `Q`
--   (its squared length on a codeword is `star x ⬝ᵥ C *ᵥ x` times that of the codeword);
--   linear independence turns `x ≠ 0` into `∑ b, x b • E b ≠ 0`
/-- Degeneracy in the form of Definition 2.2 (Gottesman, p. 37): for a nonzero code `Q` that
corrects a linearly independent finite family `E` of errors, with matrix `C` of constants in
the error-correction conditions, the code is degenerate exactly when the rank of `C` is less
than the number of errors.

**Book ambiguity:** Definition 2.2 treats a linearly dependent error set through "a minimal
spanning set"; that the answer does not depend on the choice is not argued. Here it is
immediate, because `QCode.IsDegenerate` depends only on the span. -/
theorem isDegenerate_iff_rank_lt {κ : Type*} [Fintype κ] [DecidableEq κ] {Q : QCode n}
    (hQ : Q ≠ ⊥) {E : κ → Matrix m n ℂ} (hE : LinearIndependent ℂ E) {C : Matrix κ κ ℂ}
    (hC : ∀ a b, ∀ ψ ∈ Q, ∀ φ ∈ Q,
      star (E a *ᵥ ψ) ⬝ᵥ (E b *ᵥ φ) = C a b * (star ψ ⬝ᵥ φ)) :
    IsDegenerate Q (Set.range E) ↔ C.rank < Fintype.card κ := by
  sorry

-- SKEL unit=quantum.bounds size=L route=choose a basis `F a` of `span 𝓔` and an orthonormal
--   basis `b j` of `Q`; the Gram matrix of the vectors `F a *ᵥ b j` is `C ⊗ 1` with `C`
--   positive definite by nondegeneracy, so the `K * dim (span 𝓔)` vectors are linearly
--   independent in a space of dimension `Fintype.card m`
/-- **Hamming bound for an arbitrary error set** (Gottesman, proof of Theorem 7.2, p. 111):
if the code `Q` corrects the set `𝓔` of errors and is not degenerate for it, then the
dimension of `Q` times the dimension of the span of `𝓔` is at most the dimension of the
space the errors map into. -/
theorem Corrects.finrank_mul_finrank_span_le {Q : QCode n} {𝓔 : Set (Matrix m n ℂ)}
    (h : Corrects Q 𝓔) (hnd : ¬ IsDegenerate Q 𝓔) :
    Module.finrank ℂ Q * Module.finrank ℂ (Submodule.span ℂ 𝓔) ≤ Fintype.card m := by
  sorry

end Degenerate

section Register

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The code `Q` on a register is degenerate for the `t`-site errors. For a code of distance
`2 t + 1` this is the notion of a degenerate code (Gottesman, Definition 2.5, p. 38).

**Book ambiguity:** Definition 2.5 covers only odd distances and leaves the even case to an
informal remark. The predicate here takes `t` as an argument and makes no choice. -/
def IsDegenerateFor {X : ι → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (Q : QCode (∀ i, X i)) (t : ℕ) : Prop :=
  IsDegenerate Q (siteErrors X t : Set (Matrix (∀ i, X i) (∀ i, X i) ℂ))

end Register

end QCode

section Count

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*} [Fintype α] [DecidableEq α]

-- SKEL unit=quantum.bounds size=L route=fix a basis of `Matrix α α ℂ` that contains `1`
--   (matrix units off the diagonal, `1`, and `single a a 1 - single a₀ a₀ 1`); the products
--   `piKron` of basis elements are a basis of all operators, and those with at most `t`
--   factors different from `1` are a basis of `siteErrors`; count them by the set of sites
--   carrying a factor different from `1`
/-- The dimension of the space of `t`-site errors on `n` sites of local dimension `q ≥ 1` is
`∑ j ≤ t, (n choose j) (q² - 1)^j` (Gottesman, proof of Theorem 7.2, p. 111, where the
count is made with Pauli operators for `q = 2`). -/
theorem finrank_siteErrors [Nonempty α] (t : ℕ) :
    Module.finrank ℂ (siteErrors (fun _ : ι ↦ α) t) =
      ∑ j ∈ Finset.range (t + 1),
        (Fintype.card ι).choose j * (Fintype.card α ^ 2 - 1) ^ j := by
  sorry

end Count

namespace QCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*} [Fintype α] [DecidableEq α]

-- SKEL unit=quantum.bounds size=S route=`distGE_iff_corrects_siteErrors`, then
--   `Corrects.finrank_mul_finrank_span_le` with `finrank_siteErrors`; the cases of an empty
--   basis type are trivial because the code is zero or the register is empty
/-- **Quantum Hamming bound** (Gottesman, Theorem 7.2, p. 111): a code on `n` sites of local
dimension `q`, of dimension `K` and distance at least `2 t + 1`, that is not degenerate for
the `t`-site errors satisfies `K * ∑ j ≤ t, (n choose j) (q² - 1)^j ≤ q^n`. -/
theorem hamming_bound {Q : QCode (ι → α)} {t : ℕ} (h : DistGE Q (2 * t + 1))
    (hnd : ¬ IsDegenerateFor Q t) :
    Module.finrank ℂ Q *
      ∑ j ∈ Finset.range (t + 1), (Fintype.card ι).choose j * (Fintype.card α ^ 2 - 1) ^ j ≤
      Fintype.card α ^ Fintype.card ι := by
  sorry

-- SKEL unit=quantum.bounds size=L route=if `card ι ≤ 2 * δ`, cover the sites by two sets `A`,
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

-- SKEL unit=quantum.bounds_entropic size=XL route=split the sites into `A`, `B` of `δ` sites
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

end QCode
