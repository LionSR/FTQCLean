/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.Classical.Linear
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic

/-!
# Reed-Muller codes: definition and dimension

The binary Reed-Muller code `R(r, m)` has length `2 ^ m`. Its coordinates are indexed here by
the points `x : Fin m → ZMod 2` themselves, and a word is a function of the point. The code is
spanned by the monomials `x ↦ ∏ i ∈ S, x i` in at most `r` distinct variables; in the book's
notation the variable `x i` is the vector `v_i` and a monomial is a product of distinct `v_i`.
Indexing by points instead of by the numbers `0, …, 2 ^ m - 1` removes the choice of a bit
order: the book's coordinate `j` is the point whose entries are the binary digits of `j`.

Source: Gottesman, Section 4.2.3 (Definitions 4.9 and 4.10, Theorem 4.7, and the dimension
in Theorem 4.8).

## Main definitions

* `reedMullerMonomial S`: the product of the variables in `S`, as a word of length `2 ^ m`.
* `reedMuller r m`: the Reed-Muller code `R(r, m)`.

## Main statements

* `hammingNorm_reedMullerMonomial`, `linearIndependent_reedMullerMonomial`: the monomials have
  weight `2 ^ (m - #S)` and are linearly independent.
* `finrank_reedMuller`: the dimension in Theorem 4.8.
* `finrank_reedMuller_one`, `two_mul_hammingNorm_of_mem_reedMuller_one`: Theorem 4.7.
-/

open Finset Function Module

variable {m : ℕ}

/-- The monomial `x ↦ ∏ i ∈ S, x i` in the variables `S`, as a binary word indexed by the
points `x : Fin m → ZMod 2`. In the book's notation it is the product of the vectors `v_i`,
`i ∈ S` (Gottesman, Definitions 4.9 and 4.10, pp. 66-67). -/
def reedMullerMonomial (S : Finset (Fin m)) : (Fin m → ZMod 2) → ZMod 2 :=
  fun x => ∏ i ∈ S, x i

@[simp]
theorem reedMullerMonomial_apply (S : Finset (Fin m)) (x : Fin m → ZMod 2) :
    reedMullerMonomial S x = ∏ i ∈ S, x i :=
  rfl

@[simp]
theorem reedMullerMonomial_empty : reedMullerMonomial (∅ : Finset (Fin m)) = 1 := by
  ext x
  simp

@[simp]
theorem reedMullerMonomial_singleton (i : Fin m) :
    reedMullerMonomial {i} = fun x : Fin m → ZMod 2 => x i := by
  ext x
  simp

/-- The Reed-Muller code `R(r, m)`: the binary code of length `2 ^ m` spanned by the monomials
in at most `r` distinct variables (Gottesman, Definition 4.9, p. 66, for `r = 1`, and
Definition 4.10, p. 67).

**Book ambiguity:** the book takes all products of up to `r` of the vectors `v_i` without
saying whether a factor may be repeated. Since `v_i * v_i = v_i` the span is the same either
way; the definition here uses distinct factors. For `r > m` the code is all of the space, as
for `r = m`. -/
def reedMuller (r m : ℕ) : LinearCode (ZMod 2) (Fin m → ZMod 2) :=
  Submodule.span (ZMod 2) (reedMullerMonomial '' {S : Finset (Fin m) | #S ≤ r})

theorem reedMullerMonomial_mem_reedMuller {r : ℕ} {S : Finset (Fin m)} (hS : #S ≤ r) :
    reedMullerMonomial S ∈ reedMuller r m :=
  Submodule.subset_span ⟨S, hS, rfl⟩

theorem one_mem_reedMuller (r m : ℕ) : (1 : (Fin m → ZMod 2) → ZMod 2) ∈ reedMuller r m := by
  rw [← reedMullerMonomial_empty]
  exact reedMullerMonomial_mem_reedMuller (by simp)

/-- The Reed-Muller codes of a given length increase with the order. -/
theorem reedMuller_mono {r r' : ℕ} (h : r ≤ r') (m : ℕ) : reedMuller r m ≤ reedMuller r' m :=
  Submodule.span_mono (Set.image_mono fun _ hS => le_trans hS h)

-- SKEL unit=classical.reedmuller size=S route=monomials of degree ≤ 1 are 1 and the variables
/-- The first-order Reed-Muller code is spanned by the all-ones word and the `m` coordinate
functions (Gottesman, Definition 4.9, p. 66). -/
theorem reedMuller_one (m : ℕ) :
    reedMuller 1 m = Submodule.span (ZMod 2)
      (insert 1 (Set.range fun (i : Fin m) (x : Fin m → ZMod 2) => x i)) := by
  sorry

/-! ### Weights and independence of the monomials -/

-- SKEL unit=classical.reedmuller size=M route=the support is the points equal to 1 on S
/-- A monomial in `s` distinct variables has weight `2 ^ (m - s)`
(Gottesman, proof of Theorem 4.8, p. 67). -/
theorem hammingNorm_reedMullerMonomial (S : Finset (Fin m)) :
    hammingNorm (reedMullerMonomial S) * 2 ^ #S = 2 ^ m := by
  sorry

-- SKEL unit=classical.reedmuller size=L route=evaluate at the indicator of a minimal S, induct
/-- The monomials in distinct variables are linearly independent
(Gottesman, proof of Theorem 4.8, p. 67).

**Book erratum:** the proof of Theorem 4.8 uses that every Boolean function is a sum of
monomials (the algebraic normal form) without an argument. -/
theorem linearIndependent_reedMullerMonomial (m : ℕ) :
    LinearIndependent (ZMod 2) (reedMullerMonomial : Finset (Fin m) → _) := by
  sorry

-- SKEL unit=classical.reedmuller size=S route=2 ^ m independent words in a space of that rank
/-- The Reed-Muller code of order at least `m` is the whole space
(Gottesman, proof of Theorem 4.8, p. 67). -/
theorem reedMuller_eq_top {r m : ℕ} (h : m ≤ r) : reedMuller r m = ⊤ := by
  sorry

/-! ### Parameters -/

-- SKEL unit=classical.reedmuller size=M route=independent monomials, count subsets by size
/-- The dimension of `R(r, m)` is `∑ i ≤ r, (m choose i)`
(Gottesman, Theorem 4.8 and equation (4.12), p. 67). -/
theorem finrank_reedMuller (r m : ℕ) :
    finrank (ZMod 2) (reedMuller r m) = ∑ i ∈ range (r + 1), m.choose i := by
  sorry

/-- The dimension of `R(1, m)` is `m + 1` (Gottesman, Theorem 4.7, p. 66). -/
theorem finrank_reedMuller_one (m : ℕ) : finrank (ZMod 2) (reedMuller 1 m) = m + 1 := by
  rw [finrank_reedMuller]
  simp [Finset.sum_range_succ, add_comm]

-- SKEL unit=classical.reedmuller size=M route=a nonconstant affine function is balanced
/-- Every word of `R(1, m)` other than the zero word and the all-ones word has weight
`2 ^ (m - 1)` (Gottesman, Theorem 4.7, p. 66). -/
theorem two_mul_hammingNorm_of_mem_reedMuller_one {x : (Fin m → ZMod 2) → ZMod 2}
    (hx : x ∈ reedMuller 1 m) (h0 : x ≠ 0) (h1 : x ≠ 1) : 2 * hammingNorm x = 2 ^ m := by
  sorry
