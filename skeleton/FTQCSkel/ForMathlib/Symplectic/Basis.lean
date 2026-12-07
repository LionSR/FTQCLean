/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.ForMathlib.Symplectic.Basic
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.SymplecticGroup

/-!
# Symplectic families and symplectic bases

A *symplectic family* for a bilinear form `B` is a pair of families `x z : κ → V` with
`B (x i) (x j) = 0`, `B (z i) (z j) = 0` and `B (z i) (x j) = 1` if `i = j` and `0` otherwise.
For an alternating form the other mixed values follow: `B (x i) (z j) = -1` if `i = j` and `0`
otherwise. The orientation is chosen so that, for the standard form `z · x' - x · z'` on
`ι ⊕ ι → K`, the coordinate vectors form a symplectic family, and so that the Gram matrix of a
symplectic basis indexed by `κ ⊕ κ` (first the `x i`, then the `z i`) is Mathlib's `Matrix.J`.

In the stabilizer formalism `z` holds the vectors of a commuting family (stabilizer generators,
logical `Z` operators) and `x` their partners.

Source: Gottesman, Section 3.4.3 (the constructions in the proofs of Lemma 3.15, Proposition 3.16
and Theorem 3.11), Section 6.1.2, Section 8.1.

## Main definitions

* `LinearMap.BilinForm.IsSymplecticFamily`: the predicate on a pair of families.
* `LinearMap.BilinForm.IsSymplecticFamily.basis`: a symplectic family with `2 |κ| = dim V` as a
  basis indexed by `κ ⊕ κ`.

## Main statements

* `LinearMap.BilinForm.IsSymplecticFamily.linearIndependent`: a symplectic family of an
  alternating form is linearly independent.
* `LinearMap.BilinForm.exists_isSymplecticFamily_basis`: an alternating nondegenerate form on a
  finite-dimensional space has a symplectic basis; in particular the dimension is even.
* `LinearMap.BilinForm.IsSymplecticFamily.exists_extend_isotropic`: a symplectic family together
  with an independent isotropic family orthogonal to it can be completed by partners.
* `LinearMap.BilinForm.IsSymplecticFamily.exists_extend_basis`: a symplectic family extends to a
  symplectic basis.
-/

open Module
open LinearMap (BilinForm)

namespace LinearMap.BilinForm

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {B : BilinForm K V}
  {κ μ : Type*}

/-- A pair of families `x z : κ → V` is a symplectic family for `B` when `B` vanishes on pairs of
`x`'s and on pairs of `z`'s, and `B (z i) (x j)` is `1` for `i = j` and `0` otherwise. -/
structure IsSymplecticFamily (B : BilinForm K V) (x z : κ → V) : Prop where
  /-- The form vanishes on pairs of `x`'s. -/
  apply_x_x : ∀ i j, B (x i) (x j) = 0
  /-- The form vanishes on pairs of `z`'s. -/
  apply_z_z : ∀ i j, B (z i) (z j) = 0
  /-- A `z` and its partner `x` pair to one. -/
  apply_z_x_self : ∀ i, B (z i) (x i) = 1
  /-- A `z` and an `x` with different indices are orthogonal. -/
  apply_z_x_of_ne : ∀ i j, i ≠ j → B (z i) (x j) = 0

namespace IsSymplecticFamily

variable {x z : κ → V}

/-- In a symplectic family of an alternating form, `B (x i) (z i) = -1`. -/
theorem apply_x_z_self (h : B.IsSymplecticFamily x z) (hA : B.IsAlt) (i : κ) :
    B (x i) (z i) = -1 := by
  rw [← hA.neg_eq, h.apply_z_x_self]

/-- In a symplectic family of an alternating form, `B (x i) (z j) = 0` for `i ≠ j`. -/
theorem apply_x_z_of_ne (h : B.IsSymplecticFamily x z) (hA : B.IsAlt) {i j : κ} (hij : i ≠ j) :
    B (x i) (z j) = 0 := by
  rw [← hA.neg_eq, h.apply_z_x_of_ne j i hij.symm, neg_zero]

/-- A symplectic family restricts along any injective map of indices. -/
theorem comp (h : B.IsSymplecticFamily x z) {f : μ → κ} (hf : Function.Injective f) :
    B.IsSymplecticFamily (x ∘ f) (z ∘ f) where
  apply_x_x _ _ := h.apply_x_x _ _
  apply_z_z _ _ := h.apply_z_z _ _
  apply_z_x_self _ := h.apply_z_x_self _
  apply_z_x_of_ne _ _ hij := h.apply_z_x_of_ne _ _ (hf.ne hij)

-- SKEL unit=symp.basis size=M route=pair a vanishing combination with each `z i` and each `x i`
/-- A symplectic family of an alternating form is linearly independent: the `x`'s and the `z`'s
together, indexed by `κ ⊕ κ`. -/
theorem linearIndependent (h : B.IsSymplecticFamily x z) (hA : B.IsAlt) :
    LinearIndependent K (Sum.elim x z) := by
  sorry

-- SKEL unit=symp.basis size=S route=`linearIndependent` and `LinearIndependent.fintype_card_le_finrank`
/-- A symplectic family of an alternating form on a finite-dimensional space has at most half
the dimension many pairs. -/
theorem two_mul_card_le [FiniteDimensional K V] [Fintype κ] (h : B.IsSymplecticFamily x z)
    (hA : B.IsAlt) : 2 * Fintype.card κ ≤ finrank K V := by
  sorry

/-- A symplectic family of an alternating form with `2 |κ| = dim V`, as a basis indexed by
`κ ⊕ κ`: first the `x i`, then the `z i`. -/
noncomputable def basis [FiniteDimensional K V] [Fintype κ] (h : B.IsSymplecticFamily x z)
    (hA : B.IsAlt) (hcard : finrank K V = 2 * Fintype.card κ) : Basis (κ ⊕ κ) K V :=
  basisOfLinearIndependentOfCardEqFinrank' _ (h.linearIndependent hA)
    (by rw [Fintype.card_sum, hcard, two_mul])

@[simp]
theorem basis_inl [FiniteDimensional K V] [Fintype κ] (h : B.IsSymplecticFamily x z)
    (hA : B.IsAlt) (hcard : finrank K V = 2 * Fintype.card κ) (i : κ) : h.basis hA hcard (Sum.inl i) = x i := by
  simp [basis]

@[simp]
theorem basis_inr [FiniteDimensional K V] [Fintype κ] (h : B.IsSymplecticFamily x z)
    (hA : B.IsAlt) (hcard : finrank K V = 2 * Fintype.card κ) (i : κ) : h.basis hA hcard (Sum.inr i) = z i := by
  simp [basis]

-- SKEL unit=symp.basis size=S route=entrywise from the four fields and `apply_x_z_*`
/-- The Gram matrix of a symplectic basis is Mathlib's `Matrix.J`. -/
theorem toMatrix_basis [FiniteDimensional K V] [Fintype κ] [DecidableEq κ]
    (h : B.IsSymplecticFamily x z) (hA : B.IsAlt) (hcard : finrank K V = 2 * Fintype.card κ) :
    BilinForm.toMatrix (h.basis hA hcard) B = Matrix.J κ K := by
  sorry

-- SKEL unit=symp.basis size=L route=split off `span (x, z)`, work in its complement, induct on `μ`
/-- Completion by partners. Let `(x, z)` be a symplectic family of an alternating nondegenerate
form on a finite-dimensional space, and let `u` be a linearly independent family of pairwise
orthogonal vectors, all orthogonal to every `x i` and `z i`. Then there are partners `w` such
that `(x, w)` and `(z, u)` together form a symplectic family indexed by `κ ⊕ μ`. This is the
linear algebra behind completing stabilizer generators and logical operators to a full set of
canonical generators (Gottesman, proofs of Proposition 3.16 and Theorem 3.11, p. 58). -/
theorem exists_extend_isotropic [FiniteDimensional K V] (hB : B.Nondegenerate) (hA : B.IsAlt)
    (h : B.IsSymplecticFamily x z) (u : μ → V) (hu : LinearIndependent K u)
    (huu : ∀ i j, B (u i) (u j) = 0) (hux : ∀ i j, B (u i) (x j) = 0)
    (huz : ∀ i j, B (u i) (z j) = 0) :
    ∃ w : μ → V, B.IsSymplecticFamily (Sum.elim x w) (Sum.elim z u) := by
  sorry

-- SKEL unit=symp.basis size=L route=the complement of `span (x, z)` is nondegenerate; induct on dim
/-- A symplectic family of an alternating nondegenerate form on a finite-dimensional space
extends to a symplectic basis: there are `m` further pairs with `dim V = 2 (|κ| + m)`. -/
theorem exists_extend_basis [FiniteDimensional K V] [Fintype κ] (hB : B.Nondegenerate)
    (hA : B.IsAlt) (h : B.IsSymplecticFamily x z) :
    ∃ (m : ℕ) (x' z' : Fin m → V), B.IsSymplecticFamily (Sum.elim x x') (Sum.elim z z') ∧
      finrank K V = 2 * (Fintype.card κ + m) := by
  sorry

end IsSymplecticFamily

-- SKEL unit=symp.basis size=S route=`exists_extend_basis` for the empty family
/-- An alternating nondegenerate form on a finite-dimensional space has a symplectic basis. -/
theorem exists_isSymplecticFamily_basis [FiniteDimensional K V] (hB : B.Nondegenerate)
    (hA : B.IsAlt) :
    ∃ (n : ℕ) (x z : Fin n → V), B.IsSymplecticFamily x z ∧ finrank K V = 2 * n := by
  sorry

-- SKEL unit=symp.basis size=S route=from `exists_isSymplecticFamily_basis`
/-- A finite-dimensional space with an alternating nondegenerate form has even dimension. -/
theorem IsAlt.even_finrank_of_nondegenerate [FiniteDimensional K V] (hA : B.IsAlt)
    (hB : B.Nondegenerate) : Even (finrank K V) := by
  sorry

end LinearMap.BilinForm
