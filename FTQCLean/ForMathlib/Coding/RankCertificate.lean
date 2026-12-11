/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Rank certificates for explicit matrices

The rank of a matrix is not decidable by evaluation, but a one-sided inverse is a certificate
that can be checked by multiplying two explicit matrices: if `H * B = 1` then the rows of `H`
are linearly independent, so the rank of `H` is its number of rows, the map `x ↦ H *ᵥ x` is
onto, and its kernel has dimension `n - m`. Every explicit code of the library obtains its
dimension in this way.

Source: used for the dimension counts of Gottesman, Theorem 4.3 (p. 64) and Section 3.4.

## Main statements

* `Matrix.linearIndependent_row_of_mul_eq_one`: a matrix with a right inverse has linearly
  independent rows.
* `Matrix.rank_eq_card_of_mul_eq_one`: its rank is the number of its rows.
* `Matrix.finrank_ker_mulVecLin_add_card_of_mul_eq_one`: the kernel has dimension `n - m`,
  stated as `dim ker + m = n`.
* `Matrix.finrank_span_row_of_mul_eq_one`: the row space has dimension `m`.
-/

namespace Matrix

variable {m n : Type*} [Fintype n] [DecidableEq m]

/-- A matrix with a right inverse has linearly independent rows. -/
theorem linearIndependent_row_of_mul_eq_one [Finite m] {R : Type*} [CommRing R]
    {H : Matrix m n R} {B : Matrix n m R} (h : H * B = 1) : LinearIndependent R H.row := by
  cases nonempty_fintype m
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h1 : c ᵥ* H = 0 := by
    ext j
    have := congrFun hc j
    simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, Matrix.row] using this
  have h2 : c ᵥ* (H * B) = 0 := by rw [← Matrix.vecMul_vecMul, h1, Matrix.zero_vecMul]
  rw [h, Matrix.vecMul_one] at h2
  exact congrFun h2 i

/-- A matrix with a right inverse acts surjectively on column vectors. -/
theorem mulVec_surjective_of_mul_eq_one [Finite m] {R : Type*} [CommRing R] {H : Matrix m n R}
    {B : Matrix n m R} (h : H * B = 1) : Function.Surjective H.mulVec := fun s => by
  cases nonempty_fintype m
  exact ⟨B *ᵥ s, by rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]⟩

variable {K : Type*} [Field K]

omit [DecidableEq m] in
/-- Rank-nullity for the kernel of a matrix, without subtraction. -/
theorem finrank_ker_mulVecLin_add_rank (H : Matrix m n K) :
    Module.finrank K (LinearMap.ker H.mulVecLin) + H.rank = Fintype.card n := by
  have h := LinearMap.finrank_range_add_finrank_ker H.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at h
  have h' : H.rank = Module.finrank K (LinearMap.range H.mulVecLin) :=
    (H.finrank_range_mulVecLin).symm
  omega

variable [Fintype m]

/-- The rank of a matrix with a right inverse is the number of its rows. -/
theorem rank_eq_card_of_mul_eq_one {H : Matrix m n K} {B : Matrix n m K} (h : H * B = 1) :
    H.rank = Fintype.card m :=
  (linearIndependent_row_of_mul_eq_one h).rank_matrix

/-- The kernel of an `m × n` matrix with a right inverse has dimension `n - m`. -/
theorem finrank_ker_mulVecLin_add_card_of_mul_eq_one {H : Matrix m n K} {B : Matrix n m K}
    (h : H * B = 1) :
    Module.finrank K (LinearMap.ker H.mulVecLin) + Fintype.card m = Fintype.card n := by
  rw [← rank_eq_card_of_mul_eq_one h]
  exact finrank_ker_mulVecLin_add_rank H

/-- The row space of a matrix with a right inverse has dimension the number of rows. -/
theorem finrank_span_row_of_mul_eq_one {H : Matrix m n K} {B : Matrix n m K} (h : H * B = 1) :
    Module.finrank K (Submodule.span K (Set.range H.row)) = Fintype.card m := by
  rw [finrank_span_range_row, rank_eq_card_of_mul_eq_one h]

end Matrix
