/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.ForMathlib.Matrix.StarDotProduct
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Matrix.Spectrum

/-!
# The bridge from matrix style to inner product spaces

Subspaces of `n → ℂ` and matrices over `ℂ` are the working objects of the theory of codes.
The inner product space on the same vectors is `EuclideanSpace ℂ n`; it supplies orthogonal
projections, orthonormal bases and the spectral theorem. This file crosses between the two
once: it defines the matrix of the orthogonal projection onto a subspace of `n → ℂ`, proves
its characteristic properties in matrix style, and restates the existence of an orthonormal
basis of a subspace and the spectral theorem for Hermitian matrices without mentioning
`EuclideanSpace`. Files above this one use only the matrix-style statements.

Source: general linear algebra, used throughout Gottesman, Chapter 2 (pp. 25-42): projectors
onto a code space, orthonormal bases of a code, diagonalization of the matrix of constants in
the proof of Theorem 2.7 (p. 36).

## Main definitions

* `Submodule.toEuclidean`: a subspace of `n → ℂ` as a subspace of `EuclideanSpace ℂ n`.
* `Submodule.projMatrix`: the matrix of the orthogonal projection onto a subspace.

## Main statements

* `Submodule.projMatrix_isHermitian`, `Submodule.projMatrix_mul_self`.
* `Submodule.projMatrix_mulVec_eq_self_iff`: `Π ψ = ψ` exactly when `ψ` is in the subspace.
* `Submodule.star_dotProduct_projMatrix_mulVec`: `⟨ψ, Π φ⟩ = ⟨ψ, φ⟩` for `ψ` in the subspace.
* `Submodule.exists_isometry_range_eq`: every subspace is the range of an isometry (an
  orthonormal basis, as the columns of a matrix).
* `Submodule.projMatrix_eq_mul_conjTranspose`: `Π = V Vᴴ` for an isometry `V` with that range.
* `Submodule.trace_projMatrix`: the trace of the projection is the dimension.
* `Matrix.IsHermitian.exists_unitary_diagonal`: the spectral theorem in matrix form.
-/

open Matrix

namespace Submodule

variable {n : Type*}

/-- A subspace of `n → ℂ`, as a subspace of the inner product space `EuclideanSpace ℂ n`. -/
def toEuclidean (Q : Submodule ℂ (n → ℂ)) : Submodule ℂ (EuclideanSpace ℂ n) :=
  Q.map (WithLp.linearEquiv 2 ℂ (n → ℂ)).symm.toLinearMap

theorem mem_toEuclidean_iff {Q : Submodule ℂ (n → ℂ)} {x : EuclideanSpace ℂ n} :
    x ∈ Q.toEuclidean ↔ x.ofLp ∈ Q := by
  constructor
  · rintro ⟨ψ, hψ, rfl⟩
    exact hψ
  · exact fun h ↦ ⟨x.ofLp, h, rfl⟩

theorem toLp_mem_toEuclidean_iff {Q : Submodule ℂ (n → ℂ)} {ψ : n → ℂ} :
    WithLp.toLp 2 ψ ∈ Q.toEuclidean ↔ ψ ∈ Q :=
  mem_toEuclidean_iff

variable [Fintype n] [DecidableEq n]

/-- The matrix of the orthogonal projection onto the subspace `Q` of `n → ℂ`. -/
noncomputable def projMatrix (Q : Submodule ℂ (n → ℂ)) : Matrix n n ℂ :=
  Matrix.toEuclideanLin.symm Q.toEuclidean.starProjection.toLinearMap

/-- The defining property of `projMatrix`: it acts as the orthogonal projection. -/
theorem toLp_projMatrix_mulVec (Q : Submodule ℂ (n → ℂ)) (ψ : n → ℂ) :
    WithLp.toLp 2 (Q.projMatrix *ᵥ ψ) = Q.toEuclidean.starProjection (WithLp.toLp 2 ψ) := by
  have h : Matrix.toEuclideanLin Q.projMatrix = Q.toEuclidean.starProjection.toLinearMap :=
    Matrix.toEuclideanLin.apply_symm_apply _
  exact LinearMap.congr_fun h (WithLp.toLp 2 ψ)

theorem projMatrix_isHermitian (Q : Submodule ℂ (n → ℂ)) : Q.projMatrix.IsHermitian := by
  rw [projMatrix, ← Matrix.isSymmetric_toEuclideanLin_iff, LinearEquiv.apply_symm_apply]
  exact fun x y ↦ Q.toEuclidean.starProjection_isSymmetric x y

@[simp]
theorem conjTranspose_projMatrix (Q : Submodule ℂ (n → ℂ)) : Q.projMatrixᴴ = Q.projMatrix :=
  Q.projMatrix_isHermitian.eq

theorem projMatrix_mulVec_mem (Q : Submodule ℂ (n → ℂ)) (ψ : n → ℂ) :
    Q.projMatrix *ᵥ ψ ∈ Q := by
  have h : Q.toEuclidean.starProjection (WithLp.toLp 2 ψ) ∈ Q.toEuclidean :=
    Q.toEuclidean.starProjection_apply_mem _
  rw [← toLp_projMatrix_mulVec] at h
  exact toLp_mem_toEuclidean_iff.mp h

theorem projMatrix_mulVec_of_mem (Q : Submodule ℂ (n → ℂ)) {ψ : n → ℂ} (h : ψ ∈ Q) :
    Q.projMatrix *ᵥ ψ = ψ := by
  have h2 := Q.toEuclidean.starProjection_eq_self_iff.mpr (toLp_mem_toEuclidean_iff.mpr h)
  rw [← toLp_projMatrix_mulVec] at h2
  exact congrArg WithLp.ofLp h2

/-- The projection fixes exactly the vectors of the subspace. -/
theorem projMatrix_mulVec_eq_self_iff (Q : Submodule ℂ (n → ℂ)) {ψ : n → ℂ} :
    Q.projMatrix *ᵥ ψ = ψ ↔ ψ ∈ Q :=
  ⟨fun h ↦ h ▸ Q.projMatrix_mulVec_mem ψ, Q.projMatrix_mulVec_of_mem⟩

@[simp]
theorem projMatrix_mul_self (Q : Submodule ℂ (n → ℂ)) :
    Q.projMatrix * Q.projMatrix = Q.projMatrix := by
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun ψ ↦ ?_
  simp only [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec]
  exact Q.projMatrix_mulVec_of_mem (Q.projMatrix_mulVec_mem ψ)

/-- The range of the projection is the subspace. -/
theorem range_projMatrix (Q : Submodule ℂ (n → ℂ)) :
    LinearMap.range Q.projMatrix.mulVecLin = Q := by
  ext ψ
  constructor
  · rintro ⟨φ, rfl⟩
    exact Q.projMatrix_mulVec_mem φ
  · exact fun h ↦ ⟨ψ, Q.projMatrix_mulVec_of_mem h⟩

/-- `⟨ψ, Π φ⟩ = ⟨ψ, φ⟩` for `ψ` in the subspace. -/
theorem star_dotProduct_projMatrix_mulVec (Q : Submodule ℂ (n → ℂ)) {ψ : n → ℂ} (hψ : ψ ∈ Q)
    (φ : n → ℂ) : star ψ ⬝ᵥ (Q.projMatrix *ᵥ φ) = star ψ ⬝ᵥ φ := by
  rw [Matrix.star_dotProduct_mulVec, conjTranspose_projMatrix, Q.projMatrix_mulVec_of_mem hψ]

omit [DecidableEq n] in
-- SKEL unit=formathlib.matrix_bridge size=M route=columns of `V` are the vectors of
--   `stdOrthonormalBasis ℂ Q.toEuclidean`; orthonormality gives `Vᴴ * V = 1` through
--   `EuclideanSpace.inner_eq_star_dotProduct`; the range is the span of the basis
/-- Every subspace of `n → ℂ` is the range of an isometry: the columns of `V` form an
orthonormal basis of the subspace. -/
theorem exists_isometry_range_eq (Q : Submodule ℂ (n → ℂ)) :
    ∃ V : Matrix n (Fin (Module.finrank ℂ Q)) ℂ,
      Vᴴ * V = 1 ∧ LinearMap.range V.mulVecLin = Q := by
  sorry

-- SKEL unit=formathlib.matrix_bridge size=S route=`V * Vᴴ` is Hermitian idempotent with range
--   `Q`; compare sesquilinear forms using `star_dotProduct_projMatrix_mulVec` on both sides
/-- The projection onto the range of an isometry `V` is `V Vᴴ`. -/
theorem projMatrix_eq_mul_conjTranspose {k : Type*} [Fintype k] [DecidableEq k]
    {Q : Submodule ℂ (n → ℂ)} {V : Matrix n k ℂ} (hV : Vᴴ * V = 1)
    (hQ : LinearMap.range V.mulVecLin = Q) : Q.projMatrix = V * Vᴴ := by
  sorry

-- SKEL unit=formathlib.matrix_bridge size=S route=`projMatrix_eq_mul_conjTranspose` for the
--   isometry of `exists_isometry_range_eq`, then `Matrix.trace_mul_comm` and `trace_one`
/-- The trace of the orthogonal projection onto a subspace is its dimension. -/
theorem trace_projMatrix (Q : Submodule ℂ (n → ℂ)) :
    Q.projMatrix.trace = (Module.finrank ℂ Q : ℂ) := by
  sorry

end Submodule

namespace Matrix

variable {n k : Type*} [Fintype n]

/-- **Spectral theorem** in matrix form: a Hermitian matrix is `U D Uᴴ` with `U` unitary and
`D` real diagonal. -/
theorem IsHermitian.exists_unitary_diagonal [DecidableEq n] {A : Matrix n n ℂ}
    (hA : A.IsHermitian) :
    ∃ (U : Matrix n n ℂ) (d : n → ℝ), Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      A = U * diagonal (fun i ↦ (d i : ℂ)) * Uᴴ := by
  refine ⟨hA.eigenvectorUnitary, hA.eigenvalues, ?_, ?_, ?_⟩
  · exact Unitary.coe_star_mul_self _
  · exact Unitary.coe_mul_star_self _
  · have := hA.spectral_theorem
    simpa [Unitary.conjStarAlgAut_apply, Function.comp_def, star_eq_conjTranspose] using this

/-- The range of an isometry has the dimension of its domain. -/
theorem finrank_range_mulVecLin_of_isometry [Fintype k] [DecidableEq k] {U : Matrix n k ℂ}
    (hU : Uᴴ * U = 1) : Module.finrank ℂ (LinearMap.range U.mulVecLin) = Fintype.card k := by
  rw [LinearMap.finrank_range_of_inj (mulVec_injective_of_isometry hU), Module.finrank_pi]

end Matrix
