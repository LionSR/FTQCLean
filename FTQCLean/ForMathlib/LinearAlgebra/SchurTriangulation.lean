/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.LinearAlgebra.SimultaneousTriangularization

/-!
# Triangularization and Schur's theorem

The triangular forms of one operator: the theorems of
`FTQCLean.ForMathlib.LinearAlgebra.SimultaneousTriangularization` for the commuting pair `f, f`.

* `Triangularization.exists_basis_triangular` : over an algebraically closed field, a basis with
  `f (b j) ∈ span {b i | i ≤ j}`.
* `Triangularization.exists_conj_blockTriangular` : every square matrix over `K` is similar to
  an upper triangular matrix.
* `Triangularization.exists_orthonormalBasis_triangular`, `Triangularization.schur` :
  **Schur's theorem**, `A = U T Uᴴ` with `U` unitary and `T` upper triangular.
* `Triangularization.exists_unitary_diagonal_of_normal`,
  `Triangularization.normal_of_unitary_diagonal` : the **spectral theorem for normal
  matrices**, `AᴴA = AAᴴ` iff `A` is unitarily diagonalizable.

## References

* S. Axler, *Linear Algebra Done Right*, 4th ed., Springer (2024), §5.E and §6.B.
* R. A. Horn, C. R. Johnson, *Matrix Analysis*, 2nd ed., CUP (2013), Theorem 2.3.1 and §2.5.
-/

open Module Submodule Set

namespace Triangularization

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- **Triangularization**: over an algebraically closed field, every endomorphism of a
finite-dimensional space has a basis in which `f (b j) ∈ span {b i | i ≤ j}`. -/
theorem exists_basis_triangular [IsAlgClosed K] [FiniteDimensional K V] (f : End K V) {m : ℕ}
    (hm : finrank K V = m) : ∃ b : Basis (Fin m) K V, ∀ j, f (b j) ∈ span K (b '' Iic j) :=
  (SimultaneousTriangularization.exists_basis_triangular (Commute.refl f) hm).imp fun _ h => h.1

/-- **Triangularization of matrices**: over an algebraically closed field every square matrix
is similar to an upper triangular one. -/
theorem exists_conj_blockTriangular [IsAlgClosed K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    ∃ P : (Matrix (Fin n) (Fin n) K)ˣ, ((P⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) * A * P :
      Matrix (Fin n) (Fin n) K).IsUpperTriangular :=
  (SimultaneousTriangularization.exists_conj_upperTriangular (Commute.refl A)).imp fun _ h => h.1

/-- **Schur's theorem** (operator form): every endomorphism of a finite-dimensional complex inner
product space is upper triangular in some orthonormal basis. -/
theorem exists_orthonormalBasis_triangular {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] (f : E →ₗ[ℂ] E) {m : ℕ}
    (hm : finrank ℂ E = m) :
    ∃ b : OrthonormalBasis (Fin m) ℂ E, ∀ j, f (b j) ∈ span ℂ (b '' Iic j) :=
  (SimultaneousTriangularization.exists_orthonormalBasis_triangular (Commute.refl f) hm).imp
    fun _ h => h.1

/-- **Schur's theorem** (matrix form): every complex square matrix is unitarily similar to an upper
triangular matrix. -/
theorem schur {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ∃ U ∈ Matrix.unitaryGroup (Fin n) ℂ, (star U * A * U).IsUpperTriangular :=
  (SimultaneousTriangularization.schur (Commute.refl A)).imp fun _ h => ⟨h.1, h.2.1⟩

open Matrix in
/-- **Spectral theorem for normal matrices**: a complex matrix commuting with its adjoint is
unitarily diagonalizable. -/
theorem exists_unitary_diagonal_of_normal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hN : star A * A = A * star A) :
    ∃ U ∈ unitaryGroup (Fin n) ℂ, ∃ d : Fin n → ℂ, star U * A * U = diagonal d := by
  obtain ⟨U, hU, d, -, h, -⟩ :=
    SimultaneousTriangularization.exists_unitary_diagonal (Commute.refl A) hN hN
  exact ⟨U, hU, d, h⟩

open Matrix in
/-- Conversely, a unitarily diagonalizable matrix is normal. -/
theorem normal_of_unitary_diagonal {n : ℕ} {A U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ unitaryGroup (Fin n) ℂ) {d : Fin n → ℂ} (h : star U * A * U = diagonal d) :
    star A * A = A * star A := by
  have h1 : U * star U = 1 := mem_unitaryGroup_iff.mp hU
  have h2 : star U * U = 1 := mem_unitaryGroup_iff'.mp hU
  have hA : A = U * diagonal d * star U := by
    rw [← h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.one_mul, Matrix.mul_assoc, h1,
      Matrix.mul_one]
  have hcomm : star (diagonal d) * diagonal d = diagonal d * star (diagonal d) := by
    rw [star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
      diagonal_mul_diagonal]
    congr 1
    funext i
    exact mul_comm _ _
  rw [hA]
  simp only [star_mul, star_star, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (star U) U, h2, Matrix.one_mul, ← Matrix.mul_assoc (star U) U, h2,
    Matrix.one_mul, ← Matrix.mul_assoc (star (diagonal d)), hcomm, Matrix.mul_assoc]

end Triangularization
