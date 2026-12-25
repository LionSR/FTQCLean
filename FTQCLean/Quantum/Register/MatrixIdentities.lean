/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Register.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import QICLean.Algebra.Matrix.MatrixAux
import QICLean.Algebra.PartialTrace

/-!
# Elementary identities of complex matrices

Identities of finite complex matrices and vectors that many files use: products of a unitary
matrix with its adjoint, phases of unitary matrices, conjugation of the projector on a vector,
the norm of a vector as an inner product, and the product operator of diagonal matrices.

Source: Gottesman, Section 1.1 (states, unitary operators and density matrices).

## Main statements

* `Matrix.mul_conjTranspose_of_mem_unitaryGroup`, `Matrix.conjTranspose_mul_of_mem_unitaryGroup`:
  `U U† = 1` and `U† U = 1`.
* `Matrix.smul_mem_unitaryGroup`: a phase times a unitary matrix is unitary.
* `Matrix.mul_vecMulVec_star_mul_conjTranspose`: `M |v⟩⟨v| M† = |M v⟩⟨M v|`.
* `Matrix.star_dotProduct_self_eq_sum`: `⟨v, v⟩ = ∑ᵢ |vᵢ|²`.
-/

open scoped Kronecker

namespace Matrix

variable {m n ι : Type*}

section Unitary

variable [Fintype n] [DecidableEq n]

/-- A unitary matrix times its adjoint is the identity. -/
theorem mul_conjTranspose_of_mem_unitaryGroup {U : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) : U * Uᴴ = 1 :=
  Unitary.mul_star_self_of_mem hU

/-- The adjoint of a unitary matrix times the matrix is the identity. -/
theorem conjTranspose_mul_of_mem_unitaryGroup {U : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) : Uᴴ * U = 1 :=
  Unitary.star_mul_self_of_mem hU

/-- A phase multiple of a unitary matrix is unitary. -/
theorem smul_mem_unitaryGroup {c : ℂ} (hc : ‖c‖ = 1) {U : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) : c • U ∈ Matrix.unitaryGroup n ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def, Complex.mul_conj', hc,
    mul_conjTranspose_of_mem_unitaryGroup hU]
  simp

end Unitary

/-- A matrix is determined by its action on vectors. -/
theorem eq_of_forall_mulVec_eq [Fintype n] {A B : Matrix m n ℂ} (h : ∀ v, A *ᵥ v = B *ᵥ v) :
    A = B := by
  classical
  exact Matrix.mulVecLin_injective (LinearMap.ext fun v => by
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, h v])

/-- The Kronecker product is additive in its first factor. -/
theorem sum_kronecker (s : Finset ι) (A : ι → Matrix m m ℂ) (B : Matrix n n ℂ) :
    (∑ i ∈ s, A i) ⊗ₖ B = ∑ i ∈ s, A i ⊗ₖ B := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [Matrix.sum_apply, Finset.sum_mul]

/-- Conjugating the projector `|v⟩⟨v|` by `M` gives the projector on `M |v⟩`. -/
theorem mul_vecMulVec_star_mul_conjTranspose [Fintype n] (M : Matrix n n ℂ) (v : n → ℂ) :
    M * vecMulVec v (star v) * Mᴴ = vecMulVec (M *ᵥ v) (star (M *ᵥ v)) := by
  rw [mul_vecMulVec, vecMulVec_mul, star_mulVec]

/-- The sum of the squares `|vᵢ|²` is the real part of `⟨v, v⟩`. -/
theorem sum_norm_sq_eq_re_dotProduct [Fintype n] (v : n → ℂ) :
    ∑ i, ‖v i‖ ^ 2 = (star v ⬝ᵥ v).re := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [Complex.mul_re]

/-- The inner product `⟨v, v⟩` is the sum of the squares `|vᵢ|²`. -/
theorem star_dotProduct_self_eq_sum [Fintype n] (v : n → ℂ) :
    star v ⬝ᵥ v = ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
  apply Complex.ext
  · rw [Complex.ofReal_re, sum_norm_sq_eq_re_dotProduct]
  · simp only [dotProduct, Pi.star_apply, Complex.im_sum, Complex.ofReal_im]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp [Complex.mul_im]
    ring

/-- The product operator of diagonal matrices is the diagonal matrix of the products of their
entries. -/
theorem piKron_diagonal {α : Type*} [DecidableEq α] [Fintype ι] (d : ι → α → ℂ) :
    piKron (fun i => Matrix.diagonal (d i)) = Matrix.diagonal fun x => ∏ i, d i (x i) := by
  classical
  ext x y
  rw [piKron_apply]
  by_cases h : x = y
  · subst h; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    rw [Matrix.diagonal_apply_ne _ h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.diagonal_apply_ne _ hi)

/-- `v ⬝ v* = ∑ ‖v s‖²`, as a real number. -/
theorem re_dotProduct_star_self {n : Type*} [Fintype n] (v : n → ℂ) :
    (v ⬝ᵥ star v).re = ∑ s, ‖v s‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- **The Born probability of a branch on a pure input** `|v⟩⟨v|`: `‖K v‖²`. -/
theorem re_trace_mul_vecMulVec_star_mul_conjTranspose {n : Type*} [Fintype n] (K : Matrix n n ℂ)
    (v : n → ℂ) : (trace (K * vecMulVec v (star v) * Kᴴ)).re = ∑ s, ‖(K *ᵥ v) s‖ ^ 2 := by
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec, Matrix.trace_vecMulVec,
    re_dotProduct_star_self]

/-- The trace of a matrix on a qubit. -/
theorem trace_zmod_two {R : Type*} [AddCommMonoid R] (M : Matrix (ZMod 2) (ZMod 2) R) :
    M.trace = M 0 0 + M 1 1 :=
  Fin.sum_univ_two _

/-- The determinant of a matrix on a qubit. -/
theorem det_zmod_two {R : Type*} [CommRing R] (M : Matrix (ZMod 2) (ZMod 2) R) :
    M.det = M 0 0 * M 1 1 - M 0 1 * M 1 0 :=
  Matrix.det_fin_two M

end Matrix
