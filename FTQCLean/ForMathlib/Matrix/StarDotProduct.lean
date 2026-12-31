/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.ToLin
import QICLean.Algebra.Matrix.MatrixAux

/-!
# The inner product of complex vectors in matrix style

For vectors `ψ φ : n → ℂ` the inner product, antilinear in the first argument, is written
`star ψ ⬝ᵥ φ`, and the adjoint of a matrix is `ᴴ`. This file collects the few identities that
move a matrix or its adjoint across this inner product, the polarization identity on a
subspace, and the facts about isometries (matrices with `Uᴴ * U = 1`) that the theory of codes
uses. With these, statements about codes stay in matrix style and never mention a norm of a
vector.

Two pitfalls of the setting are worth recording. The norm that Lean finds on `n → ℂ` is the
supremum norm, not the Hilbert-space norm, and `Matrix m n ℂ` carries no norm unless one of
the scoped instances (for instance `Matrix.Norms.L2Operator`) is opened. Statements here use
`star ψ ⬝ᵥ ψ`, or the real number `vecNormSq ψ = ∑ i, |ψ i|²`, for the squared length of `ψ` and
avoid both.

Source: general linear algebra, used throughout Gottesman, Chapter 2 (pp. 25-42); the
polarization step is the one in the proof of Proposition 2.11 (p. 39).

## Main statements

* `Matrix.star_mulVec_dotProduct_mulVec`: `⟨A ψ, B φ⟩ = ⟨ψ, Aᴴ B φ⟩`.
* `Matrix.ext_of_star_dotProduct_mulVec`: a matrix is determined by its sesquilinear form.
* `Matrix.star_dotProduct_mulVec_eq_of_diag`: polarization on a subspace: if
  `⟨ψ, A ψ⟩ = c ⟨ψ, ψ⟩` on a subspace then `⟨ψ, A φ⟩ = c ⟨ψ, φ⟩` on it.
* `Matrix.star_mulVec_dotProduct_mulVec_of_isometry`: an isometry preserves inner products.
* `Matrix.star_dotProduct_self_nonneg`, `Matrix.star_dotProduct_self_eq_zero`: positivity of
  the squared length.
* `vecNormSq_mulVec_of_isometry`: an isometry preserves the squared length.
* `Matrix.posSemidef_single_one`: the projector onto a basis vector is positive semidefinite.
-/

open Matrix

namespace Matrix

variable {m n k : Type*}

/-- The squared length `star ψ ⬝ᵥ ψ` of a complex vector is nonnegative, in the order of `ℂ`
of the scope `ComplexOrder`. -/
theorem star_dotProduct_self_nonneg [Fintype n] (ψ : n → ℂ) :
    open ComplexOrder in 0 ≤ star ψ ⬝ᵥ ψ :=
  open ComplexOrder in dotProduct_star_self_nonneg ψ

/-- A complex vector has squared length zero only when it is zero. -/
theorem star_dotProduct_self_eq_zero [Fintype n] {ψ : n → ℂ} : star ψ ⬝ᵥ ψ = 0 ↔ ψ = 0 :=
  open ComplexOrder in dotProduct_star_self_eq_zero

/-- The squared length of a complex vector is the sum of the squared moduli of its entries. -/
theorem star_dotProduct_self_eq_sum [Fintype n] (v : n → ℂ) :
    star v ⬝ᵥ v = ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]

/-- Two vectors of a subspace with the same inner products against every vector of the
subspace are equal. -/
theorem eq_of_forall_star_dotProduct_eq [Fintype n] {Q : Submodule ℂ (n → ℂ)} {x y : n → ℂ}
    (hx : x ∈ Q) (hy : y ∈ Q) (h : ∀ φ ∈ Q, star φ ⬝ᵥ x = star φ ⬝ᵥ y) : x = y := by
  have := h (x - y) (Q.sub_mem hx hy)
  rw [← sub_eq_zero, ← dotProduct_sub] at this
  exact sub_eq_zero.mp (star_dotProduct_self_eq_zero.mp this)

/-- `⟨A ψ, B φ⟩ = ⟨ψ, Aᴴ B φ⟩`. -/
theorem star_mulVec_dotProduct_mulVec [Fintype m] [Fintype n] [Fintype k] (A : Matrix m n ℂ)
    (B : Matrix m k ℂ) (ψ : n → ℂ) (φ : k → ℂ) :
    star (A *ᵥ ψ) ⬝ᵥ (B *ᵥ φ) = star ψ ⬝ᵥ ((Aᴴ * B) *ᵥ φ) := by
  rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, ← dotProduct_mulVec]

/-- `⟨ψ, Aᴴ φ⟩ = ⟨A ψ, φ⟩`. -/
theorem star_dotProduct_conjTranspose_mulVec [Fintype m] [Fintype n] (A : Matrix m n ℂ)
    (ψ : n → ℂ) (φ : m → ℂ) : star ψ ⬝ᵥ (Aᴴ *ᵥ φ) = star (A *ᵥ ψ) ⬝ᵥ φ := by
  rw [star_mulVec, dotProduct_mulVec]



/-- A Hermitian matrix moves to the other side of the inner product. -/
theorem star_mulVec_dotProduct_of_conjTranspose_eq [Fintype n] {M : Matrix n n ℂ} (hM : Mᴴ = M)
    (v w : n → ℂ) : star (M *ᵥ v) ⬝ᵥ w = star v ⬝ᵥ (M *ᵥ w) := by
  rw [star_mulVec, hM, dotProduct_mulVec]
/-- Conjugate symmetry: the conjugate of `⟨ψ, A φ⟩` is `⟨φ, Aᴴ ψ⟩`. -/
theorem star_star_dotProduct_mulVec [Fintype m] [Fintype n] (A : Matrix m n ℂ)
    (ψ : m → ℂ) (φ : n → ℂ) : star (star ψ ⬝ᵥ (A *ᵥ φ)) = star φ ⬝ᵥ (Aᴴ *ᵥ ψ) := by
  rw [star_dotProduct_conjTranspose_mulVec, ← star_dotProduct]

/-- The entry `A i j` is the value of the sesquilinear form of `A` at two basis vectors. -/
theorem star_single_dotProduct_mulVec_single [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (A : Matrix m n ℂ) (i : m) (j : n) :
    star (Pi.single i (1 : ℂ)) ⬝ᵥ (A *ᵥ Pi.single j 1) = A i j := by
  rw [← Pi.single_star, star_one, single_one_dotProduct, mulVec_single_one, col_apply]

/-- A matrix is determined by its sesquilinear form. -/
theorem ext_of_star_dotProduct_mulVec [Fintype m] [Fintype n] {A B : Matrix m n ℂ}
    (h : ∀ ψ φ, star ψ ⬝ᵥ (A *ᵥ φ) = star ψ ⬝ᵥ (B *ᵥ φ)) : A = B := by
  classical
  ext i j
  rw [← star_single_dotProduct_mulVec_single A, ← star_single_dotProduct_mulVec_single B, h]

/-- **Polarization on a subspace.** If the quadratic form of `A` equals `c` times the squared
length on a subspace, then the sesquilinear form of `A` equals `c` times the inner product on
that subspace. -/
theorem star_dotProduct_mulVec_eq_of_diag [Fintype n] {Q : Submodule ℂ (n → ℂ)}
    {A : Matrix n n ℂ} {c : ℂ} (h : ∀ ψ ∈ Q, star ψ ⬝ᵥ (A *ᵥ ψ) = c * (star ψ ⬝ᵥ ψ)) :
    ∀ ψ ∈ Q, ∀ φ ∈ Q, star ψ ⬝ᵥ (A *ᵥ φ) = c * (star ψ ⬝ᵥ φ) := by
  intro ψ hψ φ hφ
  have h1 := h (ψ + φ) (Q.add_mem hψ hφ)
  have h2 := h (ψ + Complex.I • φ) (Q.add_mem hψ (Q.smul_mem _ hφ))
  have h3 := h ψ hψ
  have h4 := h φ hφ
  simp only [star_add, star_smul, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, Complex.star_def, Complex.conj_I] at h1 h2
  linear_combination (1 / 2 : ℂ) * (h1 - h3 - h4) - (Complex.I / 2) * (h2 - h3 - h4) +
    (1 / 2 : ℂ) * (star ψ ⬝ᵥ (A *ᵥ φ) - star φ ⬝ᵥ (A *ᵥ ψ) -
      c * (star ψ ⬝ᵥ φ) + c * (star φ ⬝ᵥ ψ)) * Complex.I_mul_I +
    (Complex.I / 2) * (c * (star φ ⬝ᵥ φ) - star φ ⬝ᵥ (A *ᵥ φ)) * Complex.I_mul_I

section Isometry

variable [Fintype n] [Fintype k]

/-- An isometry preserves inner products. -/
theorem star_mulVec_dotProduct_mulVec_of_isometry [DecidableEq k] {U : Matrix n k ℂ}
    (hU : Uᴴ * U = 1) (ψ φ : k → ℂ) : star (U *ᵥ ψ) ⬝ᵥ (U *ᵥ φ) = star ψ ⬝ᵥ φ := by
  rw [star_mulVec_dotProduct_mulVec, hU, one_mulVec]

/-- An isometry is injective. -/
theorem mulVec_injective_of_isometry [DecidableEq k] {U : Matrix n k ℂ} (hU : Uᴴ * U = 1) :
    Function.Injective U.mulVec := by
  intro ψ φ h
  have := congrArg (Uᴴ *ᵥ ·) h
  simpa [mulVec_mulVec, hU] using this

/-- The sesquilinear form of `Uᴴ A U` is the form of `A` on vectors in the range of `U`. -/
theorem star_dotProduct_conjTranspose_mul_mul_mulVec [Fintype m] (U : Matrix n k ℂ)
    (V : Matrix m k ℂ) (A : Matrix n m ℂ) (ψ φ : k → ℂ) :
    star ψ ⬝ᵥ ((Uᴴ * A * V) *ᵥ φ) = star (U *ᵥ ψ) ⬝ᵥ (A *ᵥ (V *ᵥ φ)) := by
  rw [Matrix.mul_assoc, ← star_mulVec_dotProduct_mulVec, mulVec_mulVec]

end Isometry

/-- The projector onto `c ψ` is `|c|²` times the projector onto `ψ`. -/
theorem vecMulVec_smul_star_smul (c : ℂ) (ψ : n → ℂ) :
    vecMulVec (c • ψ) (star (c • ψ)) = (c * star c) • vecMulVec ψ (star ψ) := by
  rw [star_smul, smul_vecMulVec, vecMulVec_smul, smul_smul]

open scoped ComplexOrder in
/-- The trace of a positive semidefinite matrix is real. -/
theorem trace_eq_re_of_posSemidef [Fintype n] {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    A.trace = (A.trace.re : ℂ) :=
  Complex.ext rfl (by simp [← (Complex.nonneg_iff.1 hA.trace_nonneg).2])

/-- A unitary matrix preserves the squared norm `∑ i, |v i|²` of a vector. -/
theorem sum_normSq_mulVec_of_unitary [Fintype n] [DecidableEq n] {U : Matrix n n ℂ}
    (hU : Uᴴ * U = 1) (v : n → ℂ) :
    ∑ i, Complex.normSq ((U *ᵥ v) i) = ∑ i, Complex.normSq (v i) := by
  have key : ∀ w : n → ℂ, ((∑ i, Complex.normSq (w i) : ℝ) : ℂ) = star w ⬝ᵥ w := by
    intro w
    simp [dotProduct, Complex.normSq_eq_conj_mul_self]
  apply Complex.ofReal_injective
  rw [key, key, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hU,
    Matrix.one_mulVec]

/-- The real part of `v ⬝ᵥ star v` is the sum of the squares `‖v i‖²`. -/
theorem re_dotProduct_star [Fintype n] (v : n → ℂ) : (v ⬝ᵥ star v).re = ∑ i, ‖v i‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- The trace of `K |v⟩⟨v| Kᴴ` is `‖K v‖²`: the Born probability of the branch `K` on the pure
input `v`. -/
theorem re_trace_mul_vecMulVec_mul_conjTranspose [Fintype n] (K : Matrix n n ℂ) (v : n → ℂ) :
    (trace (K * vecMulVec v (star v) * Kᴴ)).re = ∑ i, ‖(K *ᵥ v) i‖ ^ 2 := by
  rw [mul_vecMulVec, vecMulVec_mul, ← star_mulVec, trace_vecMulVec, re_dotProduct_star]

end Matrix

/-! ### The squared norm as a real number -/

/-- The squared Euclidean norm `∑ i, |v i|²` of a vector. -/
def vecNormSq {ι : Type*} [Fintype ι] (v : ι → ℂ) : ℝ := ∑ i, Complex.normSq (v i)

section VecNormSq

variable {ι : Type*} [Fintype ι]

theorem vecNormSq_eq_sum_norm_sq (v : ι → ℂ) : vecNormSq v = ∑ i, ‖v i‖ ^ 2 :=
  Finset.sum_congr rfl fun i _ => Complex.normSq_eq_norm_sq (v i)

theorem vecNormSq_nonneg (v : ι → ℂ) : 0 ≤ vecNormSq v :=
  Finset.sum_nonneg fun i _ => Complex.normSq_nonneg (v i)

@[simp] theorem vecNormSq_zero : vecNormSq (0 : ι → ℂ) = 0 := by simp [vecNormSq]

/-- A nonzero vector has positive squared norm. -/
theorem vecNormSq_pos {v : ι → ℂ} (h : v ≠ 0) : 0 < vecNormSq v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  exact Finset.sum_pos' (fun i _ => Complex.normSq_nonneg _)
    ⟨i, Finset.mem_univ _, Complex.normSq_pos.mpr hi⟩

/-- The squared norm of a multiple of a vector. -/
theorem vecNormSq_smul (c : ℂ) (v : ι → ℂ) :
    vecNormSq (c • v) = Complex.normSq c * vecNormSq v := by
  simp [vecNormSq, Complex.normSq_mul, Finset.mul_sum]

/-- The squared norm of a vector as the pairing of the vector with itself. -/
theorem vecNormSq_eq_dotProduct (v : ι → ℂ) : (vecNormSq v : ℂ) = star v ⬝ᵥ v := by
  simp [vecNormSq, dotProduct, Complex.normSq_eq_conj_mul_self]

/-- A unitary matrix preserves the squared norm of a vector. -/
theorem vecNormSq_mulVec_of_mem_unitaryGroup [DecidableEq ι] {M : Matrix ι ι ℂ}
    (hM : M ∈ Matrix.unitaryGroup ι ℂ) (v : ι → ℂ) : vecNormSq (M *ᵥ v) = vecNormSq v :=
  Matrix.sum_normSq_mulVec_of_unitary (Matrix.mem_unitaryGroup_iff'.mp hM) v

/-- An isometry preserves the squared norm of a vector. -/
theorem vecNormSq_mulVec_of_isometry {κ : Type*} [Fintype κ] [DecidableEq ι] {E : Matrix κ ι ℂ}
    (hE : Eᴴ * E = 1) (f : ι → ℂ) : vecNormSq (E *ᵥ f) = vecNormSq f := by
  have h : (vecNormSq (E *ᵥ f) : ℂ) = vecNormSq f := by
    rw [vecNormSq_eq_dotProduct, vecNormSq_eq_dotProduct]
    exact Matrix.star_mulVec_dotProduct_mulVec_of_isometry hE f f
  exact_mod_cast h

/-- A matrix with orthonormal columns preserves the sum of the squared moduli of the entries of a
vector. -/
theorem sum_norm_sq_mulVec_of_isometry {κ : Type*} [Fintype κ] [DecidableEq ι] {E : Matrix κ ι ℂ}
    (hE : Eᴴ * E = 1) (f : ι → ℂ) : ∑ x, ‖(E *ᵥ f) x‖ ^ 2 = ∑ x, ‖f x‖ ^ 2 := by
  simpa only [vecNormSq_eq_sum_norm_sq] using vecNormSq_mulVec_of_isometry hE f

/-- A unitary matrix preserves the sum of the squared moduli of the entries of a vector. -/
theorem sum_norm_sq_mulVec_of_mem_unitaryGroup [DecidableEq ι] {U : Matrix ι ι ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) (v : ι → ℂ) : ∑ x, ‖(U *ᵥ v) x‖ ^ 2 = ∑ x, ‖v x‖ ^ 2 :=
  sum_norm_sq_mulVec_of_isometry (Matrix.mem_unitaryGroup_iff'.mp hU) v

end VecNormSq

open scoped ComplexOrder in
/-- The projector onto a basis vector is positive semidefinite. -/
theorem Matrix.posSemidef_single_one {ι : Type*} [DecidableEq ι] (a : ι) :
    (Matrix.single a a (1 : ℂ)).PosSemidef := by
  rw [← Matrix.diagonal_single]
  exact Matrix.posSemidef_diagonal_iff.2 fun b => by rw [Pi.single_apply]; split_ifs <;> simp
