/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.LinearAlgebra.DetMonotone
import Mathlib.Analysis.Matrix.Order

/-!
# Superadditivity of the determinant on positive semidefinite matrices

* `one_add_prod_le_prod_one_add` : `1 + ∏ aᵢ ≤ ∏ (1 + aᵢ)` for `aᵢ ≥ 0`.
* `det_smul_one_add_smul` : `det (c • 1 + d • Q) = ∏ (c + d λᵢ)` for Hermitian `Q` with
  eigenvalues `λᵢ`;
* `det_one_add_eq_prod` : `det (1 + Q) = ∏ (1 + λᵢ)` for Hermitian `Q`.
* `one_add_det_le_det_one_add` : `1 + det Q ≤ det (1 + Q)` for positive semidefinite `Q`.
* `det_add_le_det_add` : `det A + det B ≤ det (A + B)` for positive semidefinite `A, B`
  (the weak form of Minkowski's determinant inequality). If `A` is positive definite, write
  `A = C Cᵀ` and `A + B = C (1 + Q) Cᵀ` with `Q = C⁻¹ B C⁻ᵀ`
  (`exists_posSemidef_det_smul_add`, also behind Minkowski's and Ky Fan's inequalities).
-/

open Matrix Finset

namespace DetSuperadditive

/-- `1 + ∏ aᵢ ≤ ∏ (1 + aᵢ)` for nonnegative `aᵢ` over a nonempty index set. -/
theorem one_add_prod_le_prod_one_add {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {a : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) : 1 + ∏ i ∈ s, a i ≤ ∏ i ∈ s, (1 + a i) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton j => simp
  | cons j s hj hs ih =>
    rw [prod_cons, prod_cons]
    have hj0 := ha j (mem_cons_self j s)
    have ih' := ih fun i hi => ha i (mem_cons_of_mem hi)
    have hp : 0 ≤ ∏ i ∈ s, a i := prod_nonneg fun i hi => ha i (mem_cons_of_mem hi)
    nlinarith

/-- `det (c • 1 + d • Q) = ∏ (c + d λᵢ)` for a real symmetric `Q`. -/
theorem det_smul_one_add_smul {n : Type*} [Fintype n] [DecidableEq n] {Q : Matrix n n ℝ}
    (hQ : Q.IsHermitian) (c d : ℝ) :
    (c • (1 : Matrix n n ℝ) + d • Q).det = ∏ i, (c + d * hQ.eigenvalues i) := by
  set U := hQ.eigenvectorUnitary
  have hs := hQ.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hs
  have hU : (U : Matrix n n ℝ) * star (U : Matrix n n ℝ) = 1 :=
    Unitary.mul_star_self_of_mem U.property
  have h1 : c • (1 : Matrix n n ℝ) + d • Q = (U : Matrix n n ℝ) *
      diagonal (fun i => c + d * hQ.eigenvalues i) * star (U : Matrix n n ℝ) := by
    have hd : diagonal (fun i => c + d * hQ.eigenvalues i) =
        c • (1 : Matrix n n ℝ) + d • diagonal (RCLike.ofReal ∘ hQ.eigenvalues) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [hd, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, hU, mul_smul_comm,
      smul_mul_assoc, ← hs]
  rw [h1, det_mul, det_mul, det_diagonal, mul_comm, ← mul_assoc, ← det_mul,
    Unitary.star_mul_self_of_mem U.property, det_one, one_mul]

/-- `det (1 + Q) = ∏ (1 + λᵢ)` for a real symmetric `Q`. -/
theorem det_one_add_eq_prod {n : Type*} [Fintype n] [DecidableEq n] {Q : Matrix n n ℝ}
    (hQ : Q.IsHermitian) : (1 + Q).det = ∏ i, (1 + hQ.eigenvalues i) := by
  simpa using det_smul_one_add_smul hQ 1 1

/-- `1 + det Q ≤ det (1 + Q)` for positive semidefinite `Q` (of positive size). -/
theorem one_add_det_le_det_one_add {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) : 1 + Q.det ≤ (1 + Q).det := by
  rw [det_one_add_eq_prod hQ.isHermitian, hQ.isHermitian.det_eq_prod_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, id]
  exact one_add_prod_le_prod_one_add univ_nonempty fun i _ => hQ.eigenvalues_nonneg i

open scoped MatrixOrder Matrix.Norms.L2Operator in
/-- **Reduction to `A = 1`.** If `A = C Cᵀ` is positive definite and `B` is positive semidefinite,
then `Q = C⁻¹ B C⁻ᵀ` is positive semidefinite and `det (s A + t B) = det A · det (s + t Q)`. -/
theorem exists_posSemidef_det_smul_add {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosSemidef) :
    ∃ Q : Matrix n n ℝ, Q.PosSemidef ∧ B.det = A.det * Q.det ∧ (A + B).det = A.det * (1 + Q).det ∧
      ∀ s t : ℝ, (s • A + t • B).det = A.det * (s • (1 : Matrix n n ℝ) + t • Q).det := by
  obtain ⟨C, hC⟩ : ∃ C : Matrix n n ℝ, A = C * Cᴴ := by
    obtain ⟨D, hD⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hA.posSemidef.nonneg
    exact ⟨Dᴴ, by rw [conjTranspose_conjTranspose]; exact hD⟩
  have hdetA : A.det = C.det * Cᴴ.det := by rw [hC, det_mul]
  have hA0 := hA.det_pos
  have hCinv : C * C⁻¹ = 1 := mul_nonsing_inv C <| isUnit_iff_ne_zero.2 fun h => by
    simp [hdetA, h] at hA0
  have hBQ : C * (C⁻¹ * B * (C⁻¹)ᴴ) * Cᴴ = B := by
    simp only [← mul_assoc, hCinv, one_mul]
    rw [mul_assoc, ← conjTranspose_mul, hCinv, conjTranspose_one, mul_one]
  have key : ∀ s t : ℝ, (s • A + t • B).det =
      A.det * (s • (1 : Matrix n n ℝ) + t • (C⁻¹ * B * (C⁻¹)ᴴ)).det := fun s t => by
    have : s • A + t • B = C * (s • (1 : Matrix n n ℝ) + t • (C⁻¹ * B * (C⁻¹)ᴴ)) * Cᴴ := by
      rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, ← hC, mul_smul_comm,
        smul_mul_assoc, hBQ]
    rw [this, det_mul, det_mul, hdetA]
    ring
  exact ⟨_, hB.mul_mul_conjTranspose_same _, by simpa using key 0 1, by simpa using key 1 1, key⟩

theorem det_add_of_posDef {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosSemidef) : A.det + B.det ≤ (A + B).det := by
  obtain ⟨Q, hQ, hdetB, hdet, -⟩ := exists_posSemidef_det_smul_add hA hB
  rw [hdetB, hdet]
  nlinarith [one_add_det_le_det_one_add hQ, hA.det_pos]

/-- **Superadditivity of the determinant**: `det A + det B ≤ det (A + B)` for positive
semidefinite `A, B` of positive size. -/
theorem det_add_le_det_add {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A B : Matrix n n ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    A.det + B.det ≤ (A + B).det := by
  by_cases hA0 : A.det = 0
  · by_cases hB0 : B.det = 0
    · rw [hA0, hB0, add_zero]
      exact (hA.add hB).det_nonneg
    · have := det_add_of_posDef (hB.posDef_iff_det_ne_zero.2 hB0) hA
      rwa [add_comm B.det, add_comm B] at this
  · exact det_add_of_posDef (hA.posDef_iff_det_ne_zero.2 hA0) hB

end DetSuperadditive
