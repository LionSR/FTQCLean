/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Triangularization and Schur's theorem

Over an algebraically closed field `K`, every endomorphism `f` of a finite-dimensional space
leaves a complete flag invariant. We build the flag one vector at a time: if `W` is a proper
invariant subspace, an eigenvector of the induced map on `V ⧸ W` lifts to a vector `u ∉ W`
with `f u ∈ W ⊔ K ∙ u`.

* `Triangularization.exists_basis_triangular` : a basis with `f (b j) ∈ span {b i | i ≤ j}`.
* `Triangularization.exists_conj_blockTriangular` : every square matrix over `K` is similar to
  an upper triangular matrix.

Gram–Schmidt preserves the spans `span {b i | i ≤ j}`, so over `ℂ` the basis can be made
orthonormal:

* `Triangularization.exists_orthonormalBasis_triangular`, `Triangularization.schur` :
  **Schur's theorem**, `A = U T Uᴴ` with `U` unitary and `T` upper triangular.
* `Triangularization.eq_diagonal_of_normal` : a normal upper triangular matrix is diagonal.
* `Triangularization.exists_unitary_diagonal_of_normal`,
  `Triangularization.normal_of_unitary_diagonal` : the **spectral theorem for normal
  matrices**, `AᴴA = AAᴴ` iff `A` is unitarily diagonalizable.

## References

* S. Axler, *Linear Algebra Done Right*, 4th ed., Springer (2024), §5.E and §6.B.
* R. A. Horn, C. R. Johnson, *Matrix Analysis*, 2nd ed., CUP (2013), Theorem 2.3.1 and §2.5.
-/

open Module Submodule Set InnerProductSpace

namespace Triangularization

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- One step of the flag construction: an invariant proper subspace can be enlarged by one
vector while staying invariant. -/
theorem exists_step [IsAlgClosed K] [FiniteDimensional K V] (f : End K V) {W : Submodule K V}
    (hW : ∀ x ∈ W, f x ∈ W) (hne : W ≠ ⊤) : ∃ u, u ∉ W ∧ f u ∈ W ⊔ K ∙ u := by
  have : Nontrivial (V ⧸ W) := Submodule.Quotient.nontrivial_iff.mpr hne
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (W.mapQ W f hW)
  obtain ⟨q, hq⟩ := hμ.exists_hasEigenvector
  obtain ⟨u, rfl⟩ := W.mkQ_surjective q
  refine ⟨u, fun hu => hq.2 ((Submodule.Quotient.mk_eq_zero W).mpr hu), ?_⟩
  have h1 := hq.apply_eq_smul
  rw [mkQ_apply, mapQ_apply, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] at h1
  have : f u = (f u - μ • u) + μ • u := by abel
  rw [this]
  exact Submodule.add_mem _ (mem_sup_left h1) (mem_sup_right (Submodule.smul_mem _ _
    (mem_span_singleton_self u)))

/-- A family is *triangular* for `f` if each `f (u j)` lies in the span of `u i`, `i ≤ j`. -/
def IsTriangular {k : ℕ} (f : End K V) (u : Fin k → V) : Prop :=
  ∀ j, f (u j) ∈ span K (u '' Iic j)

theorem span_le_of_triangular {k : ℕ} {f : End K V} {u : Fin k → V} (h : IsTriangular f u) :
    ∀ x ∈ span K (range u), f x ∈ span K (range u) := by
  intro x hx
  have : (span K (range u)).map f ≤ span K (range u) := by
    rw [Submodule.map_span, span_le]
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    exact span_mono (image_subset_range _ _) (h j)
  exact this (mem_map_of_mem hx)

theorem exists_triangular [IsAlgClosed K] [FiniteDimensional K V] (f : End K V) :
    ∀ k ≤ finrank K V, ∃ u : Fin k → V, LinearIndependent K u ∧ IsTriangular f u := by
  intro k
  induction k with
  | zero => intro; exact ⟨Fin.elim0, linearIndependent_empty_type, fun j => j.elim0⟩
  | succ k ih =>
    intro hk
    obtain ⟨u, hli, htri⟩ := ih (by omega)
    have hne : span K (range u) ≠ ⊤ := by
      intro htop
      have := finrank_span_eq_card hli
      rw [htop, finrank_top, Fintype.card_fin] at this
      omega
    obtain ⟨w, hw, hfw⟩ := exists_step f (span_le_of_triangular htri) hne
    refine ⟨Fin.snoc u w, linearIndependent_finSnoc.mpr ⟨hli, hw⟩, fun j => ?_⟩
    refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [Fin.snoc_last]
      refine (sup_le ?_ ?_ : _ ≤ span K _) hfw
      · rw [span_le]
        rintro _ ⟨i, rfl⟩
        refine subset_span ⟨i.castSucc, Fin.le_last _, ?_⟩
        simp
      · rw [span_singleton_le_iff_mem]
        exact subset_span ⟨Fin.last k, mem_Iic.mpr le_rfl, by simp⟩
    · rw [Fin.snoc_castSucc]
      refine span_mono ?_ (htri j)
      rintro _ ⟨i, hi, rfl⟩
      exact ⟨i.castSucc, by simpa using hi, by simp⟩

/-- **Triangularization**: over an algebraically closed field, every endomorphism of a
finite-dimensional space has a basis in which `f (b j) ∈ span {b i | i ≤ j}`. -/
theorem exists_basis_triangular [IsAlgClosed K] [FiniteDimensional K V] (f : End K V) {m : ℕ}
    (hm : finrank K V = m) : ∃ b : Basis (Fin m) K V, ∀ j, f (b j) ∈ span K (b '' Iic j) := by
  rcases m with _ | m
  · exact ⟨Module.finBasisOfFinrankEq K V hm, fun j => j.elim0⟩
  obtain ⟨u, hli, htri⟩ := exists_triangular f _ hm.ge
  refine ⟨basisOfLinearIndependentOfCardEqFinrank hli (by simp [hm]), ?_⟩
  intro j
  simpa [coe_basisOfLinearIndependentOfCardEqFinrank] using htri j

/-- In a triangularizing basis, the matrix of `f` is upper triangular. -/
theorem toMatrix_blockTriangular {m : ℕ} {f : End K V} {b : Basis (Fin m) K V}
    (h : ∀ j, f (b j) ∈ span K (b '' Iic j)) :
    (LinearMap.toMatrix b b f).IsUpperTriangular := by
  intro i j hij
  rw [LinearMap.toMatrix_apply]
  by_contra hne
  have hsub := b.mem_span_image.mp (h j)
  have : i ∈ Iic j := hsub (Finsupp.mem_support_iff.mpr hne)
  exact absurd (mem_Iic.mp this) (not_le.mpr hij)

/-- **Triangularization of matrices**: over an algebraically closed field every square matrix
is similar to an upper triangular one. -/
theorem exists_conj_blockTriangular [IsAlgClosed K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    ∃ P : (Matrix (Fin n) (Fin n) K)ˣ, ((P⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) * A * P :
      Matrix (Fin n) (Fin n) K).IsUpperTriangular := by
  obtain ⟨b, hb⟩ := exists_basis_triangular (Matrix.toLin' A) (Module.finrank_fin_fun K)
  let e := Pi.basisFun K (Fin n)
  let P : (Matrix (Fin n) (Fin n) K)ˣ :=
    ⟨e.toMatrix b, b.toMatrix e, e.toMatrix_mul_toMatrix_flip b, b.toMatrix_mul_toMatrix_flip e⟩
  refine ⟨P, ?_⟩
  have key := basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix (b := b) (c := b)
    (b' := e) (c' := e) (Matrix.toLin' A)
  rw [LinearMap.toMatrix_eq_toMatrix', 
    show LinearMap.toMatrix' (Matrix.toLin' A) = A from Matrix.toMatrix'_mulVecLin A] at key
  change (b.toMatrix e * A * e.toMatrix b).IsUpperTriangular
  rw [key]
  exact toMatrix_blockTriangular hb

/-! ### Schur's unitary triangularization -/

section Schur

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- **Schur's theorem** (operator form): every endomorphism of a finite-dimensional complex inner
product space is upper triangular in some orthonormal basis. -/
theorem exists_orthonormalBasis_triangular (f : E →ₗ[ℂ] E) {m : ℕ} (hm : finrank ℂ E = m) :
    ∃ b : OrthonormalBasis (Fin m) ℂ E, ∀ j, f (b j) ∈ span ℂ (b '' Iic j) := by
  obtain ⟨u, hu⟩ := exists_basis_triangular f hm
  let b := gramSchmidtOrthonormalBasis (𝕜 := ℂ) (by simp [hm]) (u : Fin m → E)
  have hb : ∀ j, b j = gramSchmidtNormed ℂ (u : Fin m → E) j := fun j =>
    gramSchmidtOrthonormalBasis_apply _ (norm_ne_zero_iff.mp (by
      rw [gramSchmidtNormed_unit_length _ u.linearIndependent]; exact one_ne_zero))
  have hspan : ∀ j, span ℂ (b '' Iic j) = span ℂ ((u : Fin m → E) '' Iic j) := fun j => by
    rw [image_congr fun i _ => hb i, span_gramSchmidtNormed, span_gramSchmidt_Iic]
  refine ⟨b, fun j => ?_⟩
  rw [hspan]
  have hinv : (span ℂ ((u : Fin m → E) '' Iic j)).map f ≤ span ℂ ((u : Fin m → E) '' Iic j) := by
    rw [Submodule.map_span, span_le]
    rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    exact span_mono (Set.image_mono (Iic_subset_Iic.mpr hi)) (hu i)
  exact hinv (mem_map_of_mem (by rw [← hspan]; exact subset_span ⟨j, mem_Iic.mpr le_rfl, rfl⟩))

/-- Conjugating by the matrix of an orthonormal basis gives the matrix in that basis. -/
theorem conj_eq_toMatrix {n : ℕ} (b : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)))
    (M : Matrix (Fin n) (Fin n) ℂ) :
    star ((EuclideanSpace.basisFun (Fin n) ℂ).toBasis.toMatrix b.toBasis) * M *
        (EuclideanSpace.basisFun (Fin n) ℂ).toBasis.toMatrix b.toBasis =
      LinearMap.toMatrix b.toBasis b.toBasis (Matrix.toEuclideanLin M) := by
  set e := EuclideanSpace.basisFun (Fin n) ℂ
  have hU := e.toMatrix_orthonormalBasis_mem_unitary b
  have hstar : star (e.toBasis.toMatrix b.toBasis) = b.toBasis.toMatrix e.toBasis := by
    have h1 : star (e.toBasis.toMatrix b.toBasis) * e.toBasis.toMatrix b.toBasis = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp hU
    have h2 : e.toBasis.toMatrix b.toBasis * b.toBasis.toMatrix e.toBasis = 1 :=
      e.toBasis.toMatrix_mul_toMatrix_flip b.toBasis
    calc star (e.toBasis.toMatrix b.toBasis)
        = star (e.toBasis.toMatrix b.toBasis) * (e.toBasis.toMatrix b.toBasis *
            b.toBasis.toMatrix e.toBasis) := by rw [h2, Matrix.mul_one]
      _ = b.toBasis.toMatrix e.toBasis := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  have key := basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix (b := b.toBasis)
    (c := b.toBasis) (b' := e.toBasis) (c' := e.toBasis) (Matrix.toEuclideanLin M)
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin] at key
  rw [hstar, key, Matrix.toEuclideanLin_eq_toLin_orthonormal]

/-- **Schur's theorem** (matrix form): every complex square matrix is unitarily similar to an upper
triangular matrix. -/
theorem schur {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ∃ U ∈ Matrix.unitaryGroup (Fin n) ℂ, (star U * A * U).IsUpperTriangular := by
  obtain ⟨b, hb⟩ := exists_orthonormalBasis_triangular (Matrix.toEuclideanLin A)
    (finrank_euclideanSpace_fin)
  refine ⟨_, (EuclideanSpace.basisFun (Fin n) ℂ).toMatrix_orthonormalBasis_mem_unitary b, ?_⟩
  rw [← b.coe_toBasis, conj_eq_toMatrix]
  exact toMatrix_blockTriangular fun j => by simpa using hb j

/-! ### Normal matrices -/

open Matrix in
/-- A normal upper triangular matrix is diagonal. -/
theorem eq_diagonal_of_normal {n : ℕ} {T : Matrix (Fin n) (Fin n) ℂ} (hT : T.IsUpperTriangular)
    (hN : star T * T = T * star T) : T = diagonal fun i => T i i := by
  have key : ∀ k : ℕ, ∀ i : Fin n, i.val = k → ∀ j, i < j → T i j = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro i hik j hij
      have hcol : ∀ l, l ≠ i → T l i = 0 := fun l hl => by
        rcases lt_or_gt_of_ne hl with h | h
        · exact ih l.val (hik ▸ h) l rfl i h
        · exact hT h
      have h1 : (star T * T) i i = (Complex.normSq (T i i) : ℂ) := by
        rw [Matrix.mul_apply, Finset.sum_eq_single i (fun l _ hl => by rw [hcol l hl, mul_zero])
          (by simp), star_apply, RCLike.star_def, Complex.normSq_eq_conj_mul_self]
      have h2 : (T * star T) i i = ∑ l, (Complex.normSq (T i l) : ℂ) := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [star_apply, RCLike.star_def, Complex.mul_conj]
      have h3 : ∑ l, Complex.normSq (T i l) = Complex.normSq (T i i) := by
        have := h2.symm.trans (hN ▸ h1)
        exact_mod_cast this
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_eq_left] at h3
      have := (Finset.sum_eq_zero_iff_of_nonneg fun l _ => Complex.normSq_nonneg _).mp h3 j
        (Finset.mem_erase.mpr ⟨(ne_of_lt hij).symm, Finset.mem_univ _⟩)
      exact Complex.normSq_eq_zero.mp this
  ext i j
  rcases lt_trichotomy i j with h | rfl | h
  · rw [key i.val i rfl j h, diagonal_apply_ne _ (ne_of_lt h)]
  · rw [diagonal_apply_eq]
  · rw [hT h, diagonal_apply_ne _ (ne_of_gt h)]

open Matrix in
/-- **Spectral theorem for normal matrices**: a complex matrix commuting with its adjoint is
unitarily diagonalizable. -/
theorem exists_unitary_diagonal_of_normal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hN : star A * A = A * star A) :
    ∃ U ∈ unitaryGroup (Fin n) ℂ, ∃ d : Fin n → ℂ, star U * A * U = diagonal d := by
  obtain ⟨U, hU, hT⟩ := schur A
  refine ⟨U, hU, _, eq_diagonal_of_normal hT ?_⟩
  have h1 : U * star U = 1 := mem_unitaryGroup_iff.mp hU
  simp only [star_mul, star_star, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc U (star U), h1, Matrix.one_mul, ← Matrix.mul_assoc U (star U), h1,
    Matrix.one_mul, ← Matrix.mul_assoc (star A) A, hN, Matrix.mul_assoc]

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

end Schur

end Triangularization
