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
# Simultaneous triangularization of commuting operators

Two commuting endomorphisms `f, g` of a finite-dimensional space over an algebraically closed
field have a common eigenvector: `g` preserves each eigenspace of `f`. Applying this to the maps
induced on quotients `V ⧸ W` gives a complete flag invariant under both maps.

The case `f = g` of one operator is in `FTQCLean.ForMathlib.LinearAlgebra.SchurTriangulation`.

* `Triangularization.eq_diagonal_of_normal` : a normal upper triangular matrix is diagonal.
* `SimultaneousTriangularization.exists_common_eigenvector`
* `SimultaneousTriangularization.exists_basis_triangular` : a common triangularizing basis.
* `SimultaneousTriangularization.exists_conj_upperTriangular` : commuting matrices are
  simultaneously similar to upper triangular matrices.
* `SimultaneousTriangularization.exists_charpoly_add_mul` : the eigenvalues of commuting `A, B`
  can be paired as `(aᵢ, bᵢ)` so that `A + B` and `AB` have eigenvalues `aᵢ + bᵢ` and `aᵢ bᵢ`.
* `SimultaneousTriangularization.schur` : commuting complex matrices are simultaneously
  *unitarily* triangularizable (Gram–Schmidt preserves the flag).
* `SimultaneousTriangularization.exists_unitary_diagonal` : commuting normal matrices are
  simultaneously unitarily diagonalizable.

## References

* S. Axler, *Linear Algebra Done Right*, 4th ed., Springer (2024), §5.E and §6.B.
* R. A. Horn, C. R. Johnson, *Matrix Analysis*, 2nd ed., CUP (2013), Theorems 2.3.3, 2.4.8.1 and
  2.5.5.
-/

open Module Submodule Set InnerProductSpace

namespace Triangularization

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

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

end Triangularization

namespace SimultaneousTriangularization

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Two commuting endomorphisms have a common eigenvector. -/
theorem exists_common_eigenvector [IsAlgClosed K] [FiniteDimensional K V] [Nontrivial V]
    {f g : End K V} (hfg : Commute f g) :
    ∃ v : V, v ≠ 0 ∧ ∃ a b : K, f v = a • v ∧ g v = b • v := by
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue f
  obtain ⟨v₀, hv₀⟩ := hμ.exists_hasEigenvector
  have hE : ∀ x ∈ f.eigenspace μ, g x ∈ f.eigenspace μ := fun x hx => by
    rw [Module.End.mem_eigenspace_iff] at hx ⊢
    rw [← mul_apply_eq_comp, hfg.eq, mul_apply_eq_comp, hx, map_smul]
  have : Nontrivial (f.eigenspace μ) :=
    ⟨⟨⟨v₀, hv₀.1⟩, 0, fun h => hv₀.2 (congrArg Subtype.val h)⟩⟩
  obtain ⟨ν, hν⟩ := Module.End.exists_eigenvalue (g.restrict hE)
  obtain ⟨w, hw⟩ := hν.exists_hasEigenvector
  refine ⟨w, fun h => hw.2 (Subtype.ext h), μ, ν, ?_, ?_⟩
  · exact Module.End.mem_eigenspace_iff.mp w.property
  · have := congrArg Subtype.val hw.apply_eq_smul
    simpa using this

/-- One step of the common flag: a proper subspace invariant under both maps can be enlarged by
one vector while staying invariant under both. -/
theorem exists_step [IsAlgClosed K] [FiniteDimensional K V] {f g : End K V} (hfg : Commute f g)
    {W : Submodule K V} (hWf : ∀ x ∈ W, f x ∈ W) (hWg : ∀ x ∈ W, g x ∈ W) (hne : W ≠ ⊤) :
    ∃ u, u ∉ W ∧ f u ∈ W ⊔ K ∙ u ∧ g u ∈ W ⊔ K ∙ u := by
  have : Nontrivial (V ⧸ W) := Submodule.Quotient.nontrivial_iff.mpr hne
  have hc : Commute (W.mapQ W f hWf) (W.mapQ W g hWg) := by
    refine LinearMap.ext fun q => ?_
    obtain ⟨x, rfl⟩ := W.mkQ_surjective q
    simp only [mul_apply_eq_comp, mkQ_apply, mapQ_apply]
    rw [← mul_apply_eq_comp f, hfg.eq, mul_apply_eq_comp]
  obtain ⟨q, hq, a, b, ha, hb⟩ := exists_common_eigenvector hc
  obtain ⟨u, rfl⟩ := W.mkQ_surjective q
  refine ⟨u, fun hu => hq ((Submodule.Quotient.mk_eq_zero W).mpr hu), ?_, ?_⟩
  · rw [mkQ_apply, mapQ_apply, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] at ha
    have : f u = (f u - a • u) + a • u := by abel
    rw [this]
    exact Submodule.add_mem _ (mem_sup_left ha) (mem_sup_right (Submodule.smul_mem _ _
      (mem_span_singleton_self u)))
  · rw [mkQ_apply, mapQ_apply, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] at hb
    have : g u = (g u - b • u) + b • u := by abel
    rw [this]
    exact Submodule.add_mem _ (mem_sup_left hb) (mem_sup_right (Submodule.smul_mem _ _
      (mem_span_singleton_self u)))

open Triangularization in
theorem snoc_triangular {k : ℕ} {f : End K V} {u : Fin k → V} (h : IsTriangular f u) {w : V}
    (hw : f w ∈ span K (range u) ⊔ K ∙ w) : IsTriangular f (Fin.snoc u w : Fin (k + 1) → V) := by
  intro j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · rw [Fin.snoc_last]
    refine (sup_le ?_ ?_ : _ ≤ span K _) hw
    · rw [span_le]
      rintro _ ⟨i, rfl⟩
      refine subset_span ⟨i.castSucc, Fin.le_last _, ?_⟩
      simp
    · rw [span_singleton_le_iff_mem]
      exact subset_span ⟨Fin.last k, mem_Iic.mpr le_rfl, by simp⟩
  · rw [Fin.snoc_castSucc]
    refine span_mono ?_ (h j)
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨i.castSucc, by simpa using hi, by simp⟩

open Triangularization in
theorem exists_triangular [IsAlgClosed K] [FiniteDimensional K V] {f g : End K V}
    (hfg : Commute f g) : ∀ k ≤ finrank K V, ∃ u : Fin k → V,
      LinearIndependent K u ∧ IsTriangular f u ∧ IsTriangular g u := by
  intro k
  induction k with
  | zero => intro; exact ⟨Fin.elim0, linearIndependent_empty_type, fun j => j.elim0,
      fun j => j.elim0⟩
  | succ k ih =>
    intro hk
    obtain ⟨u, hli, hf, hg⟩ := ih (by omega)
    have hne : span K (range u) ≠ ⊤ := by
      intro htop
      have := finrank_span_eq_card hli
      rw [htop, finrank_top, Fintype.card_fin] at this
      omega
    obtain ⟨w, hw, hfw, hgw⟩ :=
      exists_step hfg (span_le_of_triangular hf) (span_le_of_triangular hg) hne
    exact ⟨Fin.snoc u w, linearIndependent_finSnoc.mpr ⟨hli, hw⟩, snoc_triangular hf hfw,
      snoc_triangular hg hgw⟩

/-- **Simultaneous triangularization**: two commuting endomorphisms have a common triangularizing
basis. -/
theorem exists_basis_triangular [IsAlgClosed K] [FiniteDimensional K V] {f g : End K V}
    (hfg : Commute f g) {m : ℕ} (hm : finrank K V = m) :
    ∃ b : Basis (Fin m) K V, (∀ j, f (b j) ∈ span K (b '' Iic j)) ∧
      ∀ j, g (b j) ∈ span K (b '' Iic j) := by
  rcases m with _ | m
  · exact ⟨Module.finBasisOfFinrankEq K V hm, fun j => j.elim0, fun j => j.elim0⟩
  obtain ⟨u, hli, hf, hg⟩ := exists_triangular hfg _ hm.ge
  refine ⟨basisOfLinearIndependentOfCardEqFinrank hli (by simp [hm]), fun j => ?_, fun j => ?_⟩
  · simpa [coe_basisOfLinearIndependentOfCardEqFinrank] using hf j
  · simpa [coe_basisOfLinearIndependentOfCardEqFinrank] using hg j

/-! ### Matrices -/

open Matrix Polynomial

theorem commute_toLin' {n : ℕ} {A B : Matrix (Fin n) (Fin n) K} (h : Commute A B) :
    Commute (Matrix.toLin' A) (Matrix.toLin' B) := by
  change A.mulVecLin ∘ₗ B.mulVecLin = B.mulVecLin ∘ₗ A.mulVecLin
  rw [← Matrix.mulVecLin_mul, ← Matrix.mulVecLin_mul, h.eq]

/-- **Simultaneous triangularization of commuting matrices** over an algebraically closed field. -/
theorem exists_conj_upperTriangular [IsAlgClosed K] {n : ℕ} {A B : Matrix (Fin n) (Fin n) K}
    (hAB : Commute A B) : ∃ P : (Matrix (Fin n) (Fin n) K)ˣ,
      ((P⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) * A * P : Matrix (Fin n) (Fin n) K).IsUpperTriangular ∧
      ((P⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) * B * P : Matrix (Fin n) (Fin n) K).IsUpperTriangular
      := by
  obtain ⟨b, hbA, hbB⟩ := exists_basis_triangular (commute_toLin' hAB) (Module.finrank_fin_fun K)
  let e := Pi.basisFun K (Fin n)
  let P : (Matrix (Fin n) (Fin n) K)ˣ :=
    ⟨e.toMatrix b, b.toMatrix e, e.toMatrix_mul_toMatrix_flip b, b.toMatrix_mul_toMatrix_flip e⟩
  have key : ∀ M : Matrix (Fin n) (Fin n) K,
      b.toMatrix e * M * e.toMatrix b = LinearMap.toMatrix b b (Matrix.toLin' M) := fun M => by
    have := basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix (b := b) (c := b)
      (b' := e) (c' := e) (Matrix.toLin' M)
    rwa [LinearMap.toMatrix_eq_toMatrix',
      show LinearMap.toMatrix' (Matrix.toLin' M) = M from Matrix.toMatrix'_mulVecLin M] at this
  refine ⟨P, ?_, ?_⟩
  · change (b.toMatrix e * A * e.toMatrix b).IsUpperTriangular
    rw [key]
    exact Triangularization.toMatrix_blockTriangular hbA
  · change (b.toMatrix e * B * e.toMatrix b).IsUpperTriangular
    rw [key]
    exact Triangularization.toMatrix_blockTriangular hbB

theorem diag_mul_of_upperTriangular {n : ℕ} {T S : Matrix (Fin n) (Fin n) K}
    (hT : T.IsUpperTriangular) (hS : S.IsUpperTriangular) (i : Fin n) :
    (T * S) i i = T i i * S i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with h | h
    · rw [hT h, zero_mul]
    · rw [hS h, mul_zero]
  · simp

/-- **Eigenvalues of sums and products of commuting matrices**: they can be paired so that the
eigenvalues of `A + B` and `A B` are `aᵢ + bᵢ` and `aᵢ bᵢ`. -/
theorem exists_charpoly_add_mul [IsAlgClosed K] {n : ℕ} {A B : Matrix (Fin n) (Fin n) K}
    (hAB : Commute A B) : ∃ a b : Fin n → K,
      A.charpoly = ∏ i, (X - C (a i)) ∧ B.charpoly = ∏ i, (X - C (b i)) ∧
      (A + B).charpoly = ∏ i, (X - C (a i + b i)) ∧ (A * B).charpoly = ∏ i, (X - C (a i * b i))
      := by
  obtain ⟨P, hA, hB⟩ := exists_conj_upperTriangular hAB
  set Q : Matrix (Fin n) (Fin n) K := ((P⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) :
    Matrix (Fin n) (Fin n) K) with hQ
  set R : Matrix (Fin n) (Fin n) K := (P : Matrix (Fin n) (Fin n) K) with hR
  set T := Q * A * R
  set S := Q * B * R
  have hRQ : R * Q = 1 := by rw [hQ, hR, Units.mul_inv]
  have hc : ∀ M : Matrix (Fin n) (Fin n) K, M.charpoly = (Q * M * R).charpoly :=
    fun M => by rw [hQ, hR, coe_units_inv, charpoly_units_conj']
  have hsum : Q * (A + B) * R = T + S := by
    simp only [T, S, Matrix.mul_add, Matrix.add_mul]
  have hprod : Q * (A * B) * R = T * S := by
    simp only [T, S, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc R Q, hRQ, Matrix.one_mul]
  refine ⟨fun i => T i i, fun i => S i i, ?_, ?_, ?_, ?_⟩
  · rw [hc A, charpoly_of_isUpperTriangular _ hA]
  · rw [hc B, charpoly_of_isUpperTriangular _ hB]
  · rw [hc, hsum, charpoly_of_isUpperTriangular _ (hA.add hB)]
    rfl
  · rw [hc, hprod, charpoly_of_isUpperTriangular _ (hA.mul hB)]
    simp only [diag_mul_of_upperTriangular hA hB]

/-! ### Unitary simultaneous triangularization -/

section Unitary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- Gram–Schmidt preserves triangularity. -/
theorem gramSchmidt_triangular {m : ℕ} (h : finrank ℂ E = Fintype.card (Fin m))
    (u : Basis (Fin m) ℂ E) {f : E →ₗ[ℂ] E} (hu : ∀ j, f (u j) ∈ span ℂ (u '' Iic j)) (j : Fin m) :
    f (gramSchmidtOrthonormalBasis h (u : Fin m → E) j) ∈
      span ℂ (gramSchmidtOrthonormalBasis h (u : Fin m → E) '' Iic j) := by
  set b := gramSchmidtOrthonormalBasis h (u : Fin m → E)
  have hb : ∀ j, b j = gramSchmidtNormed ℂ (u : Fin m → E) j := fun j =>
    gramSchmidtOrthonormalBasis_apply _ (norm_ne_zero_iff.mp (by
      rw [gramSchmidtNormed_unit_length _ u.linearIndependent]; exact one_ne_zero))
  have hspan : ∀ j, span ℂ (b '' Iic j) = span ℂ ((u : Fin m → E) '' Iic j) := fun j => by
    rw [image_congr fun i _ => hb i, span_gramSchmidtNormed, span_gramSchmidt_Iic]
  rw [hspan]
  have hinv : (span ℂ ((u : Fin m → E) '' Iic j)).map f ≤ span ℂ ((u : Fin m → E) '' Iic j) := by
    rw [Submodule.map_span, span_le]
    rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    exact span_mono (Set.image_mono (Iic_subset_Iic.mpr hi)) (hu i)
  exact hinv (mem_map_of_mem (by rw [← hspan]; exact subset_span ⟨j, mem_Iic.mpr le_rfl, rfl⟩))

/-- Two commuting operators on a finite-dimensional complex inner product space are upper
triangular in a common orthonormal basis. -/
theorem exists_orthonormalBasis_triangular {f g : E →ₗ[ℂ] E} (hfg : Commute f g) {m : ℕ}
    (hm : finrank ℂ E = m) : ∃ b : OrthonormalBasis (Fin m) ℂ E,
      (∀ j, f (b j) ∈ span ℂ (b '' Iic j)) ∧ ∀ j, g (b j) ∈ span ℂ (b '' Iic j) := by
  obtain ⟨u, hf, hg⟩ := exists_basis_triangular hfg hm
  have h : finrank ℂ E = Fintype.card (Fin m) := by simp [hm]
  exact ⟨_, gramSchmidt_triangular h u hf, gramSchmidt_triangular h u hg⟩

theorem toEuclideanLin_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.toEuclideanLin (A * B) = Matrix.toEuclideanLin A * Matrix.toEuclideanLin B := by
  simp only [Matrix.toEuclideanLin_eq_toLin_orthonormal, Module.End.mul_eq_comp]
  exact Matrix.toLin_mul _ _ _ A B

/-- **Simultaneous Schur form**: commuting complex matrices are simultaneously unitarily
triangularizable. -/
theorem schur {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ} (hAB : Commute A B) :
    ∃ U ∈ unitaryGroup (Fin n) ℂ, (star U * A * U).IsUpperTriangular ∧
      (star U * B * U).IsUpperTriangular := by
  have hc : Commute (Matrix.toEuclideanLin A) (Matrix.toEuclideanLin B) := by
    change _ * _ = _ * _
    rw [← toEuclideanLin_mul, ← toEuclideanLin_mul, hAB.eq]
  obtain ⟨b, hbA, hbB⟩ := exists_orthonormalBasis_triangular hc finrank_euclideanSpace_fin
  set e := EuclideanSpace.basisFun (Fin n) ℂ
  refine ⟨e.toBasis.toMatrix b.toBasis, e.toMatrix_orthonormalBasis_mem_unitary b, ?_, ?_⟩
  · rw [Triangularization.conj_eq_toMatrix]
    exact Triangularization.toMatrix_blockTriangular fun j => by simpa using hbA j
  · rw [Triangularization.conj_eq_toMatrix]
    exact Triangularization.toMatrix_blockTriangular fun j => by simpa using hbB j

theorem normal_conj {n : ℕ} {A U : Matrix (Fin n) (Fin n) ℂ} (hU : U ∈ unitaryGroup (Fin n) ℂ)
    (hN : star A * A = A * star A) :
    star (star U * A * U) * (star U * A * U) = (star U * A * U) * star (star U * A * U) := by
  have h1 : U * star U = 1 := mem_unitaryGroup_iff.mp hU
  simp only [star_mul, star_star, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc U (star U), h1, Matrix.one_mul, ← Matrix.mul_assoc U (star U), h1,
    Matrix.one_mul, ← Matrix.mul_assoc (star A) A, hN, Matrix.mul_assoc]

/-- **Commuting normal matrices are simultaneously unitarily diagonalizable.** -/
theorem exists_unitary_diagonal {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ} (hAB : Commute A B)
    (hA : star A * A = A * star A) (hB : star B * B = B * star B) :
    ∃ U ∈ unitaryGroup (Fin n) ℂ, ∃ a b : Fin n → ℂ,
      star U * A * U = diagonal a ∧ star U * B * U = diagonal b := by
  obtain ⟨U, hU, hTA, hTB⟩ := schur hAB
  exact ⟨U, hU, _, _, Triangularization.eq_diagonal_of_normal hTA (normal_conj hU hA),
    Triangularization.eq_diagonal_of_normal hTB (normal_conj hU hB)⟩

end Unitary

end SimultaneousTriangularization
