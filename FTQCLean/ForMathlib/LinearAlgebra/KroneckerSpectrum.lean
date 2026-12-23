/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.LinearAlgebra.SchurTriangulation
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Eigenvalues of Kronecker products and Kronecker sums

Over an algebraically closed field, triangularize `A = P T P⁻¹` and `B = Q S Q⁻¹`. Then
`A ⊗ B = (P ⊗ Q)(T ⊗ S)(P ⊗ Q)⁻¹`, and `T ⊗ S` and `T ⊗ 1 + 1 ⊗ S` are upper triangular for the
lexicographic order on `Fin n × Fin m`.

* `KroneckerSpectrum.exists_charpoly_kronecker` : with `aᵢ`, `bⱼ` the eigenvalues of `A`, `B`,
  `χ_{A⊗B} = ∏ (X - aᵢ bⱼ)` and `χ_{A⊗1+1⊗B} = ∏ (X - (aᵢ + bⱼ))`.
* `KroneckerSpectrum.spectrum_kronecker` : `σ(A ⊗ B) = σ(A) σ(B)`.
* `KroneckerSpectrum.spectrum_kroneckerSum` : `σ(A ⊗ 1 + 1 ⊗ B) = σ(A) + σ(B)`. This is the
  operator `X ↦ AX + XBᵀ` behind the Sylvester and Lyapunov equations, and it gives the spectra
  of Laplacians of Cartesian products of graphs.

## References

* R. A. Horn, C. R. Johnson, *Topics in Matrix Analysis*, CUP (1991), Theorems 4.2.12 and 4.4.5.
-/

open Matrix Polynomial
open scoped Kronecker

namespace KroneckerSpectrum

variable {K : Type*} [Field K] {n m : ℕ}

/-- The Kronecker sum `A ⊗ 1 + 1 ⊗ B`. -/
abbrev kroneckerSum (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin m) (Fin m) K) :
    Matrix (Fin n × Fin m) (Fin n × Fin m) K :=
  A ⊗ₖ (1 : Matrix (Fin m) (Fin m) K) + (1 : Matrix (Fin n) (Fin n) K) ⊗ₖ B

/-- A matrix indexed by `Fin n × Fin m` that is upper triangular for the lexicographic order has
characteristic polynomial `∏ (X - Mᵢᵢ)`. -/
theorem charpoly_of_lex_triangular {M : Matrix (Fin n × Fin m) (Fin n × Fin m) K}
    (hM : ∀ i k j l, (j < i ∨ (j = i ∧ l < k)) → M (i, k) (j, l) = 0) :
    M.charpoly = ∏ i, ∏ k, (X - C (M (i, k) (i, k))) := by
  let e : Fin n × Fin m ≃ Lex (Fin n × Fin m) := toLex
  rw [← charpoly_reindex e M]
  have ht : (reindex e e M).IsUpperTriangular := by
    intro a b hab
    rw [reindex_apply, submatrix_apply]
    obtain ⟨⟨i, k⟩, rfl⟩ := e.surjective a
    obtain ⟨⟨j, l⟩, rfl⟩ := e.surjective b
    simp only [Equiv.symm_apply_apply]
    exact hM i k j l (Prod.Lex.toLex_lt_toLex.mp hab)
  rw [charpoly_of_isUpperTriangular _ ht]
  calc ∏ a, (X - C (reindex e e M a a)) = ∏ p : Fin n × Fin m, (X - C (M p p)) :=
        Fintype.prod_equiv e.symm _ _ fun a => by simp [reindex_apply]
    _ = _ := Fintype.prod_prod_type _

theorem lex_kronecker {T : Matrix (Fin n) (Fin n) K} {S : Matrix (Fin m) (Fin m) K}
    (hT : T.IsUpperTriangular) (hS : S.IsUpperTriangular) :
    ∀ i k j l, (j < i ∨ (j = i ∧ l < k)) → (T ⊗ₖ S) (i, k) (j, l) = 0 := by
  rintro i k j l (h | ⟨rfl, h⟩)
  · rw [kronecker_apply, hT h, zero_mul]
  · rw [kronecker_apply, hS h, mul_zero]

theorem lex_kroneckerSum {T : Matrix (Fin n) (Fin n) K} {S : Matrix (Fin m) (Fin m) K}
    (hT : T.IsUpperTriangular) (hS : S.IsUpperTriangular) :
    ∀ i k j l, (j < i ∨ (j = i ∧ l < k)) → kroneckerSum T S (i, k) (j, l) = 0 := by
  rintro i k j l (h | ⟨rfl, h⟩)
  · unfold kroneckerSum
    rw [Matrix.add_apply, kronecker_apply, kronecker_apply, hT h, zero_mul,
      one_apply_ne (ne_of_lt h).symm, zero_mul, zero_add]
  · unfold kroneckerSum
    rw [Matrix.add_apply, kronecker_apply, kronecker_apply, hS h, mul_zero,
      one_apply_ne (ne_of_lt h).symm, mul_zero, add_zero]

/-- **Eigenvalues of Kronecker products and sums**: if `A` has eigenvalues `aᵢ` and `B` has
eigenvalues `bⱼ`, then `A ⊗ B` has eigenvalues `aᵢ bⱼ` and `A ⊗ 1 + 1 ⊗ B` has eigenvalues
`aᵢ + bⱼ`, with multiplicity. -/
theorem exists_charpoly_kronecker [IsAlgClosed K] (A : Matrix (Fin n) (Fin n) K)
    (B : Matrix (Fin m) (Fin m) K) : ∃ (a : Fin n → K) (b : Fin m → K),
      A.charpoly = ∏ i, (X - C (a i)) ∧ B.charpoly = ∏ j, (X - C (b j)) ∧
      (A ⊗ₖ B).charpoly = ∏ i, ∏ j, (X - C (a i * b j)) ∧
      (kroneckerSum A B).charpoly = ∏ i, ∏ j, (X - C (a i + b j)) := by
  obtain ⟨P, hT⟩ := Triangularization.exists_conj_blockTriangular A
  obtain ⟨Q, hS⟩ := Triangularization.exists_conj_blockTriangular B
  set P₁ : Matrix (Fin n) (Fin n) K :=
    ((P⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) : Matrix (Fin n) (Fin n) K) with hP₁
  set P₀ : Matrix (Fin n) (Fin n) K := (P : Matrix (Fin n) (Fin n) K) with hP₀
  set Q₁ : Matrix (Fin m) (Fin m) K :=
    ((Q⁻¹ : (Matrix (Fin m) (Fin m) K)ˣ) : Matrix (Fin m) (Fin m) K) with hQ₁
  set Q₀ : Matrix (Fin m) (Fin m) K := (Q : Matrix (Fin m) (Fin m) K) with hQ₀
  set T := P₁ * A * P₀
  set S := Q₁ * B * Q₀
  have hP : P₀ * P₁ = 1 := by rw [hP₀, hP₁, Units.mul_inv]
  have hP' : P₁ * P₀ = 1 := by rw [hP₀, hP₁, Units.inv_mul]
  have hQ : Q₀ * Q₁ = 1 := by rw [hQ₀, hQ₁, Units.mul_inv]
  have hQ' : Q₁ * Q₀ = 1 := by rw [hQ₀, hQ₁, Units.inv_mul]
  let R : (Matrix (Fin n × Fin m) (Fin n × Fin m) K)ˣ :=
    ⟨P₀ ⊗ₖ Q₀, P₁ ⊗ₖ Q₁, by rw [← mul_kronecker_mul, hP, hQ, one_kronecker_one],
      by rw [← mul_kronecker_mul, hP', hQ', one_kronecker_one]⟩
  have hc : ∀ M : Matrix (Fin n × Fin m) (Fin n × Fin m) K,
      M.charpoly = ((P₁ ⊗ₖ Q₁) * M * (P₀ ⊗ₖ Q₀)).charpoly := fun M => by
    have := charpoly_units_conj R⁻¹ M
    rw [← this]
    congr 2
    rw [← coe_units_inv]; rfl
  have hcA : A.charpoly = T.charpoly := by
    rw [show T = (P⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ).val * A * ((P⁻¹ :
      (Matrix (Fin n) (Fin n) K)ˣ).val)⁻¹ by rw [← coe_units_inv, inv_inv], charpoly_units_conj]
  have hcB : B.charpoly = S.charpoly := by
    rw [show S = (Q⁻¹ : (Matrix (Fin m) (Fin m) K)ˣ).val * B * ((Q⁻¹ :
      (Matrix (Fin m) (Fin m) K)ˣ).val)⁻¹ by rw [← coe_units_inv, inv_inv], charpoly_units_conj]
  have hk : (P₁ ⊗ₖ Q₁) * (A ⊗ₖ B) * (P₀ ⊗ₖ Q₀) = T ⊗ₖ S := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul]
  have hs : (P₁ ⊗ₖ Q₁) * (kroneckerSum A B) * (P₀ ⊗ₖ Q₀) =
      kroneckerSum T S := by
    unfold kroneckerSum
    rw [Matrix.mul_add, Matrix.add_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
      ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, hQ', Matrix.mul_one, hP']
  refine ⟨fun i => T i i, fun j => S j j, ?_, ?_, ?_, ?_⟩
  · rw [hcA, charpoly_of_isUpperTriangular _ hT]
  · rw [hcB, charpoly_of_isUpperTriangular _ hS]
  · rw [hc, hk, charpoly_of_lex_triangular (lex_kronecker hT hS)]
    simp
  · rw [hc, hs, charpoly_of_lex_triangular (lex_kroneckerSum hT hS)]
    simp

theorem isRoot_prod_iff {ι : Type*} (s : Finset ι) (a : ι → K) (z : K) :
    IsRoot (∏ i ∈ s, (X - C (a i))) z ↔ ∃ i ∈ s, z = a i := by
  simp [IsRoot, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero]

theorem isRoot_prod_prod_iff (f : Fin n → Fin m → K) (z : K) :
    IsRoot (∏ i, ∏ j, (X - C (f i j))) z ↔ ∃ i j, z = f i j := by
  simp [IsRoot, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero]

open scoped Pointwise in
/-- **The spectrum of a Kronecker product**: `σ(A ⊗ B) = σ(A) σ(B)`. -/
theorem spectrum_kronecker [IsAlgClosed K] (A : Matrix (Fin n) (Fin n) K)
    (B : Matrix (Fin m) (Fin m) K) : spectrum K (A ⊗ₖ B) = spectrum K A * spectrum K B := by
  obtain ⟨a, b, hA, hB, hk, -⟩ := exists_charpoly_kronecker A B
  ext z
  simp only [mem_spectrum_iff_isRoot_charpoly, Set.mem_mul, hA, hB, hk, isRoot_prod_prod_iff,
    isRoot_prod_iff, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, j, rfl⟩; exact ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩; exact ⟨i, j, rfl⟩

open scoped Pointwise in
/-- **The spectrum of a Kronecker sum**: `σ(A ⊗ 1 + 1 ⊗ B) = σ(A) + σ(B)`. -/
theorem spectrum_kroneckerSum [IsAlgClosed K] (A : Matrix (Fin n) (Fin n) K)
    (B : Matrix (Fin m) (Fin m) K) :
    spectrum K (kroneckerSum A B) =
      spectrum K A + spectrum K B := by
  obtain ⟨a, b, hA, hB, -, hs⟩ := exists_charpoly_kronecker A B
  ext z
  simp only [mem_spectrum_iff_isRoot_charpoly, Set.mem_add, hA, hB, hs, isRoot_prod_prod_iff,
    isRoot_prod_iff, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, j, rfl⟩; exact ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩; exact ⟨i, j, rfl⟩

end KroneckerSpectrum
