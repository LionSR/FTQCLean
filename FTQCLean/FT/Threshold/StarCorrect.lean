/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.Module.Submodule.Defs
import QICLean.Algebra.Kronecker.Vectors

/-!
# Correctness of a simulation as an operator identity

After decoding, the space of a block of a quantum code is a tensor product of a logical factor
and a factor recording the syndrome; all the syndrome factors, together with the persistent
environment of the noise, form the *rest*. In these coordinates an operator of a noisy gadget is
a matrix on `L × R`, with `L` a basis of the logical factor and `R` a basis of the rest.

Such an operator `W` is *correct* for a logical operator `G` on the inputs that pass a filter
`P` on the rest if `W * (1 ⊗ P) = G ⊗ A` for some operator `A` on the rest: on the filtered
inputs it acts as `G` on the logical factor and does not entangle it with the rest. No
normalization is imposed on `A`, and for a fixed `G` and `P` the correct operators form a linear
subspace, `starCorrect P G`. This is what makes correctness a specification in the sense of
`LocCircuit.Satisfies`, checked on a spanning set of faults, and what makes it compose: a
correct operator whose outputs pass the filter of the next one composes with it to a correct
operator for the product of the logical operators.

The outcome distribution of a logical measurement follows: on a product input `ψ ⊗ a` whose rest
passes the filter, a correct operator gives `(G ψ) ⊗ a'`, so that the probability of a logical
outcome is that of `G ψ`, times the squared norm of `a'`, which is the probability of the
branch.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Definition 14.8,
Theorem 14.2 and Section 14.2.1 (correctness for the ideal decoder that keeps the syndrome).

## Main definitions

* `starCorrect P G`: the operators acting as `G` on the logical factor on inputs filtered by `P`.
* `starPasses P P'`: the operators whose outputs pass `P'` on inputs filtered by `P`.

## Main statements

* `mul_mem_starCorrect`: correct operators compose.
* `mul_mem_starPasses`: the passing property composes.
* `mem_starCorrect_iff_of_idempotent`: correctness for an idempotent filter as agreement with
  `G ⊗ A` on the filtered inputs.
* `kronecker_mem_starCorrect`: two correct blocks side by side are correct.
* `Matrix.kronecker_mulVec_vecKronecker`: a Kronecker product acts factorwise on product
  vectors.
* `exists_mulVec_prod_of_mem_starCorrect`: a correct operator maps filtered product vectors to
  product vectors with logical factor `G ψ`.
* `sum_normSq_mul`: the logical outcome statistics of a product vector.
-/

open Matrix Kronecker

variable {L L' L'' R R' R'' : Type*}

section Defs

variable [Fintype L] [DecidableEq L] [Fintype R]

/-- The operators that act as the logical operator `G` on the inputs whose rest passes the filter
`P`: those `W` with `W * (1 ⊗ P) = G ⊗ A` for some operator `A` on the rest
(Gottesman, Definition 14.8, p. 256, as an operator identity). They form a linear subspace.

**Book ambiguity:** the book states correctness as an equality of circuit diagrams, which read
as an equality of completely positive maps is not preserved by sums of faults and fails for a
fault of norm other than one. The operator form with an unconstrained `A` is the reading under
which the reduction to Pauli faults (Theorem 10.1) and level reduction (Lemma 14.5) hold. -/
def starCorrect (P : Matrix R R ℂ) (G : Matrix L' L ℂ) :
    Submodule ℂ (Matrix (L' × R') (L × R) ℂ) where
  carrier := {W | ∃ A : Matrix R' R ℂ, W * ((1 : Matrix L L ℂ) ⊗ₖ P) = G ⊗ₖ A}
  add_mem' := by
    rintro W₁ W₂ ⟨A₁, h₁⟩ ⟨A₂, h₂⟩
    exact ⟨A₁ + A₂, by rw [Matrix.add_mul, h₁, h₂, kronecker_add]⟩
  zero_mem' := ⟨0, by rw [Matrix.zero_mul, kronecker_zero]⟩
  smul_mem' := by
    rintro c W ⟨A, h⟩
    exact ⟨c • A, by rw [Matrix.smul_mul, h, kronecker_smul]⟩

theorem mem_starCorrect {P : Matrix R R ℂ} {G : Matrix L' L ℂ}
    {W : Matrix (L' × R') (L × R) ℂ} :
    W ∈ starCorrect P G ↔ ∃ A : Matrix R' R ℂ, W * ((1 : Matrix L L ℂ) ⊗ₖ P) = G ⊗ₖ A :=
  Iff.rfl

/-- For an idempotent filter `P`, an operator is correct for `G` exactly when it agrees with
`G ⊗ A` on the filtered inputs, `W * (1 ⊗ P) = (G ⊗ A) * (1 ⊗ P)`, for some `A`. -/
theorem mem_starCorrect_iff_of_idempotent {P : Matrix R R ℂ} (hP : P * P = P)
    {G : Matrix L' L ℂ} {W : Matrix (L' × R') (L × R) ℂ} :
    W ∈ starCorrect P G ↔ ∃ A : Matrix R' R ℂ,
      W * ((1 : Matrix L L ℂ) ⊗ₖ P) = (G ⊗ₖ A) * ((1 : Matrix L L ℂ) ⊗ₖ P) := by
  constructor
  · rintro ⟨A, hA⟩
    refine ⟨A, ?_⟩
    rw [← hA, Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, hP]
  · rintro ⟨A, hA⟩
    exact ⟨A * P, by rw [hA, ← mul_kronecker_mul, Matrix.mul_one]⟩

variable [Fintype L'] [DecidableEq L'] [Fintype R']

/-- The operators whose outputs pass the filter `P'` on the rest whenever their inputs pass the
filter `P` (the recovery and propagation properties of gadgets in decoded coordinates). -/
def starPasses (P : Matrix R R ℂ) (P' : Matrix R' R' ℂ) :
    Submodule ℂ (Matrix (L' × R') (L × R) ℂ) where
  carrier := {W | ((1 : Matrix L' L' ℂ) ⊗ₖ P') * W * ((1 : Matrix L L ℂ) ⊗ₖ P)
    = W * ((1 : Matrix L L ℂ) ⊗ₖ P)}
  add_mem' := by
    intro W₁ W₂ h₁ h₂
    change _ * W₁ * _ = W₁ * _ at h₁
    change _ * W₂ * _ = W₂ * _ at h₂
    change _ * (W₁ + W₂) * _ = (W₁ + W₂) * _
    rw [Matrix.mul_add, Matrix.add_mul, h₁, h₂, Matrix.add_mul]
  zero_mem' := by simp
  smul_mem' := by
    intro c W h
    change _ * W * _ = W * _ at h
    change _ * (c • W) * _ = (c • W) * _
    rw [Matrix.mul_smul, Matrix.smul_mul, h, Matrix.smul_mul]

/-- Correct operators compose: if `W₁` is correct for `G₁` on inputs filtered by `P₀` and its
outputs pass `P₁`, and `W₂` is correct for `G₂` on inputs filtered by `P₁`, then `W₂ * W₁` is
correct for `G₂ * G₁` on inputs filtered by `P₀` (the induction step of Gottesman,
Theorem 14.2, p. 253). -/
theorem mul_mem_starCorrect {P₀ : Matrix R R ℂ} {P₁ : Matrix R' R' ℂ} {G₁ : Matrix L' L ℂ}
    {G₂ : Matrix L'' L' ℂ} {W₁ : Matrix (L' × R') (L × R) ℂ}
    {W₂ : Matrix (L'' × R'') (L' × R') ℂ} (h₁ : W₁ ∈ starCorrect P₀ G₁)
    (hp : W₁ ∈ starPasses P₀ P₁) (h₂ : W₂ ∈ starCorrect P₁ G₂) :
    W₂ * W₁ ∈ starCorrect P₀ (G₂ * G₁) := by
  obtain ⟨A₁, hA₁⟩ := h₁
  obtain ⟨A₂, hA₂⟩ := h₂
  refine ⟨A₂ * A₁, ?_⟩
  have hp' : ((1 : Matrix L' L' ℂ) ⊗ₖ P₁) * W₁ * ((1 : Matrix L L ℂ) ⊗ₖ P₀)
      = W₁ * ((1 : Matrix L L ℂ) ⊗ₖ P₀) := hp
  calc W₂ * W₁ * ((1 : Matrix L L ℂ) ⊗ₖ P₀)
      = W₂ * (((1 : Matrix L' L' ℂ) ⊗ₖ P₁) * W₁ * ((1 : Matrix L L ℂ) ⊗ₖ P₀)) := by
        rw [hp', Matrix.mul_assoc]
    _ = W₂ * ((1 : Matrix L' L' ℂ) ⊗ₖ P₁) * (W₁ * ((1 : Matrix L L ℂ) ⊗ₖ P₀)) := by
        simp only [Matrix.mul_assoc]
    _ = (G₂ * G₁) ⊗ₖ (A₂ * A₁) := by rw [hA₂, hA₁, ← mul_kronecker_mul]

/-- Composition of the passing property: if the outputs of `W₁` pass `P₁` on inputs filtered by
`P₀`, and the outputs of `W₂` pass `P₂` on inputs filtered by `P₁`, then the outputs of
`W₂ * W₁` pass `P₂` on inputs filtered by `P₀`. -/
theorem mul_mem_starPasses [Fintype L''] [DecidableEq L''] [Fintype R''] {P₀ : Matrix R R ℂ}
    {P₁ : Matrix R' R' ℂ} {P₂ : Matrix R'' R'' ℂ} {W₁ : Matrix (L' × R') (L × R) ℂ}
    {W₂ : Matrix (L'' × R'') (L' × R') ℂ} (h₁ : W₁ ∈ starPasses P₀ P₁)
    (h₂ : W₂ ∈ starPasses P₁ P₂) :
    W₂ * W₁ ∈ starPasses P₀ P₂ := by
  have h₁' : ((1 : Matrix L' L' ℂ) ⊗ₖ P₁) * W₁ * ((1 : Matrix L L ℂ) ⊗ₖ P₀)
      = W₁ * ((1 : Matrix L L ℂ) ⊗ₖ P₀) := h₁
  have h₂' : ((1 : Matrix L'' L'' ℂ) ⊗ₖ P₂) * W₂ * ((1 : Matrix L' L' ℂ) ⊗ₖ P₁)
      = W₂ * ((1 : Matrix L' L' ℂ) ⊗ₖ P₁) := h₂
  change ((1 : Matrix L'' L'' ℂ) ⊗ₖ P₂) * (W₂ * W₁) * ((1 : Matrix L L ℂ) ⊗ₖ P₀)
      = W₂ * W₁ * ((1 : Matrix L L ℂ) ⊗ₖ P₀)
  calc ((1 : Matrix L'' L'' ℂ) ⊗ₖ P₂) * (W₂ * W₁) * ((1 : Matrix L L ℂ) ⊗ₖ P₀)
      = ((1 : Matrix L'' L'' ℂ) ⊗ₖ P₂) * W₂ *
          (((1 : Matrix L' L' ℂ) ⊗ₖ P₁) * W₁ * ((1 : Matrix L L ℂ) ⊗ₖ P₀)) := by
        rw [h₁']; simp only [Matrix.mul_assoc]
    _ = ((1 : Matrix L'' L'' ℂ) ⊗ₖ P₂) * W₂ * ((1 : Matrix L' L' ℂ) ⊗ₖ P₁) *
          (W₁ * ((1 : Matrix L L ℂ) ⊗ₖ P₀)) := by simp only [Matrix.mul_assoc]
    _ = W₂ * W₁ * ((1 : Matrix L L ℂ) ⊗ₖ P₀) := by
        rw [h₂', Matrix.mul_assoc, ← Matrix.mul_assoc ((1 : Matrix L' L' ℂ) ⊗ₖ P₁), h₁',
          Matrix.mul_assoc]

end Defs

section Blocks

variable {L₁ L₁' R₁ R₁' L₂ L₂' R₂ R₂' : Type*}

/-- Regrouping the factors of a Kronecker product of two Kronecker products: along the
reindexing `(L₁ × R₁) × (L₂ × R₂) ≃ (L₁ × L₂) × (R₁ × R₂)` on both sides, `(A ⊗ B) ⊗ (C ⊗ D)`
becomes `(A ⊗ C) ⊗ (B ⊗ D)`. -/
theorem Matrix.reindex_prodProdProdComm_kronecker_kronecker (A : Matrix L₁' L₁ ℂ)
    (B : Matrix R₁' R₁ ℂ) (C : Matrix L₂' L₂ ℂ) (D : Matrix R₂' R₂ ℂ) :
    reindex (Equiv.prodProdProdComm L₁' R₁' L₂' R₂') (Equiv.prodProdProdComm L₁ R₁ L₂ R₂)
        ((A ⊗ₖ B) ⊗ₖ (C ⊗ₖ D)) = (A ⊗ₖ C) ⊗ₖ (B ⊗ₖ D) := by
  ext ⟨⟨i₁, i₂⟩, j₁, j₂⟩ ⟨⟨k₁, k₂⟩, l₁, l₂⟩
  simp only [reindex_apply, submatrix_apply, kroneckerMap_apply]
  simp [Equiv.prodProdProdComm]
  ring

variable [Fintype L₁] [DecidableEq L₁] [Fintype R₁] [Fintype L₂] [DecidableEq L₂] [Fintype R₂]

/-- Two blocks side by side: if `W₁` is correct for `G₁` on inputs filtered by `P₁` and `W₂` is
correct for `G₂` on inputs filtered by `P₂`, then `W₁ ⊗ W₂`, regrouped along
`(L₁ × R₁) × (L₂ × R₂) ≃ (L₁ × L₂) × (R₁ × R₂)`, is correct for `G₁ ⊗ G₂` on inputs filtered by
`P₁ ⊗ P₂`. -/
theorem kronecker_mem_starCorrect {P₁ : Matrix R₁ R₁ ℂ} {P₂ : Matrix R₂ R₂ ℂ}
    {G₁ : Matrix L₁' L₁ ℂ} {G₂ : Matrix L₂' L₂ ℂ} {W₁ : Matrix (L₁' × R₁') (L₁ × R₁) ℂ}
    {W₂ : Matrix (L₂' × R₂') (L₂ × R₂) ℂ} (h₁ : W₁ ∈ starCorrect P₁ G₁)
    (h₂ : W₂ ∈ starCorrect P₂ G₂) :
    reindex (Equiv.prodProdProdComm L₁' R₁' L₂' R₂') (Equiv.prodProdProdComm L₁ R₁ L₂ R₂)
        (W₁ ⊗ₖ W₂) ∈ starCorrect (P₁ ⊗ₖ P₂) (G₁ ⊗ₖ G₂) := by
  obtain ⟨A₁, hA₁⟩ := h₁
  obtain ⟨A₂, hA₂⟩ := h₂
  refine ⟨A₁ ⊗ₖ A₂, ?_⟩
  have h1 : (1 : Matrix (L₁ × L₂) (L₁ × L₂) ℂ) ⊗ₖ (P₁ ⊗ₖ P₂)
      = reindex (Equiv.prodProdProdComm L₁ R₁ L₂ R₂) (Equiv.prodProdProdComm L₁ R₁ L₂ R₂)
        (((1 : Matrix L₁ L₁ ℂ) ⊗ₖ P₁) ⊗ₖ ((1 : Matrix L₂ L₂ ℂ) ⊗ₖ P₂)) := by
    rw [Matrix.reindex_prodProdProdComm_kronecker_kronecker, one_kronecker_one]
  rw [h1, reindex_apply, reindex_apply, submatrix_mul_equiv, ← reindex_apply,
    ← mul_kronecker_mul, hA₁, hA₂, Matrix.reindex_prodProdProdComm_kronecker_kronecker]

end Blocks

section Vectors

variable [Fintype L] [Fintype R]

/-- A Kronecker product of matrices acts factorwise on a product vector. To move upstream to
QICLean (`Algebra/Kronecker/Vectors.lean`). -/
theorem Matrix.kronecker_mulVec_vecKronecker (G : Matrix L' L ℂ) (A : Matrix R' R ℂ)
    (ψ : L → ℂ) (a : R → ℂ) :
    (G ⊗ₖ A) *ᵥ vecKronecker ψ a = vecKronecker (G *ᵥ ψ) (A *ᵥ a) := by
  funext i
  simp only [vecKronecker, mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun r _ => ?_
  rw [kroneckerMap_apply]
  ring

/-- A correct operator maps a product vector whose rest passes the filter to a product vector
whose logical factor is the image under `G` of the logical factor of the input; the rest factor
of the output does not depend on the logical input. -/
theorem exists_mulVec_prod_of_mem_starCorrect [DecidableEq L] {P : Matrix R R ℂ}
    {G : Matrix L' L ℂ} {W : Matrix (L' × R') (L × R) ℂ} (hW : W ∈ starCorrect P G)
    {a : R → ℂ} (ha : P *ᵥ a = a) :
    ∃ a' : R' → ℂ, ∀ ψ : L → ℂ,
      W *ᵥ vecKronecker ψ a = vecKronecker (G *ᵥ ψ) a' := by
  obtain ⟨A, hA⟩ := hW
  refine ⟨A *ᵥ a, fun ψ => ?_⟩
  have h1 : vecKronecker ψ a = ((1 : Matrix L L ℂ) ⊗ₖ P) *ᵥ vecKronecker ψ a := by
    rw [Matrix.kronecker_mulVec_vecKronecker, one_mulVec, ha]
  rw [h1, mulVec_mulVec, hA, Matrix.kronecker_mulVec_vecKronecker]

/-- The statistics of the logical factor of a product vector: summing the squared moduli over
the rest gives the squared modulus of the logical amplitude times the squared norm of the rest
(the last step of Gottesman, Theorem 14.2, p. 253). -/
theorem sum_normSq_mul (u : L' → ℂ) (a' : R → ℂ) (x : L') :
    ∑ r, Complex.normSq (u x * a' r) = Complex.normSq (u x) * ∑ r, Complex.normSq (a' r) := by
  simp_rw [Complex.normSq_mul, Finset.mul_sum]

end Vectors
