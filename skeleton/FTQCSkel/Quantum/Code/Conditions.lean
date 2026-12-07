/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.Quantum.Code.Basic
import FTQCSkel.ForMathlib.Matrix.EuclideanBridge
import FTQCSkel.ForMathlib.LinearAlgebra.ScalarOfForallSmul
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Equivalent forms of the detection and correction conditions

The detectable operators of a code and the error-correction conditions have several
equivalent descriptions, each convenient for a different use: through the orthogonal projector
onto the code, through an isometry whose range is the code, through an orthonormal basis of
the code, and through expectation values in single codewords. This file states them.

Source: Gottesman, Section 2.5: Definition 2.6 and Theorem 2.9 (p. 38), Theorem 2.7 (p. 36,
the matrix `C`), Proposition 2.11 (pp. 39-40).

## Main statements

* `QCode.mem_detectable_iff_projMatrix`: `E` is detectable exactly when `Π E Π = c Π`.
* `QCode.mem_detectable_iff_forall_projMatrix_mulVec`: the first part of Theorem 2.9: the
  condition of Definition 2.6, with a constant that may depend on the codeword, is equivalent
  to detectability.
* `QCode.mem_detectable_range_iff`: `E` is detectable by the range of an isometry `U` exactly
  when `Uᴴ E U` is a scalar matrix.
* `QCode.mem_detectable_iff_of_orthonormal`: detectability tested on an orthonormal basis.
* `QCode.corrects_iff_diag`, `QCode.corrects_iff_conjTranspose_mul_self`,
  `QCode.corrects_iff_self_diag`, `QCode.corrects_iff_of_orthonormal`: the four variants of
  Proposition 2.11.
* `QCode.Corrects.exists_posSemidef`: the matrix `C` of the conditions can be taken positive
  semidefinite.
-/

open Matrix
open scoped ComplexOrder

namespace QCode

variable {m n k : Type*} [Fintype n]

section Projector

variable [DecidableEq n]

-- SKEL unit=quantum.conditions size=S route=compare sesquilinear forms
--   (`Matrix.ext_of_star_dotProduct_mulVec`), moving `Π` across with
--   `Submodule.star_dotProduct_projMatrix_mulVec` and `Submodule.projMatrix_mulVec_mem`
/-- An operator `E` is detectable by the code `Q` exactly when `Π E Π = c Π` for a scalar `c`,
where `Π` is the orthogonal projector onto `Q`
(Gottesman, Theorem 2.9, p. 38, in projector form). -/
theorem mem_detectable_iff_projMatrix {Q : QCode n} {E : Matrix n n ℂ} :
    E ∈ detectable Q ↔ ∃ c : ℂ, Q.projMatrix * E * Q.projMatrix = c • Q.projMatrix := by
  sorry

-- SKEL unit=quantum.conditions size=M route=forward from `mem_detectable_iff_projMatrix`;
--   backward: `Π E` restricts to an endomorphism of `Q` with every vector an eigenvector, so it
--   is a scalar on `Q` by `LinearMap.exists_eq_smul_id_of_forall_exists_smul`
/-- The first part of Theorem 2.9 (Gottesman, Definition 2.6 and Theorem 2.9, p. 38): the
code `Q` is an error-detecting code for `E` in the sense of Definition 2.6, that is,
`Π E ψ = c(E, ψ) ψ` for every codeword `ψ` with a constant that is allowed to depend on `ψ`,
exactly when `E` is detectable, that is, `⟨ψ, E φ⟩ = c(E) ⟨ψ, φ⟩` with one constant. -/
theorem mem_detectable_iff_forall_projMatrix_mulVec {Q : QCode n} {E : Matrix n n ℂ} :
    E ∈ detectable Q ↔ ∀ ψ ∈ Q, ∃ c : ℂ, (Q.projMatrix * E) *ᵥ ψ = c • ψ := by
  sorry

end Projector

section Isometry

variable [Fintype k] [DecidableEq k]

/-- An operator `E` is detectable by the range of an isometry `U` exactly when `Uᴴ E U` is a
scalar matrix. -/
theorem mem_detectable_range_iff {U : Matrix n k ℂ} (hU : Uᴴ * U = 1) {E : Matrix n n ℂ} :
    E ∈ detectable (LinearMap.range U.mulVecLin) ↔ ∃ c : ℂ, Uᴴ * E * U = c • 1 := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, ext_of_star_dotProduct_mulVec fun ψ φ ↦ ?_⟩
    have h := hc (U *ᵥ ψ) ⟨ψ, rfl⟩ (U *ᵥ φ) ⟨φ, rfl⟩
    rw [star_dotProduct_conjTranspose_mul_mul_mulVec, h, smul_mulVec, one_mulVec,
      dotProduct_smul, smul_eq_mul, star_mulVec_dotProduct_mulVec_of_isometry hU]
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    rintro _ ⟨ψ, rfl⟩ _ ⟨φ, rfl⟩
    have h := star_dotProduct_conjTranspose_mul_mul_mulVec U U E ψ φ
    rw [hc, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul] at h
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, ← h,
      star_mulVec_dotProduct_mulVec_of_isometry hU]

/-- The error-correction conditions for the range of an isometry `U`: `Uᴴ Eᴴ F U` is a scalar
matrix for all pairs of errors. -/
theorem corrects_range_iff [Fintype m] {U : Matrix n k ℂ} (hU : Uᴴ * U = 1)
    {𝓔 : Set (Matrix m n ℂ)} :
    Corrects (LinearMap.range U.mulVecLin) 𝓔 ↔
      ∀ E ∈ 𝓔, ∀ F ∈ 𝓔, ∃ c : ℂ, Uᴴ * (Eᴴ * F) * U = c • 1 := by
  simp only [Corrects, mem_detectable_range_iff hU]

end Isometry

section Orthonormal

variable {κ : Type*}

-- SKEL unit=quantum.conditions size=M route=forward by specialization; backward by span
--   induction in both arguments, both sides being sesquilinear
/-- Detectability can be tested on an orthonormal basis of the code: `E` is detectable exactly
when `⟨b i, E (b j)⟩ = c δ_{ij}` for a scalar `c`. -/
theorem mem_detectable_iff_of_orthonormal [DecidableEq κ] {Q : QCode n} {b : κ → n → ℂ}
    (hb : ∀ i j, star (b i) ⬝ᵥ b j = if i = j then 1 else 0)
    (hQ : Submodule.span ℂ (Set.range b) = Q) {E : Matrix n n ℂ} :
    E ∈ detectable Q ↔
      ∃ c : ℂ, ∀ i j, star (b i) ⬝ᵥ (E *ᵥ b j) = if i = j then c else 0 := by
  sorry

end Orthonormal

section Variants

variable [Fintype m]

/-- First variant of the error-correction conditions (Gottesman, Proposition 2.11, item 1,
p. 39): it suffices to test single codewords, `⟨E ψ, F ψ⟩ = C(E, F) ⟨ψ, ψ⟩`.

**Book ambiguity:** the book writes `⟨ψ|Eᴴ F|ψ⟩ = C` for "all codewords `ψ`", which requires
the codewords to be normalized; here the factor `⟨ψ, ψ⟩` is written out. -/
theorem corrects_iff_diag {Q : QCode n} {𝓔 : Set (Matrix m n ℂ)} :
    Corrects Q 𝓔 ↔ ∀ E ∈ 𝓔, ∀ F ∈ 𝓔, ∃ C : ℂ, ∀ ψ ∈ Q,
      star (E *ᵥ ψ) ⬝ᵥ (F *ᵥ ψ) = C * (star ψ ⬝ᵥ ψ) := by
  simp only [Corrects, mem_detectable_iff_diag, star_mulVec_dotProduct_mulVec]

-- SKEL unit=quantum.conditions size=M route=backward: write `Eᴴ F` as a combination of
--   `(E + F)ᴴ (E + F)`, `(E + i F)ᴴ (E + i F)`, `Eᴴ E`, `Fᴴ F`, all in the subspace
--   `detectable Q`
/-- Second variant (Gottesman, Proposition 2.11, item 2, p. 39): for a subspace `𝓔` of errors
it suffices that `Eᴴ E` is detectable for every `E` in `𝓔`. -/
theorem corrects_iff_conjTranspose_mul_self {Q : QCode n}
    {𝓔 : Submodule ℂ (Matrix m n ℂ)} :
    Corrects Q (𝓔 : Set (Matrix m n ℂ)) ↔ ∀ E ∈ 𝓔, Eᴴ * E ∈ detectable Q := by
  sorry

/-- Third variant (Gottesman, Proposition 2.11, item 3, p. 40): for a subspace `𝓔` of errors
it suffices that the squared length of `E ψ` is a multiple `C(E)` of the squared length of
`ψ` for every codeword `ψ` and every `E` in `𝓔`.

**Book ambiguity:** as in item 1, the book's formula presupposes normalized codewords. -/
theorem corrects_iff_self_diag {Q : QCode n} {𝓔 : Submodule ℂ (Matrix m n ℂ)} :
    Corrects Q (𝓔 : Set (Matrix m n ℂ)) ↔ ∀ E ∈ 𝓔, ∃ C : ℂ, ∀ ψ ∈ Q,
      star (E *ᵥ ψ) ⬝ᵥ (E *ᵥ ψ) = C * (star ψ ⬝ᵥ ψ) := by
  simp only [corrects_iff_conjTranspose_mul_self, mem_detectable_iff_diag,
    star_mulVec_dotProduct_mulVec]

/-- Fourth variant (Gottesman, Proposition 2.11, item 4, p. 40): for an orthonormal basis
`b` of the code, the conditions say `⟨E (b i), F (b j)⟩ = C(E, F) δ_{ij}`.

**Book erratum:** the book states this for an arbitrary basis of the code space. That is
false: for the code `Q = ℂ²` (one qubit, no redundancy), the error set `{1}` and the basis
`|0⟩, |+⟩`, the conditions hold but `⟨0|+⟩ ≠ 0`. The basis must be orthonormal, as here. -/
theorem corrects_iff_of_orthonormal {κ : Type*} [DecidableEq κ] {Q : QCode n}
    {b : κ → n → ℂ} (hb : ∀ i j, star (b i) ⬝ᵥ b j = if i = j then 1 else 0)
    (hQ : Submodule.span ℂ (Set.range b) = Q) {𝓔 : Set (Matrix m n ℂ)} :
    Corrects Q 𝓔 ↔ ∀ E ∈ 𝓔, ∀ F ∈ 𝓔, ∃ C : ℂ, ∀ i j,
      star (E *ᵥ b i) ⬝ᵥ (F *ᵥ b j) = if i = j then C else 0 := by
  simp only [Corrects, mem_detectable_iff_of_orthonormal hb hQ, star_mulVec_dotProduct_mulVec]

end Variants

section Gram

variable [Fintype m]

-- SKEL unit=quantum.conditions size=M route=if `Q = ⊥` take `C = 0`; otherwise fix a codeword
--   `ψ` of length one, let `C a b = ⟨E a ψ, E b ψ⟩`, a Gram matrix
--   (`Matrix.posSemidef_conjTranspose_mul_self`), and use `corrects_iff_forall_exists`
/-- The constants of the error-correction conditions for a finite family of errors form a
positive semidefinite matrix: if `Q` corrects the errors `E a` then there is a positive
semidefinite `C` with `⟨E a ψ, E b φ⟩ = C a b ⟨ψ, φ⟩` on `Q`
(Gottesman, proof of Theorem 2.7, p. 36: the matrix `C` is Hermitian). When `Q ≠ 0` the
matrix `C` is unique. -/
theorem Corrects.exists_posSemidef {κ : Type*} [Finite κ] {Q : QCode n}
    {E : κ → Matrix m n ℂ} (h : Corrects Q (Set.range E)) :
    ∃ C : Matrix κ κ ℂ, C.PosSemidef ∧ ∀ a b, ∀ ψ ∈ Q, ∀ φ ∈ Q,
      star (E a *ᵥ ψ) ⬝ᵥ (E b *ᵥ φ) = C a b * (star ψ ⬝ᵥ φ) := by
  sorry

end Gram

end QCode
