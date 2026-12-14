/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Conditions
/-!
# Encoders

A code is a subspace; an *encoder* of the code `Q` with logical basis type `k` is an isometry
from the logical space `k → ℂ` onto `Q`. The encoder is extra structure on the code: it fixes
which codeword encodes which logical state. Concatenation, encoding circuits and fault-tolerant
gadgets need it; the error-correcting properties of the code do not depend on it.

Source: Gottesman, Definition 2.1 (p. 31, the encoder `U`), Proposition 2.3 (p. 32) and the
discussion after it.

## Main definitions

* `Encoder Q k`: an isometry `(k → ℂ) → (n → ℂ)` with range the code `Q`.
* `Encoder.ofIsometry`: an isometry as an encoder of its range.

## Main statements

* `Encoder.finrank_eq`: the dimension of the code is the number of logical basis states.
* `Encoder.exists_unitary_eq_mul`: two encoders of the same code differ by a unitary on the
  logical space (the step of Proposition 2.3).
* `QCode.nonempty_encoder`: every code has an encoder.
* `Encoder.mem_detectable_iff`, `Encoder.corrects_iff`: the conditions in encoder form.
-/

open Matrix

/-- An encoder of the code `Q` with logical basis type `k`: a matrix `U` from the logical
space `k → ℂ` to the physical space `n → ℂ` that is an isometry, `Uᴴ U = 1`, and whose range
is `Q` (Gottesman, Definition 2.1, p. 31).

**Book ambiguity:** the book calls `U` a "partial isometry" and explains that it preserves
inner products; the meaning is an isometry, `Uᴴ U = 1`, not a partial isometry in the usual
sense. -/
structure Encoder {n : Type*} [Fintype n] (Q : QCode n) (k : Type*) [Fintype k]
    [DecidableEq k] where
  /-- The matrix of the encoder. -/
  toMatrix : Matrix n k ℂ
  /-- The encoder preserves inner products. -/
  isometry : toMatrixᴴ * toMatrix = 1
  /-- The encoder maps the logical space onto the code. -/
  range_eq : LinearMap.range toMatrix.mulVecLin = Q

namespace Encoder

variable {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k] {Q : QCode n}

/-- An isometry is an encoder of its range. -/
def ofIsometry (U : Matrix n k ℂ) (hU : Uᴴ * U = 1) : Encoder (LinearMap.range U.mulVecLin) k :=
  ⟨U, hU, rfl⟩

@[ext]
theorem ext {U V : Encoder Q k} (h : U.toMatrix = V.toMatrix) : U = V := by
  cases U; cases V; congr

/-- Encoded states are codewords. -/
theorem mulVec_mem (U : Encoder Q k) (ψ : k → ℂ) : U.toMatrix *ᵥ ψ ∈ Q := by
  have h : U.toMatrix *ᵥ ψ ∈ LinearMap.range U.toMatrix.mulVecLin := ⟨ψ, rfl⟩
  rwa [U.range_eq] at h

/-- Every codeword is the encoding of a logical state. -/
theorem exists_eq_mulVec (U : Encoder Q k) {φ : n → ℂ} (hφ : φ ∈ Q) :
    ∃ ψ : k → ℂ, U.toMatrix *ᵥ ψ = φ := by
  rw [← U.range_eq] at hφ
  exact hφ

/-- An encoder preserves inner products. -/
theorem star_mulVec_dotProduct_mulVec (U : Encoder Q k) (ψ φ : k → ℂ) :
    star (U.toMatrix *ᵥ ψ) ⬝ᵥ (U.toMatrix *ᵥ φ) = star ψ ⬝ᵥ φ :=
  Matrix.star_mulVec_dotProduct_mulVec_of_isometry U.isometry ψ φ

/-- The dimension of a code with an encoder is the number of logical basis states. -/
theorem finrank_eq (U : Encoder Q k) : Module.finrank ℂ Q = Fintype.card k := by
  rw [← Matrix.finrank_range_mulVecLin_of_isometry U.isometry, U.range_eq]

/-- The orthogonal projector onto the code is `U Uᴴ`. -/
theorem projMatrix_eq [DecidableEq n] (U : Encoder Q k) :
    Q.projMatrix = U.toMatrix * U.toMatrixᴴ :=
  Submodule.projMatrix_eq_mul_conjTranspose U.isometry U.range_eq

/-- An operator is detectable exactly when its compression `Uᴴ E U` to the logical space is a
scalar matrix. -/
theorem mem_detectable_iff (U : Encoder Q k) {E : Matrix n n ℂ} :
    E ∈ QCode.detectable Q ↔ ∃ c : ℂ, U.toMatrixᴴ * E * U.toMatrix = c • 1 := by
  rw [← QCode.mem_detectable_range_iff U.isometry, U.range_eq]

/-- The error-correction conditions in encoder form: `Uᴴ Eᴴ F U` is a scalar matrix for all
pairs of errors. -/
theorem corrects_iff {m : Type*} [Fintype m] (U : Encoder Q k) {𝓔 : Set (Matrix m n ℂ)} :
    QCode.Corrects Q 𝓔 ↔
      ∀ E ∈ 𝓔, ∀ F ∈ 𝓔, ∃ c : ℂ, U.toMatrixᴴ * (Eᴴ * F) * U.toMatrix = c • 1 := by
  rw [← QCode.corrects_range_iff U.isometry, U.range_eq]

/-- The orthogonal projector onto the code fixes the encoder: `Π U = U`. -/
theorem projMatrix_mul [DecidableEq n] (U : Encoder Q k) :
    Q.projMatrix * U.toMatrix = U.toMatrix := by
  refine Matrix.mulVecLin_injective (LinearMap.ext fun ψ ↦ ?_)
  rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, ← mulVec_mulVec,
    Q.projMatrix_mulVec_of_mem (U.mulVec_mem ψ)]

/-- Two encoders of the same code differ by a unitary on the logical space
(Gottesman, proof of Proposition 2.3, p. 32, equation (2.31)). -/
theorem exists_unitary_eq_mul (U V : Encoder Q k) :
    ∃ W : Matrix k k ℂ, Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧ V.toMatrix = U.toMatrix * W := by
  classical
  refine ⟨U.toMatrixᴴ * V.toMatrix, ?_, ?_, ?_⟩
  · rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc U.toMatrix, ← U.projMatrix_eq, V.projMatrix_mul, V.isometry]
  · rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc V.toMatrix, ← V.projMatrix_eq, U.projMatrix_mul, U.isometry]
  · rw [← Matrix.mul_assoc, ← U.projMatrix_eq, V.projMatrix_mul]

end Encoder

namespace QCode

variable {n : Type*} [Fintype n]

/-- Every code has an encoder, with logical basis type `Fin K` for `K` the dimension of the
code. -/
theorem nonempty_encoder (Q : QCode n) : Nonempty (Encoder Q (Fin (Module.finrank ℂ Q))) := by
  obtain ⟨V, hV, hQ⟩ := Submodule.exists_isometry_range_eq Q
  exact ⟨⟨V, hV, hQ⟩⟩

end QCode
