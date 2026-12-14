/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.RecordedKraus

/-!
# Rectangular circuit isometries and local completeness

Working with matrices on the actual finite input and output types
lets a blank birth be rectangular. An addressed square operation
preserves the effects of local Kraus alternatives under a unital
adjoint-preserving placement. Neither fact requires postselection.
-/

open Matrix Finset
open scoped Matrix Kronecker

namespace FTQCLean.CircuitGram

variable {A B C S X Y : Type}

theorem gram_mul [Fintype B] [Fintype C]
    (M : Matrix C B ℂ) (V : Matrix B A ℂ) :
    (M * V)ᴴ * (M * V) = Vᴴ * (Mᴴ * M) * V := by
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem isometry_mul [Fintype B] [Fintype C] [DecidableEq B] [DecidableEq A]
    {M : Matrix C B ℂ} {V : Matrix B A ℂ}
    (hM : Mᴴ * M = 1) (hV : Vᴴ * V = 1) :
    (M * V)ᴴ * (M * V) = 1 := by
  rw [gram_mul, hM, Matrix.mul_one, hV]

/-- Row reindexing does not change the Gram matrix. This applies to
permutations between distinct subsystem layouts as well. -/
theorem gram_reindex_rows [Fintype B] [Fintype Y] (V : Matrix B A ℂ) (e : Y ≃ B) :
    (V.submatrix e id)ᴴ * V.submatrix e id = Vᴴ * V := by
  rw [Matrix.conjTranspose_submatrix]
  exact Matrix.submatrix_mul_equiv _ _ (Equiv.refl A) e (Equiv.refl A)

theorem isometry_reindex [Fintype B] [Fintype Y] [DecidableEq A] [DecidableEq X]
    {V : Matrix B A ℂ} (e : Y ≃ B) (f : X ≃ A) (hV : Vᴴ * V = 1) :
    (V.submatrix e f)ᴴ * V.submatrix e f = 1 := by
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv _ _ f e f, hV,
    Matrix.submatrix_one_equiv]

theorem gram_tensorIdentity [Fintype B] [Fintype S] [DecidableEq S] (M : Matrix B A ℂ) :
    (M ⊗ₖ (1 : Matrix S S ℂ))ᴴ * (M ⊗ₖ (1 : Matrix S S ℂ)) =
      (Mᴴ * M) ⊗ₖ (1 : Matrix S S ℂ) := by
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul]

theorem isometry_tensor [Fintype B] [Fintype Y] [DecidableEq A] [DecidableEq X]
    {U : Matrix B A ℂ} {V : Matrix Y X ℂ} (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) :
    (U ⊗ₖ V)ᴴ * (U ⊗ₖ V) = 1 := by
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    hU, hV, Matrix.one_kronecker_one]

/-- Discharging a square completeness proof after a physical embedding
of locations. Star preservation is explicit; mere linear embedding does
not transport quantum normalization. -/
noncomputable def placeFamily [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (φ : Matrix A A ℂ →+* Matrix B B ℂ) (K : KrausFamily A A) : KrausFamily B B :=
  ⟨K.Index, fun a => φ (K.op a)⟩

theorem placeFamily_effect [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (φ : Matrix A A ℂ →+* Matrix B B ℂ)
    (hstar : ∀ M, φ Mᴴ = (φ M)ᴴ) (K : KrausFamily A A) :
    (placeFamily φ K).effect = φ K.effect := by
  unfold KrausFamily.effect
  rw [map_sum]
  exact sum_congr rfl fun a _ => by
    change (φ (K.op a))ᴴ * φ (K.op a) = _
    rw [map_mul, hstar]

theorem placeFamily_isTP [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (φ : Matrix A A ℂ →+* Matrix B B ℂ)
    (hstar : ∀ M, φ Mᴴ = (φ M)ᴴ) {K : KrausFamily A A} (hK : K.IsTP) :
    (placeFamily φ K).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one, placeFamily_effect φ hstar,
    KrausFamily.isTP_iff_effect_eq_one.mp hK, map_one]

/-- Attach a deterministic isometric prefix before a Kraus family,
keeping its original alternative index. -/
noncomputable abbrev afterMatrix [Fintype B] (K : KrausFamily B C) (A₀ : Matrix B A ℂ) :
    KrausFamily A C :=
  ⟨K.Index, fun j => K.op j * A₀⟩

theorem afterMatrix_effect [Fintype B] [Fintype C]
    (K : KrausFamily B C) (A₀ : Matrix B A ℂ) :
    (afterMatrix K A₀).effect = A₀ᴴ * K.effect * A₀ := by
  simp only [KrausFamily.effect, gram_mul, Matrix.mul_sum, Matrix.sum_mul]

theorem afterMatrix_isTP [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B]
    {K : KrausFamily B C} {A₀ : Matrix B A ℂ} (hK : K.IsTP) (hA : A₀ᴴ * A₀ = 1) :
    (afterMatrix K A₀).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one, afterMatrix_effect,
    KrausFamily.isTP_iff_effect_eq_one.mp hK, Matrix.mul_one, hA]

end FTQCLean.CircuitGram
