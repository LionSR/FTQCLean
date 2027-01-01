/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Capacity.IdentityBranch

/-!
# Reversing a filter on orthogonal inputs

On orthogonal columns of lengths at least s, a contraction can undo
the filter up to a common amplitude s. The output dimension may differ
from the input dimension.
-/

open scoped MatrixOrder ComplexOrder

namespace Matrix

variable {m k : Type*} [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq k]

/-- Rectangular contraction criterion, by completing a square. -/
theorem conjTranspose_mul_le_one_of_mul_conjTranspose_le_one {D : Matrix k m ℂ}
    (h : D * Dᴴ ≤ 1) : Dᴴ * D ≤ 1 := by
  have hp := (posSemidef_conjTranspose_mul_self (1 - Dᴴ * D)).add
    ((le_iff.mp h).conjTranspose_mul_mul_same D)
  rw [le_iff]
  convert hp using 1
  simp only [conjTranspose_sub, conjTranspose_one, conjTranspose_mul, conjTranspose_conjTranspose,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  abel

/-- A scaled left inverse whose effect is bounded by identity. -/
theorem exists_diagonal_filter {G : Matrix m k ℂ} {w : k → ℝ}
    (hG : Gᴴ * G = diagonal (fun i => (w i : ℂ))) {s : ℝ} (hs : 0 < s)
    (hw : ∀ i, s ^ 2 ≤ w i) :
    ∃ D : Matrix k m ℂ, Dᴴ * D ≤ 1 ∧ D * G = (s : ℂ) • (1 : Matrix k k ℂ) := by
  let f : k → ℂ := fun i => (s : ℂ) / (w i : ℂ)
  have hp (i : k) : 0 < w i := (sq_pos_of_pos hs).trans_le (hw i)
  let D := diagonal f * Gᴴ
  have he : D * G = (s : ℂ) • (1 : Matrix k k ℂ) := by
    rw [show D = diagonal f * Gᴴ from rfl, Matrix.mul_assoc, hG, diagonal_mul_diagonal,
      ← diagonal_one, ← diagonal_smul]
    congr 1
    ext i
    simp [f, div_mul_cancel₀ _ (by exact_mod_cast (hp i).ne' : (w i : ℂ) ≠ 0)]
  refine ⟨D, conjTranspose_mul_le_one_of_mul_conjTranspose_le_one ?_, he⟩
  have hD : Dᴴ = G * diagonal f := by
    rw [show D = diagonal f * Gᴴ from rfl, conjTranspose_mul, conjTranspose_conjTranspose]
    congr 1
    ext i j
    by_cases h : i = j <;> simp [h, f, Ne.symm]
  rw [hD, ← Matrix.mul_assoc, he, Matrix.smul_mul, Matrix.one_mul, le_iff,
    ← diagonal_one, ← diagonal_smul, diagonal_sub]
  apply PosSemidef.diagonal
  intro i
  change 0 ≤ (1 : ℂ) - (s : ℂ) * f i
  rw [sub_nonneg, show (s : ℂ) * f i = ((s ^ 2 / w i : ℝ) : ℂ) by
    unfold f; push_cast; rw [sq, mul_div_assoc]]
  exact_mod_cast (div_le_one (hp i)).mpr (hw i)

end Matrix
