/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import QICLean.Algebra.Unitary.MatrixUnitaryBetween
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# A held register across an allocation boundary

The other tensor factor can grow, including by a clean basis
embedding. The held register keeps the same basis on both sides.
The identities are rectangular matrix equalities and therefore retain
each unnormalized joint amplitude.
-/

open Matrix
open scoped Kronecker

namespace FTQCLean.HeldRegister

variable {A B C S : Type}

theorem basisInclusion_prodMap [DecidableEq B] [DecidableEq S] (e : A ↪ B) :
    Matrix.basisInclusion (e.prodMap (Function.Embedding.refl S)) =
      Matrix.basisInclusion e ⊗ₖ (1 : Matrix S S ℂ) := by
  ext ⟨b, s⟩ ⟨a, t⟩
  change (if (b, s) = (e a, t) then 1 else 0) = _
  rw [Matrix.kronecker_apply, Matrix.one_apply]
  change _ = (if b = e a then 1 else 0) * (if s = t then 1 else 0)
  by_cases h : b = e a <;> simp [h]

/-- The held operator commutes across any rectangular stage on the
other register, independently of the local input on that register. -/
theorem commute_stage [Fintype A] [Fintype B] [Fintype S] [DecidableEq A] [DecidableEq B]
    [DecidableEq S] (M : Matrix B A ℂ) (K : Matrix S S ℂ) :
    ((1 : Matrix B B ℂ) ⊗ₖ K) * (M ⊗ₖ (1 : Matrix S S ℂ)) =
      (M ⊗ₖ (1 : Matrix S S ℂ)) * ((1 : Matrix A A ℂ) ⊗ₖ K) := by
  simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

/-- A held fault between two compatible stages has exactly the same
output matrix as one at the end of their composition. -/
theorem idle_at_cut [Fintype B] [Fintype S] [DecidableEq B] [DecidableEq S]
    (before : Matrix B A ℂ) (after : Matrix C B ℂ) (K : Matrix S S ℂ) :
    (after ⊗ₖ (1 : Matrix S S ℂ)) * ((1 : Matrix B B ℂ) ⊗ₖ K) *
      (before ⊗ₖ (1 : Matrix S S ℂ)) = (after * before) ⊗ₖ K := by
  simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

end FTQCLean.HeldRegister
