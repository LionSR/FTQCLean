/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Pauli.Lift
import FTQCLean.Pauli.Matrix.Qubit

/-!
# Intertwiners of the Pauli representation

A matrix `U` that satisfies `f(P) U = U P` for the generators `P = X j, Z j` satisfies it for every
Pauli operator, where `f` is a homomorphism of Pauli groups that fixes the phase `i`. This checks
the conjugation table of a gate, or of an encoder, on generators.
-/

namespace Pauli

variable {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]

/-- An intertwining relation `f(P) U = U P` with the Pauli matrices holds for all `P` if it holds
for the `X j` and the `Z j`. -/
theorem toMatrix_map_mul_of_generators (f : Pauli κ →* Pauli ι) (hf : f (scalar 1) = scalar 1)
    {U : Matrix (ι → F2) (κ → F2) ℂ}
    (hX : ∀ j, toMatrix (f (X j)) * U = U * toMatrix (X j))
    (hZ : ∀ j, toMatrix (f (Z j)) * U = U * toMatrix (Z j)) (P : Pauli κ) :
    toMatrix (f P) * U = U * toMatrix P := by
  have hP : P ∈ Subgroup.closure ({scalar 1} ∪ Set.range X ∪ Set.range Z : Set (Pauli κ)) := by
    rw [closure_generators]; trivial
  induction hP using Subgroup.closure_induction with
  | mem Q hQ =>
    rcases hQ with (rfl | ⟨j, rfl⟩) | ⟨j, rfl⟩
    · rw [hf, toMatrix_scalar, toMatrix_scalar, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one]
    · exact hX j
    · exact hZ j
  | one => simp
  | mul Q R _ _ hQ hR =>
    rw [map_mul, map_mul, map_mul, Matrix.mul_assoc, hR, ← Matrix.mul_assoc, hQ, Matrix.mul_assoc]
  | inv Q _ hQ =>
    calc toMatrix (f Q⁻¹) * U
        = toMatrix (f Q⁻¹) * (U * toMatrix Q) * toMatrix Q⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, ← map_mul, mul_inv_cancel, map_one,
            Matrix.mul_one]
      _ = U * toMatrix Q⁻¹ := by
          rw [← hQ, ← Matrix.mul_assoc, ← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one,
            Matrix.one_mul]

end Pauli
