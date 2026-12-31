/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# The named matrices of one qubit

The Pauli matrices `Matrix.pauliX`, `Matrix.pauliY` and `Matrix.pauliZ` on the basis type
`ZMod 2`, which is `Fin 2` by definition, their forms `FinTwo.pauliX`,
`FinTwo.pauliY` and `FinTwo.pauliZ` as matrices on `Fin 2`, and the diagonal
matrix `Matrix.diagPhase x = diag(1, x)`; the phase gate `S` is `Matrix.diagPhase Complex.I`.
-/

namespace Matrix

/-- The Pauli matrix `X` of one qubit: the bit flip. -/
def pauliX : Matrix (ZMod 2) (ZMod 2) ℂ :=
  Matrix.of fun a b ↦ if a = b + 1 then 1 else 0

/-- The Pauli matrix `Z` of one qubit: the phase flip. -/
def pauliZ : Matrix (ZMod 2) (ZMod 2) ℂ :=
  Matrix.diagonal fun a ↦ if a = 0 then 1 else -1

/-- The Pauli matrix `Y = i X Z` of one qubit. -/
def pauliY : Matrix (ZMod 2) (ZMod 2) ℂ :=
  Complex.I • (pauliX * pauliZ)

end Matrix

open scoped Matrix

namespace FinTwo

/-- `Matrix.pauliX` as a matrix on `Fin 2`. -/
abbrev pauliX : Matrix (Fin 2) (Fin 2) ℂ := Matrix.pauliX

/-- `Matrix.pauliY` as a matrix on `Fin 2`. -/
abbrev pauliY : Matrix (Fin 2) (Fin 2) ℂ := Matrix.pauliY

/-- `Matrix.pauliZ` as a matrix on `Fin 2`. -/
abbrev pauliZ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.pauliZ

theorem pauliX_eq : pauliX = !![0, 1; 1, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem pauliZ_eq : pauliZ = !![1, 0; 0, -1] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem pauliY_eq : pauliY = !![0, -Complex.I; Complex.I, 0] := by
  change Complex.I • (pauliX * pauliZ) = _
  rw [pauliX_eq, pauliZ_eq, Matrix.mul_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem pauliX_mul_self : pauliX * pauliX = 1 := by
  rw [pauliX_eq]
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem pauliY_mul_self : pauliY * pauliY = 1 := by
  rw [pauliY_eq]
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem pauliZ_mul_self : pauliZ * pauliZ = 1 := by
  rw [pauliZ_eq]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The Pauli matrix `X` is unitary. -/
theorem pauliX_conjTranspose_mul_self : pauliXᴴ * pauliX = 1 := by
  have h : pauliXᴴ = pauliX := by
    rw [pauliX_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [h, pauliX_mul_self]

/-- The Pauli matrix `Y` is unitary. -/
theorem pauliY_conjTranspose_mul_self : pauliYᴴ * pauliY = 1 := by
  have h : pauliYᴴ = pauliY := by
    rw [pauliY_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [h, pauliY_mul_self]

/-- The Pauli matrix `Z` is unitary. -/
theorem pauliZ_conjTranspose_mul_self : pauliZᴴ * pauliZ = 1 := by
  have h : pauliZᴴ = pauliZ := by
    rw [pauliZ_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [h, pauliZ_mul_self]

end FinTwo

namespace Matrix

theorem pauliX_mul_self : pauliX * pauliX = 1 := FinTwo.pauliX_mul_self

theorem pauliY_mul_self : pauliY * pauliY = 1 := FinTwo.pauliY_mul_self

theorem pauliZ_mul_self : pauliZ * pauliZ = 1 := FinTwo.pauliZ_mul_self

/-- The Pauli matrix `X` is unitary. -/
theorem pauliX_conjTranspose_mul_self : pauliXᴴ * pauliX = 1 :=
  FinTwo.pauliX_conjTranspose_mul_self

/-- The Pauli matrix `Y` is unitary. -/
theorem pauliY_conjTranspose_mul_self : pauliYᴴ * pauliY = 1 :=
  FinTwo.pauliY_conjTranspose_mul_self

/-- The Pauli matrix `Z` is unitary. -/
theorem pauliZ_conjTranspose_mul_self : pauliZᴴ * pauliZ = 1 :=
  FinTwo.pauliZ_conjTranspose_mul_self

/-- The diagonal matrix `diag(1, x)` of one qubit. -/
def diagPhase (x : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, x]

end Matrix
