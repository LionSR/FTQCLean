/-
Copyright (c) 2026 Sirui Lu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sirui Lu
-/
import FTQCLean.Binary.F2
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# Operators on small qubit registers

Names for the matrix types of operators on qubit registers, the operator `|ψ⟩⟨x|` on one qubit
(`Matrix.ketbra`), and the Kronecker product `Matrix.copyKron` of matrices over copies of a
register.
-/

/-- Operators on a register of qubits indexed by `ι`, in the computational basis. -/
abbrev QubitOp (ι : Type*) := Matrix (ι → F2) (ι → F2) ℂ

/-- Operators on a register of qubits indexed by `ι`, with basis labels in `Fin 2`. -/
abbrev FinTwoOp (ι : Type*) := Matrix (ι → Fin 2) (ι → Fin 2) ℂ

/-- One-qubit operators. -/
abbrev QubitMat := Matrix (ZMod 2) (ZMod 2) ℂ

/-- Two-qubit operators, with the basis labels in `Fin 2 × Fin 2`. -/
abbrev TwoQubitMat := Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ

namespace Matrix

/-- The operator `|ψ⟩⟨x|` on a qubit. -/
def ketbra (ψ : F2 → ℂ) (x : F2) : Matrix F2 F2 ℂ :=
  Matrix.of fun y y' => if y' = x then ψ y else 0

section CopyKron

open Finset

variable {O Z Z' : Type*} [Fintype O]

/-- **The Kronecker product over copies**: the matrix `K o` on the copy `o` of the qubit register
`Z`, for every `o`, on the register `O × Z`. -/
def copyKron (K : O → Matrix (Z → F2) (Z' → F2) ℂ) : Matrix (O × Z → F2) (O × Z' → F2) ℂ :=
  Matrix.of fun a x => ∏ o, K o (fun z => a (o, z)) (fun z => x (o, z))

theorem copyKron_mul {Z'' : Type*} [DecidableEq O] [Fintype Z'] [DecidableEq Z']
    (K : O → Matrix (Z → F2) (Z' → F2) ℂ) (L : O → Matrix (Z' → F2) (Z'' → F2) ℂ) :
    copyKron K * copyKron L = copyKron fun o => K o * L o := by
  ext a y
  simp only [copyKron, Matrix.mul_apply, of_apply, ← prod_mul_distrib, Fintype.prod_sum]
  exact Fintype.sum_equiv (Equiv.curry O Z' F2) _ _ fun _ => rfl

theorem copyKron_one [Fintype Z] :
    copyKron (fun _ : O => (1 : Matrix (Z → F2) (Z → F2) ℂ)) = 1 := by
  classical
  ext a x
  simp only [copyKron, of_apply, Matrix.one_apply, prod_boole, mem_univ, true_implies]
  refine if_congr ⟨fun h => funext fun p => ?_, fun h o => by rw [h]⟩ rfl rfl
  exact congrFun (h p.1) p.2

theorem conjTranspose_copyKron (K : O → Matrix (Z → F2) (Z' → F2) ℂ) :
    (copyKron K)ᴴ = copyKron fun o => (K o)ᴴ := by
  ext a x
  simp [copyKron, star_prod]

theorem copyKron_smul (c : O → ℂ) (K : O → Matrix (Z → F2) (Z' → F2) ℂ) :
    (copyKron fun o => c o • K o) = (∏ o, c o) • copyKron K := by
  ext q x
  simp only [copyKron, of_apply, Matrix.smul_apply, smul_eq_mul, prod_mul_distrib]

end CopyKron

end Matrix
