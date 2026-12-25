/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Two counterexamples on the bases of GKP lattices

Conrad, Eisert and Arzani (arXiv:2109.14645v3) bring the symplectic Gram matrix of a GKP lattice to
the standard form `J₂ ⊗ D`, with `D` a positive integer diagonal matrix with non-increasing entries.

* §4 counts the codes of logical dimension `d` up to symplectic equivalence by the factorizations
  of `d`. The standard form of the source is not unique: `J₂ ⊗ diag(3, 2)` and `J₂ ⊗ diag(6, 1)`
  are Gram matrices of the same lattices, in different bases
  (`GKP.exists_unimodular_standardForm`). The form is unique if each entry of `D` divides the one
  before it.
* §3.1 completes `r` independent generators of a qubit stabilizer group, read as integer vectors,
  to a lattice basis by appending vectors `2 e_i` that are not yet in the lattice, and states that
  this stops after `2n - r` steps. For the four rows of `GKP.allButOne`, which are independent mod
  `2` and span `ℚ⁴`, no step should be needed, but `2 e_0` is not in their lattice
  (`GKP.two_single_not_mem_allButOne`).

See `docs/paper-gaps/conrad22_lattice_bases.tex`.
-/

namespace GKP

open Matrix

/-- The standard form `J₂ ⊗ D` of a symplectic Gram matrix on two modes. -/
def standardForm (D : Fin 2 → ℤ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ :=
  fromBlocks 0 (diagonal D) (-diagonal D) 0

/-- **The standard form is not unique**: a unimodular change of basis takes `J₂ ⊗ diag(3, 2)` to
`J₂ ⊗ diag(6, 1)`. So the two factorizations `3 · 2` and `6 · 1` of `d = 6` give the same class of
codes, against the count in arXiv:2109.14645v3, §4. -/
theorem exists_unimodular_standardForm :
    ∃ U : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ,
      U.det = 1 ∧ U * standardForm ![3, 2] * Uᵀ = standardForm ![6, 1] := by
  refine ⟨fromBlocks !![-2, -3; -1, -2] 0 0 !![-4, 3; 1, -1], ?_, by decide +kernel⟩
  rw [det_fromBlocks_zero₂₁, det_fin_two_of, det_fin_two_of]
  norm_num

/-- The rows `(0,1,1,1), (1,0,1,1), (1,1,0,1), (1,1,1,0)`: four commuting `Z`-type stabilizers. -/
def allButOne : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, 1, 1, 1; 1, 0, 1, 1; 1, 1, 0, 1; 1, 1, 1, 0]

/-- The determinant is `-3`, so the rows are independent over `ℚ` and mod `2`. -/
theorem det_allButOne : allButOne.det = -3 := by decide +kernel

/-- The vector `2 e_0` is not an integer combination of the rows, so the completion of
arXiv:2109.14645v3, §3.1, appends it although the rows are already `4` independent vectors in
dimension `4`. -/
theorem two_single_not_mem_allButOne (c : Fin 4 → ℤ) : c ᵥ* allButOne ≠ ![2, 0, 0, 0] := by
  intro h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  simp [allButOne, vecMul, dotProduct, Fin.sum_univ_four] at h0 h1 h2 h3
  omega

end GKP
