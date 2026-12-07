/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.Pauli.Matrix.Basic
import FTQCSkel.Pauli.Tensor
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Pauli matrices of several registers

The matrix of a tensor product of Pauli operators on two registers is the Kronecker product of
their matrices, once a configuration of the register `ι ⊕ κ` is identified with a pair of
configurations by `Equiv.sumArrowEquivProdArrow`. Relabelling the sites relabels the
configurations.

Source: Gottesman, Section 3.1 (Definition 3.2), Section 8.1.

## Main statements

* `GenPauli.toMatrix_tensor`: Kronecker product.
* `GenPauli.toMatrix_reindex`: relabelling.
-/

open Matrix Kronecker

namespace GenPauli

variable {ι κ K A : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [CommRing K]
  [Fintype K] [DecidableEq K] [AddCommGroup A] {φ : K →+ A}

-- SKEL unit=pauli.matrix size=M route=entrywise from `toMatrix_apply`; split sums over `ι ⊕ κ`
/-- The matrix of a tensor product of Pauli operators is the Kronecker product of their
matrices, with a configuration of `ι ⊕ κ` read as a pair of configurations. -/
theorem toMatrix_tensor (χ : AddChar A ℂ) (PQ : GenPauli ι φ × GenPauli κ φ) :
    toMatrix χ (tensor PQ) =
      Matrix.reindex (Equiv.sumArrowEquivProdArrow ι κ K).symm
        (Equiv.sumArrowEquivProdArrow ι κ K).symm (toMatrix χ PQ.1 ⊗ₖ toMatrix χ PQ.2) := by
  sorry

-- SKEL unit=pauli.matrix size=S route=entrywise from `toMatrix_apply`; reindex the dot product
/-- Relabelling the sites of a Pauli operator relabels the configurations of its matrix. -/
theorem toMatrix_reindex (χ : AddChar A ℂ) (e : ι ≃ κ) (P : GenPauli ι φ) :
    toMatrix χ (reindex e P) = (toMatrix χ P).submatrix (· ∘ e) (· ∘ e) := by
  sorry

end GenPauli
