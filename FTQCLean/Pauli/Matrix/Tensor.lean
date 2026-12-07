/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Pauli.Matrix.Basic
import FTQCLean.Pauli.Tensor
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

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [CommRing K] [Fintype K]
  [DecidableEq K] in
/-- An equation between configurations of `ι ⊕ κ` holds exactly when it holds on both
registers. -/
theorem sum_config_eq_iff (t u : ι ⊕ κ → K) :
    t = u ↔ t ∘ Sum.inl = u ∘ Sum.inl ∧ t ∘ Sum.inr = u ∘ Sum.inr :=
  ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun h => funext fun i => i.rec (congrFun h.1) (congrFun h.2)⟩

/-- The matrix of a tensor product of Pauli operators is the Kronecker product of their
matrices, with a configuration of `ι ⊕ κ` read as a pair of configurations. -/
theorem toMatrix_tensor (χ : AddChar A ℂ) (PQ : GenPauli ι φ × GenPauli κ φ) :
    toMatrix χ (tensor PQ) =
      Matrix.reindex (Equiv.sumArrowEquivProdArrow ι κ K).symm
        (Equiv.sumArrowEquivProdArrow ι κ K).symm (toMatrix χ PQ.1 ⊗ₖ toMatrix χ PQ.2) := by
  ext t s
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Matrix.kroneckerMap_apply]
  have hd : Sum.elim PQ.1.z PQ.2.z ⬝ᵥ s = PQ.1.z ⬝ᵥ (s ∘ Sum.inl) + PQ.2.z ⬝ᵥ (s ∘ Sum.inr) := by
    simp [dotProduct, Fintype.sum_sum_type]
  have he : t = s + (tensor PQ).x ↔
      t ∘ Sum.inl = s ∘ Sum.inl + PQ.1.x ∧ t ∘ Sum.inr = s ∘ Sum.inr + PQ.2.x := by
    rw [sum_config_eq_iff]
    rfl
  change _ = toMatrix χ PQ.1 (t ∘ Sum.inl) (s ∘ Sum.inl) *
    toMatrix χ PQ.2 (t ∘ Sum.inr) (s ∘ Sum.inr)
  simp only [toMatrix_apply, he, tensor_z, tensor_phase, hd, map_add, AddChar.map_add_eq_mul]
  split_ifs <;> first | (simp_all; done) | ring

/-- Relabelling the sites of a Pauli operator relabels the configurations of its matrix. -/
theorem toMatrix_reindex (χ : AddChar A ℂ) (e : ι ≃ κ) (P : GenPauli ι φ) :
    toMatrix χ (reindex e P) = (toMatrix χ P).submatrix (· ∘ e) (· ∘ e) := by
  ext t s
  rw [Matrix.submatrix_apply, toMatrix_apply, toMatrix_apply, reindex_x, reindex_z,
    reindex_phase, comp_equiv_symm_dotProduct]
  congr 1
  refine propext ⟨fun h => ?_, fun h => ?_⟩
  · rw [h]; ext i; simp
  · ext k; simpa using congrFun h (e.symm k)

end GenPauli
