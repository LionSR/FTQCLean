/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.Loss
import FTQCLean.Clifford.Matrix.Gates
import FTQCLean.Stabilizer.Hilbert.PauliBridge

/-!
# The supports of the elementary Clifford gates

The matrix of an elementary Clifford gate acts as the identity off the qubits of the gate
(`CliffordGate.isSupportedOn_toMatrix`).
-/

namespace CliffordGate

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

private theorem isSupportedOn_onSite (j : Q) (K : Matrix F2 F2 ℂ) :
    ManyBody.IsSupportedOn (Qubit.onSite j K) {j} :=
  ManyBody.placeAt_mem_supportedOperators _ _

/-- Every elementary Clifford gate matrix `g.toMatrix` is supported on `g.support`. -/
theorem isSupportedOn_toMatrix (g : CliffordGate Q) : ManyBody.IsSupportedOn g.toMatrix g.support :=
    by
  cases g with
  | H j => exact isSupportedOn_onSite j _
  | S j => exact isSupportedOn_onSite j _
  | CNOT c t h =>
    refine ⟨fun σ τ ⟨v, hv, hne⟩ => ?_, fun σ τ σ' τ' h1 h2 h3 h4 => ?_⟩
    · have hvt : v ≠ t := fun h => hv (by simp [h])
      have hne' : σ ≠ Function.update τ t (τ t + τ c) := fun h =>
        hne (by simpa [hvt] using congrFun h v)
      simp [toMatrix, Clifford.cnot, hne']
    · have hiff : σ = Function.update τ t (τ t + τ c) ↔
          σ' = Function.update τ' t (τ' t + τ' c) := by
        simp only [funext_iff, Function.update_apply]
        refine forall_congr' fun i => ?_
        by_cases hi : i ∈ ({c, t} : Finset Q)
        · rw [h1 i hi, h2 i hi, h2 c (by simp), h2 t (by simp)]
        · have hit : i ≠ t := fun h => hi (by simp [h])
          simp [hit, h3 i hi, h4 i hi]
      simp [toMatrix, Clifford.cnot, hiff]
  | CZ a b h =>
    refine ⟨fun σ τ ⟨v, _, hne⟩ => Matrix.diagonal_apply_ne _ fun h => hne (congrFun h v),
      fun σ τ σ' τ' h1 h2 h3 h4 => ?_⟩
    have hiff : σ = τ ↔ σ' = τ' := by
      simp only [funext_iff]
      refine forall_congr' fun i => ?_
      by_cases hi : i ∈ ({a, b} : Finset Q)
      · rw [h1 i hi, h2 i hi]
      · simp [h3 i hi, h4 i hi]
    simp only [toMatrix, Clifford.cz, Matrix.diagonal_apply, hiff, h1 a (by simp),
      h1 b (by simp)]
  | pauli P => exact Pauli.isSupportedOn_toMatrix P

end CliffordGate
