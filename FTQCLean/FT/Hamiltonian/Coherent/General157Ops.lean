/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Model.BathTensor
import FTQCLean.FT.Hamiltonian.Coherent.General157Family

/-!
# The action of local algebras on states of computer and bath

The operators of the algebra `𝒴 ⊗ B(H)` (`QHam.tensAlg`) of the noise of Gottesman's
Definition 15.2 map the states of computer and bath with amplitudes in a subspace `F` to those with
amplitudes in `F'` as soon as `𝒴` maps `F` into `F'`.

## Main statements

* `QHam.matB_tensV`: the action on the product of an amplitude vector and a state of the bath.
* `QHam.matB_mul_mem_tensSp`: the action on the states with amplitudes in a subspace.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Definition 15.2 (p. 308) and the proof of Theorem 15.5 (p. 309).
-/

open Matrix Finset

namespace QHam

open QCoh CoherentTower

variable {X : Type} [Fintype X] [DecidableEq X] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H]

/-- The action on the product of an amplitude vector and a state of the bath. -/
theorem matB_tensV (M : Matrix X X ℂ) (E : H →L[ℂ] H) (ξ : X → ℂ) (h : H) :
    matB M E (tensV ξ h) = tensV (M *ᵥ ξ) (E h) := by
  ext x
  simp only [matB_apply, tensV_apply, map_smul, smul_smul, ← sum_smul]
  rfl

/-- **The action of `𝒴 ⊗ B(H)`, followed by a matrix `G`**, on the states with amplitudes in `F`:
the amplitudes of the result lie in `F'` if `G 𝒴` maps `F` into `F'`. -/
theorem matB_mul_mem_tensSp {𝒴 : Subalgebra ℂ (Matrix X X ℂ)} {G : Matrix X X ℂ}
    {F F' : Submodule ℂ (X → ℂ)} (h : ∀ M ∈ 𝒴, ∀ ξ ∈ F, (G * M) *ᵥ ξ ∈ F')
    {T : CoherentTower.Op X H} (hT : T ∈ tensAlg H 𝒴) {Ψ : StateSp X H} (hΨ : Ψ ∈ tensSp H F) :
    (matB G 1 * T : CoherentTower.Op X H) Ψ ∈ tensSp H F' := by
  refine Submodule.span_induction (p := fun (T : CoherentTower.Op X H) _ =>
    (matB G 1 * T : CoherentTower.Op X H) Ψ ∈ tensSp H F') ?_ ?_ ?_ ?_ hT
  · rintro _ ⟨M, hM, E, rfl⟩
    rw [matB_mul]
    refine Submodule.span_induction (p := fun Ψ _ => matB (G * M) (1 * E) Ψ ∈ tensSp H F')
      ?_ ?_ ?_ ?_ hΨ
    · rintro _ ⟨ξ, hξ, h₀, rfl⟩
      rw [matB_tensV]
      exact tensV_mem_tensSp (h M hM ξ hξ) _
    · rw [map_zero]
      exact Submodule.zero_mem _
    · intro _ _ _ _ h1 h2
      rw [map_add]
      exact Submodule.add_mem _ h1 h2
    · intro c _ _ h1
      rw [map_smul]
      exact Submodule.smul_mem _ c h1
  · rw [mul_zero]
    exact Submodule.zero_mem _
  · intro _ _ _ _ h1 h2
    rw [mul_add]
    exact Submodule.add_mem _ h1 h2
  · intro c _ _ h1
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ c h1

end QHam
