/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.Quantum.Code.SmallPureCodes

/-!
# The projector of a `((4, 4, 2))` code along a cut into two pairs of qubits

Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Section 8.2.2, p. 134, states that the five-qubit code is unique up to single-qubit unitaries.
The proof for general codes goes through the classification of the `((4, 4, 2))` codes
(E. M. Rains, *Quantum codes of minimum distance two*, IEEE Trans. Inform. Theory 45 (1999)).
This file contains its algebraic core.

Let `Π` be the projector of a `((4, 4, 2))` code `C`. By the linear program
(`QCode.weightCoeff_eq_of_hasParams_four_four_two`) the Pauli expansion of `Π` has the identity
and terms of weight four only, and `C` is pure. For a Pauli operator `σ` on one qubit `q`, the
operator `G = 2 (Π + σ Π σ) - 1` keeps the terms of `4 Π - 1` that commute with `σ`; it fixes
`C` because `Π σ Π = 0`, and `N = σ G` acts trivially on `q`. So `σ ψ = N ψ` on the code: a
Pauli operator on one qubit is pushed to the other three. An operator that acts trivially on
`q` and vanishes on `C` is zero, because `∑ σ' Π σ' = 1` over the four Pauli operators on `q`;
hence the relations of the Pauli matrices hold for the operators `N`. Writing `Π = ¼ ∑_u σ_u ⊗
T_u` along the cut `{0, 1} | {2, 3}`, these relations for the qubits `0` and `1` say that the
`T_u` commute pairwise.

## Main definitions

* `Code442.pushOp C v`: the operator `2 (Π + σ_v Π σ_v) - 1`.

## Main statements

* `Code442.pushOp_mulVec`, `Code442.commute_sigma_mul_pushOp`: pushing a one-qubit Pauli
  operator to the other three qubits.
* `Code442.eq_zero_of_mulVec_eq_zero`: an operator acting trivially on one qubit that vanishes
  on the code is zero.
* `Code442.exists_commuting_decomposition`: `Π = ¼ ∑_u σ_u ⊗ T_u` with `T_0 = 1` and `T_u`
  Hermitian and pairwise commuting.
-/

open Matrix Module

namespace Code442

/-- **The push operator** of a code at a Pauli label `v`: `2 (Π + σ_v Π σ_v) - 1`, where `Π`
is the projector of the code. For a `((4, 4, 2))` code it is the sum of the terms of the Pauli
expansion of `4 Π - 1` that commute with `σ_v`. -/
noncomputable def pushOp (C : QCode (Fin 4 → F2)) (v : Symp (Fin 4) F2) :
    Matrix (Fin 4 → F2) (Fin 4 → F2) ℂ :=
  (2 : ℂ) • (C.projMatrix + Pauli.sigma v * C.projMatrix * Pauli.sigma v) - 1

/-- The push operator of a `((4, 4, 2))` code at a Pauli label of weight one fixes the code:
the code is pure, so `Π σ_v ψ = 0` for every code word `ψ`. -/
theorem pushOp_mulVec (C : QCode (Fin 4 → F2))
    (h : QCode.HasParams (X := fun _ : Fin 4 => F2) C 4 2) {v : Symp (Fin 4) F2}
    (hv : Symp.weight v = 1) {ψ : (Fin 4 → F2) → ℂ} (hψ : ψ ∈ C) : pushOp C v *ᵥ ψ = ψ := by
  have hp := C.isPure_of_hasParams_four_four_two (by simp) h
  have h0 := hp.projMatrix_mulVec_sigma_mulVec (v := v) (by omega) (by omega) hψ
  rw [pushOp, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec,
    C.projMatrix_mulVec_of_mem hψ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h0,
    Matrix.mulVec_zero, add_zero, Matrix.one_mulVec, two_smul, add_sub_cancel_right]

-- SKEL unit=g08.code442_commuting size=M route=`QCode.sigma_mul_mul_sigma`; weight-four terms
/-- **Pushing a one-qubit Pauli operator to the other qubits.** For a `((4, 4, 2))` code and a
Pauli label `v` of weight one, the operator `σ_v G`, with `G` the push operator at `v`, acts
trivially on the qubit of `v`: it commutes with every Pauli operator on that qubit. Since `G`
fixes the code, `σ_v ψ = (σ_v G) ψ` for every code word `ψ`. -/
theorem commute_sigma_mul_pushOp (C : QCode (Fin 4 → F2))
    (h : QCode.HasParams (X := fun _ : Fin 4 => F2) C 4 2) {v w : Symp (Fin 4) F2}
    (hv : Symp.weight v = 1) (hw : Symp.support w ⊆ Symp.support v) :
    Commute (Pauli.sigma v * pushOp C v) (Pauli.sigma w) := by
  sorry

-- SKEL unit=g08.code442_commuting size=M route=`∑ σ_w Π σ_w = 1` over the labels on one qubit
/-- **An operator that acts trivially on one qubit and vanishes on a `((4, 4, 2))` code is
zero.** The code and its images under the three Pauli operators on that qubit span the space
of four qubits. The qubit is given as the support of a Pauli label `v` of weight one. -/
theorem eq_zero_of_mulVec_eq_zero (C : QCode (Fin 4 → F2))
    (h : QCode.HasParams (X := fun _ : Fin 4 => F2) C 4 2) {v : Symp (Fin 4) F2}
    (hv : Symp.weight v = 1) (A : Matrix (Fin 4 → F2) (Fin 4 → F2) ℂ)
    (hA : ∀ w : Symp (Fin 4) F2, Symp.support w ⊆ Symp.support v → Commute A (Pauli.sigma w))
    (h0 : ∀ ψ ∈ C, A *ᵥ ψ = 0) : A = 0 := by
  sorry

-- SKEL unit=g08.code442_commuting size=L route=Pauli relations of the pushed operators at 0, 1
/-- **The projector of a `((4, 4, 2))` code along the cut `{0, 1} | {2, 3}`** (Rains 1999, in
the form used for Gottesman, Section 8.2.2): `Π = ¼ ∑_u σ_u ⊗ T_u`, the sum over the two-qubit
Pauli labels `u`, where `T_0 = 1` and the `T_u` are Hermitian and commute pairwise. -/
theorem exists_commuting_decomposition (C : QCode (Fin 4 → F2))
    (h : QCode.HasParams (X := fun _ : Fin 4 => F2) C 4 2) :
    ∃ T : Symp (Fin 2) F2 → Matrix (Fin 2 → F2) (Fin 2 → F2) ℂ,
      T 0 = 1 ∧ (∀ u, (T u).IsHermitian) ∧ (∀ u u', Commute (T u) (T u')) ∧
      ∀ x y : Fin 4 → F2, C.projMatrix x y =
        (4⁻¹ : ℂ) * ∑ u : Symp (Fin 2) F2,
          Pauli.sigma u ![x 0, x 1] ![y 0, y 1] * T u ![x 2, x 3] ![y 2, y 3] := by
  sorry

end Code442
