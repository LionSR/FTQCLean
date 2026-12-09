/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.Encoding
import FTQCLean.Clifford.Matrix.Gates

/-!
# One Clifford unitary that takes commuting stabilizers to single-qubit `Z`'s

Bravyi and Kitaev (arXiv:quant-ph/0403025, §2) use the fact that for pairwise commuting Hermitian
Pauli operators `S_1, …, S_k` on `n` qubits there is a Clifford unitary `V` with
`V S_j V† = σ^z[j]` for every `j` at once.

* `SimultaneousClifford.exists_circuit_conj_eq_Z`: for Hermitian, pairwise commuting Pauli
  operators whose symplectic vectors are linearly independent, and any injective choice of
  qubits `e`, a circuit of Hadamard, phase and controlled-NOT gates whose matrix `V` satisfies
  `V S_j V† = Z_{e j}` for all `j`. The circuit realizes the inverse of the Pauli automorphism
  of `PauliAut.exists_apply_Z_eq` (Gottesman, Section 6.4.1) and exists by
  `CliffordCircuit.exists_toPauliAut_eq` (Gottesman, Theorem 6.8).

**Local fix (independent generators):** the printed §2 statement says "for any set of pairwise
commuting stabilizers"; it is meant for independent generators of a stabilizer group, which is
how the paper applies it, and it is stated here with linear independence of the symplectic
vectors. Recorded in `docs/paper-gaps/bravyi_kitaev_simultaneous_clifford.tex`.
-/

open Matrix Pauli

namespace SimultaneousClifford

variable {ι ρ : Type*} [Fintype ι] [DecidableEq ι]

/-- **Simultaneous Clifford reduction** (Bravyi–Kitaev, arXiv:quant-ph/0403025, §2, for independent
generators): Hermitian, pairwise commuting Pauli
operators with linearly independent symplectic vectors are conjugated by one Clifford circuit to
the operators `Z` on any chosen distinct qubits. -/
theorem exists_circuit_conj_eq_Z (S : ρ → Pauli ι) (hH : ∀ j, (S j).IsHermitian)
    (hc : ∀ j j', Commute (S j) (S j'))
    (hli : LinearIndependent F2 fun j => (S j).toSymp) (e : ρ ↪ ι) :
    ∃ C : CliffordCircuit ι, ∀ j,
      CliffordCircuit.toMatrix C * Pauli.toMatrix (S j) * (CliffordCircuit.toMatrix C)ᴴ =
        Pauli.toMatrix (Z (e j)) := by
  obtain ⟨φ, hφ⟩ := PauliAut.exists_apply_Z_eq S hH hc hli e
  obtain ⟨C, hC⟩ := CliffordCircuit.exists_toPauliAut_eq φ⁻¹
  refine ⟨C, fun j => ?_⟩
  have hU : (CliffordCircuit.toMatrix C) * (CliffordCircuit.toMatrix C)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (CliffordCircuit.toMatrix_mem_unitaryGroup C)
  have hap : C.apply (S j) = Z (e j) := by
    rw [← CliffordCircuit.toPauliAut_apply, hC, ← hφ j, PauliAut.inv_apply_apply]
  rw [CliffordCircuit.toMatrix_mul_toMatrix, hap, Matrix.mul_assoc, hU, Matrix.mul_one]

end SimultaneousClifford
