/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.Elimination

/-!
# Generation of the Clifford group by Hadamard, phase and controlled-NOT gates

The Hadamard gates, the phase gates and the controlled-NOT gates generate the group of
phase-fixing automorphisms of the Pauli group, that is, the Clifford group modulo global phases.
The proof goes through the binary symplectic group: the symplectic matrices of the three kinds
of gates act on a symplectic matrix by row operations (left multiplication) and column
operations (right multiplication), and a symplectic Gaussian elimination reduces any symplectic
matrix to the identity (`FTQCLean.Clifford.Elimination`). The signs are then corrected by Pauli
operators, which the gates generate as well. No matrices over the complex numbers appear here; the
statement for unitary matrices is `Clifford.exists_smul_mem_closure_gateSet` in
`FTQCLean.Clifford.Matrix.Generation`.

Source: Gottesman, Section 6.3 (Theorem 6.8, Table 6.1, Procedure 6.5).

## Main definitions

* `PauliAut.gateSet ι`: the Hadamard gates, the phase gates and the controlled-NOT gates on the
  qubits `ι`, as a set of automorphisms of the Pauli group.

## Main statements

* `Symp.closure_gateSet`: the symplectic matrices of the gates generate the binary symplectic
  group (Procedure 6.5).
* `PauliAut.closure_gateSet`: the gates generate `PauliAut ι` (Theorem 6.8 modulo phases).
-/

open Matrix

namespace PauliAut

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- The generating gates of the Clifford group, acting on the Pauli group: the Hadamard gates,
the phase gates `R_{π/4}` and the controlled-NOT gates on all qubits and ordered pairs of
distinct qubits (Gottesman, Theorem 6.8, p. 100). -/
def gateSet : Set (PauliAut ι) :=
  Set.range hadamard ∪ Set.range phaseGate ∪ {φ | ∃ c t, ∃ h : c ≠ t, φ = cnot c t h}

variable {ι}

theorem hadamard_mem_gateSet (j : ι) : hadamard j ∈ gateSet ι :=
  Or.inl (Or.inl ⟨j, rfl⟩)

theorem phaseGate_mem_gateSet (j : ι) : phaseGate j ∈ gateSet ι :=
  Or.inl (Or.inr ⟨j, rfl⟩)

theorem cnot_mem_gateSet (c t : ι) (h : c ≠ t) : cnot c t h ∈ gateSet ι :=
  Or.inr ⟨c, t, h, rfl⟩

end PauliAut

namespace Symp

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

private theorem exists_mem_closure {m : ℕ} {L : Matrix (ι ⊕ ι) (ι ⊕ ι) F2} (h : GateProd m L) :
    ∃ U ∈ Subgroup.closure (PauliAut.toSymplectic '' PauliAut.gateSet ι), U.val = L := by
  have hg : ∀ φ ∈ PauliAut.gateSet ι, PauliAut.toSymplectic φ ∈
      Subgroup.closure (PauliAut.toSymplectic '' PauliAut.gateSet ι) := fun φ hφ =>
    Subgroup.subset_closure ⟨φ, hφ, rfl⟩
  induction h with
  | one => exact ⟨1, one_mem _, rfl⟩
  | mono _ _ ih => exact ih
  | mul _ _ ih ih' =>
    obtain ⟨U, hU, rfl⟩ := ih
    obtain ⟨U', hU', rfl⟩ := ih'
    exact ⟨U' * U, mul_mem hU' hU, rfl⟩
  | hadamard j =>
    exact ⟨_, hg _ (PauliAut.hadamard_mem_gateSet j), PauliAut.symplecticMatrix_hadamard j⟩
  | phase j =>
    exact ⟨_, hg _ (PauliAut.phaseGate_mem_gateSet j), PauliAut.symplecticMatrix_phaseGate j⟩
  | cnot h =>
    exact ⟨_, hg _ (PauliAut.cnot_mem_gateSet _ _ h), PauliAut.symplecticMatrix_cnot _ _ h⟩
  | @cz a b h =>
    refine ⟨PauliAut.toSymplectic (PauliAut.cz a b h), ?_, PauliAut.symplecticMatrix_cz a b h⟩
    rw [PauliAut.cz_eq a b h, map_mul, map_mul]
    exact mul_mem (mul_mem (hg _ (PauliAut.hadamard_mem_gateSet b))
      (hg _ (PauliAut.cnot_mem_gateSet a b h))) (hg _ (PauliAut.hadamard_mem_gateSet b))

/-- The symplectic matrices of the Hadamard gates, the phase gates and the controlled-NOT gates
generate the binary symplectic group (Gottesman, Procedure 6.5, p. 103, and the proof of
Theorem 6.8). -/
theorem closure_gateSet :
    Subgroup.closure (PauliAut.toSymplectic '' PauliAut.gateSet ι) = ⊤ := by
  refine eq_top_iff.2 fun U _ => ?_
  obtain ⟨V, hV, hVU⟩ := exists_mem_closure ι (gateProd_of_mem U.property)
  exact Subtype.ext hVU ▸ hV

end Symp

namespace PauliAut

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- The Hadamard gates, the phase gates and the controlled-NOT gates generate the group of
phase-fixing automorphisms of the Pauli group: every Clifford operation is, up to a global
phase, a product of these gates (Gottesman, Theorem 6.8, p. 100, modulo phases). -/
theorem closure_gateSet : Subgroup.closure (gateSet ι) = ⊤ := by
  set G := Subgroup.closure (gateSet ι)
  have hinner : ∀ Q : Pauli ι, inner Q ∈ G := by
    have hle : (⊤ : Subgroup (Pauli ι)) ≤ G.comap inner := by
      rw [← Pauli.closure_generators, Subgroup.closure_le]
      rintro Q ((rfl | ⟨j, rfl⟩) | ⟨j, rfl⟩)
      · change inner (Pauli.scalar 1) ∈ G
        rw [inner_eq_one_iff.2 ⟨1, rfl⟩]
        exact one_mem G
      · change inner (Pauli.X j) ∈ G
        have hZ : inner (Pauli.Z j) ∈ G := by
          rw [← phaseGate_mul_phaseGate j]
          exact mul_mem (Subgroup.subset_closure (phaseGate_mem_gateSet j))
            (Subgroup.subset_closure (phaseGate_mem_gateSet j))
        rw [← hadamard_Z j, ← mul_inner_mul_inv]
        exact mul_mem (mul_mem (Subgroup.subset_closure (hadamard_mem_gateSet j)) hZ)
          (inv_mem (Subgroup.subset_closure (hadamard_mem_gateSet j)))
      · change inner (Pauli.Z j) ∈ G
        rw [← phaseGate_mul_phaseGate j]
        exact mul_mem (Subgroup.subset_closure (phaseGate_mem_gateSet j))
          (Subgroup.subset_closure (phaseGate_mem_gateSet j))
    exact fun Q => hle trivial
  have hmap : G.map toSymplectic = ⊤ := by
    rw [MonoidHom.map_closure, Symp.closure_gateSet ι]
  refine eq_top_iff.2 fun φ _ => ?_
  have hmem : toSymplectic φ ∈ G.map toSymplectic := by rw [hmap]; trivial
  obtain ⟨γ, hγG, hγ⟩ := Subgroup.mem_map.1 hmem
  have hker : γ⁻¹ * φ ∈ toSymplectic.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hγ, inv_mul_cancel]
  rw [ker_toSymplectic] at hker
  obtain ⟨Q, hQ⟩ := hker
  have hφ : φ = γ * inner Q := by rw [hQ, mul_inv_cancel_left]
  rw [hφ]
  exact mul_mem hγG (hinner Q)

end PauliAut
