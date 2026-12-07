/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.Clifford.Gate
import FTQCSkel.Clifford.Tableau

/-!
# Generation of the Clifford group by Hadamard, phase and controlled-NOT gates

The Hadamard gates, the phase gates and the controlled-NOT gates generate the group of
phase-fixing automorphisms of the Pauli group, that is, the Clifford group modulo global phases.
The proof goes through the binary symplectic group: the symplectic matrices of the three kinds
of gates act on a symplectic matrix by row operations (left multiplication) and column
operations (right multiplication), and a symplectic Gaussian elimination reduces any symplectic
matrix to the identity. The signs are then corrected by Pauli operators, which the gates
generate as well. No matrices over the complex numbers appear here; the statement for unitary
matrices is `Clifford.exists_smul_mem_closure_gateSet` in
`FTQCSkel.Clifford.Matrix.Generation`.

Source: Gottesman, Section 6.3 (Theorem 6.8, Table 6.1, Procedure 6.5).

## Main definitions

* `PauliAut.gateSet ι`: the Hadamard gates, the phase gates and the controlled-NOT gates on the
  qubits `ι`, as a set of automorphisms of the Pauli group.

## Main statements

* `Symp.hadamardMatrix_mulVec`, `Symp.phaseMatrix_mulVec`, `Symp.cnotMatrix_mulVec`: the row
  operations of Table 6.1.
* `Symp.closure_gateSet`: the symplectic matrices of the gates generate the binary symplectic
  group (Procedure 6.5).
* `PauliAut.closure_gateSet`: the gates generate `PauliAut ι` (Theorem 6.8 modulo phases).
-/

open Matrix

namespace Symp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem hadamardMatrix_mem (j : ι) : hadamardMatrix j ∈ Matrix.symplecticGroup ι F2 :=
  PauliAut.symplecticMatrix_hadamard j ▸ PauliAut.symplecticMatrix_mem _

theorem phaseMatrix_mem (j : ι) : phaseMatrix j ∈ Matrix.symplecticGroup ι F2 :=
  PauliAut.symplecticMatrix_phaseGate j ▸ PauliAut.symplecticMatrix_mem _

theorem cnotMatrix_mem {c t : ι} (h : c ≠ t) : cnotMatrix c t ∈ Matrix.symplecticGroup ι F2 :=
  PauliAut.symplecticMatrix_cnot c t h ▸ PauliAut.symplecticMatrix_mem _

-- SKEL unit=clifford.generation size=S route=by `PauliAut.symplecticMatrix_hadamard` and
--   `PauliAut.toSymp_apply` at `P = ofSymp v` this is the vector of `hadamardFun j (ofSymp v)`;
--   or directly: `fromBlocks_mulVec` and `single_mulVec`, coordinatewise
/-- Left multiplication by the symplectic matrix of the Hadamard gate on qubit `j` exchanges the
coordinates `x_j` and `z_j` (Gottesman, Table 6.1, p. 102). -/
theorem hadamardMatrix_mulVec (j : ι) (v : Symp ι F2) :
    hadamardMatrix j *ᵥ v =
      Symp.mk (Function.update (Symp.x v) j (Symp.z v j))
        (Function.update (Symp.z v) j (Symp.x v j)) := by
  sorry

-- SKEL unit=clifford.generation size=S route=as `hadamardMatrix_mulVec`
/-- Left multiplication by the symplectic matrix of the phase gate on qubit `j` adds the
coordinate `x_j` to the coordinate `z_j` (Gottesman, Table 6.1, p. 102). -/
theorem phaseMatrix_mulVec (j : ι) (v : Symp ι F2) :
    phaseMatrix j *ᵥ v =
      Symp.mk (Symp.x v) (Function.update (Symp.z v) j (Symp.z v j + Symp.x v j)) := by
  sorry

-- SKEL unit=clifford.generation size=S route=as `hadamardMatrix_mulVec`; no hypothesis `c ≠ t`
--   is needed for the matrix identity
/-- Left multiplication by the symplectic matrix of the controlled-NOT with control `c` and
target `t` adds `x_c` to `x_t` and `z_t` to `z_c` (Gottesman, Table 6.1, p. 102). -/
theorem cnotMatrix_mulVec (c t : ι) (v : Symp ι F2) :
    cnotMatrix c t *ᵥ v =
      Symp.mk (Function.update (Symp.x v) t (Symp.x v t + Symp.x v c))
        (Function.update (Symp.z v) c (Symp.z v c + Symp.z v t)) := by
  sorry

end Symp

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

-- SKEL unit=clifford.generation size=XL route=Procedure 6.5: induction on the number of qubits.
--   Given a symplectic `U`, its first column is nonzero; with `hadamardMatrix` and swaps
--   (three `cnotMatrix`) bring a `1` to the corner of the `A` block; clear the rest of the first
--   column and row of `A` with `cnotMatrix` on the left and right; clear the first column of `C`
--   and the first row of `B` with `phaseMatrix`, `hadamardMatrix` and controlled-`Z`; the block
--   conditions `fromBlocks_mem_symplecticGroup_iff` then force the first row and column of `D`
--   to be those of the identity; the remaining matrix is symplectic on one qubit less. State the
--   induction for `Fin n` or for a `Finset` of remaining qubits and transport along
--   `Fintype.equivFin`. The row operations are `*_mulVec`; the column operations are the row
--   operations on the transpose
/-- The symplectic matrices of the Hadamard gates, the phase gates and the controlled-NOT gates
generate the binary symplectic group (Gottesman, Procedure 6.5, p. 103, and the proof of
Theorem 6.8). -/
theorem closure_gateSet :
    Subgroup.closure (PauliAut.toSymplectic '' PauliAut.gateSet ι) = ⊤ := by
  sorry

end Symp

namespace PauliAut

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

-- SKEL unit=clifford.generation size=M route=let `G` be the closure. By `Symp.closure_gateSet`
--   and `Subgroup.map_closure`, `G.map toSymplectic = ⊤`; so for every `φ` there is `γ ∈ G` with
--   `γ⁻¹ * φ` in the kernel, which is `inner Q` (`ker_toSymplectic`). And `inner Q ∈ G`:
--   `inner (Z j) = phaseGate j * phaseGate j`, `inner (X j) = hadamard j * inner (Z j) *
--   hadamard j` (`mul_inner_mul_inv`, `hadamard_Z`), phases act trivially, and `Q` is a product
--   of generators (`Pauli.closure_generators`)
/-- The Hadamard gates, the phase gates and the controlled-NOT gates generate the group of
phase-fixing automorphisms of the Pauli group: every Clifford operation is, up to a global
phase, a product of these gates (Gottesman, Theorem 6.8, p. 100, modulo phases). -/
theorem closure_gateSet : Subgroup.closure (gateSet ι) = ⊤ := by
  sorry

end PauliAut
