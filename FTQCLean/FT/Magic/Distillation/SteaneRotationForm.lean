/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Magic.Distillation.TriorthogonalRotations

/-!
# The 7-to-1 protocol as four rotations

Litinski's Appendix D distills `|Y⟩` states with the Steane `[[7, 1, 3]]` code, whose transversal
gate is a π/4 rotation. By the translation of §3.2 the protocol becomes rotations about the
`Z`-type Pauli products of the columns of a binary matrix `M_{7-to-1}`: three rows for the
`X`-stabilizers, one row for a logical `X` operator, and one column per physical qubit. Three
columns are the unit vectors of the stabilizer rows and are absorbed into the initial states; the
other four are rotations about weight-three products on four qubits.

The identity of the rotation circuit holds for every angle (`prod_rot_Z_mul_encodeMat`); it is
stated here at the angle π/4 of the source.

Source: D. Litinski, *A Game of Surface Codes*, Quantum 3 (2019) 128, arXiv:1808.02892v3,
§3.2 and Appendix D (7-to-1 distillation with 4 rotations).

## Main definitions

* `TriorthogonalRotations.m7`: the matrix `M_{7-to-1}`.

## Main statements

* `m7_rotation_form`: the transversal π/4 rotation on seven qubits after the encoding equals the
  encoding after seven rotations on four qubits.
* `m7_unit_columns`, `m7_card_rotations`, `m7_injective`: three rotations are single-qubit, four
  are multi-qubit, and the encoding is an isometry.
* `m7_stabilizer_columns`, `m7_logicalRow_isCodeword`, `m7_logicalRow_not_mem_span`: the
  stabilizer rows have as columns the seven nonzero vectors of `F₂³` (the Steane `X`-checks), and
  the logical row is a Hamming codeword outside their span.
-/

open Matrix Pauli PauliRotationCalculus

namespace TriorthogonalRotations

/-- The matrix `M_{7-to-1}` (Litinski, arXiv:1808.02892v3, §3.2 and Appendix D): rows 0–2 are
the three `X`-stabilizers of the Steane code and row 3 a logical `X` operator of weight three. -/
def m7 : Matrix (Fin 4) (Fin 7) F2 :=
  !![0, 0, 1, 0, 1, 1, 1;
     0, 1, 0, 1, 0, 1, 1;
     1, 0, 0, 1, 1, 0, 1;
     0, 0, 0, 1, 1, 1, 0]

/-- The columns of the stabilizer rows of `M_{7-to-1}` are the seven distinct nonzero vectors of
`F₂³`, so these rows are the checks of the Hamming code underlying the Steane code (Litinski,
arXiv:1808.02892v3, Appendix D). -/
theorem m7_stabilizer_columns :
    Function.Injective (fun j : Fin 7 ↦ fun a : Fin 3 ↦ m7 (Fin.castSucc a) j) ∧
      ∀ j : Fin 7, (fun a : Fin 3 ↦ m7 (Fin.castSucc a) j) ≠ 0 := by
  decide

/-- The logical row of `M_{7-to-1}` is a codeword of the Hamming code: it is orthogonal to every
stabilizer row (Litinski, arXiv:1808.02892v3, Appendix D). -/
theorem m7_logicalRow_isCodeword (a : Fin 3) : m7 3 ⬝ᵥ m7 (Fin.castSucc a) = 0 := by
  revert a
  decide

/-- The logical row of `M_{7-to-1}` is not in the span of the stabilizer rows, so it is a
nontrivial logical operator (Litinski, arXiv:1808.02892v3, Appendix D). -/
theorem m7_logicalRow_not_mem_span :
    ∀ x : Fin 3 → F2, (fun j ↦ ∑ a, x a * m7 (Fin.castSucc a) j) ≠ m7 3 := by
  decide

/-- The rows of `M_{7-to-1}` are independent, so its encoding is an isometry
(`conjTranspose_encodeMat_mul_self`; Litinski, arXiv:1808.02892v3, §3.2). -/
theorem m7_injective : Function.Injective fun x : Fin 4 → F2 ↦ x ᵥ* m7 := by
  intro x y h
  have key : ∀ x y : Fin 4 → F2, x ᵥ* m7 = y ᵥ* m7 → x = y := by decide
  exact key x y h

/-- The first three columns of `M_{7-to-1}` are the unit vectors of the stabilizer rows `2, 1,
0`; their rotations are absorbed into the initial states (Litinski, arXiv:1808.02892v3, §3.2). -/
theorem m7_unit_columns (i : Fin 3) :
    (fun a ↦ m7 a (Fin.castLE (by norm_num) i)) = Pi.single (Fin.castSucc (Fin.rev i)) 1 := by
  revert i
  decide

/-- The other four columns of `M_{7-to-1}` have weight three: four genuine multi-qubit rotations
(Litinski, arXiv:1808.02892v3, Appendix D: "4 rotations"). -/
theorem m7_card_rotations :
    (Finset.univ.filter fun j : Fin 7 ↦ 2 ≤ hammingNorm (fun a ↦ m7 a j)).card = 4 ∧
      ∀ j : Fin 7, 2 ≤ hammingNorm (fun a ↦ m7 a j) → hammingNorm (fun a ↦ m7 a j) = 3 := by
  decide

/-- **The 7-to-1 protocol as π/4 rotations on 4 qubits** (Litinski, arXiv:1808.02892v3, §3.2 and
Appendix D): the transversal π/4 rotation on the seven qubits after the encoding of `M_{7-to-1}`
equals the encoding after the seven rotations `(Z(M_{·j}))_{π/4}` on four qubits, of which the
first three are single-qubit (`m7_unit_columns`) and the other four are rotations about
weight-three products (`m7_card_rotations`). -/
theorem m7_rotation_form :
    ((List.finRange 7).map fun j ↦ rot (Real.pi / 4) (toMatrix (Z j))).prod *
        encodeMat m7 =
      encodeMat m7 * ((List.finRange 7).map fun j ↦
        rot (Real.pi / 4) (toMatrix (GenPauli.ofZ (fun a ↦ m7 a j) : Pauli (Fin 4)))).prod :=
  prod_rot_Z_mul_encodeMat m7 (fun _ ↦ Real.pi / 4) _

end TriorthogonalRotations
