/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Repetition
import FTQCLean.FT.Transversal

/-!
# The three-qubit phase-flip code

**Section 2.2.3** (Gottesman, pp. 27-28): applying the Hadamard transform `H` to every qubit of
the three-qubit bit-flip code gives a code with `|0̄⟩ = |+⟩|+⟩|+⟩` and `|1̄⟩ = |−⟩|−⟩|−⟩`
(eqs. (2.14)-(2.15)). Since `H` exchanges `X` and `Z`, it corrects a single phase flip.

The code space here is the image of `BitFlip3.codewordSpan` under `H^⊗3`, and the correction of
the errors `1, Z₁, Z₂, Z₃` is the Hadamard conjugate of `BitFlip3.corrects_bitFlipErrors`.
The qubits are numbered `0, 1, 2`. The same code as a stabilizer code, with stabilizer generated
by `X₀X₁` and `X₁X₂`, is `PhaseFlip3.code` of `FTQCLean.Stabilizer.ConcatDecoding`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 2.2.3, eqs. (2.10)-(2.15).

## Main definitions

* `PhaseFlip3.codewordSpan`: the code space `H^⊗3 span {|000⟩, |111⟩} = span {|+++⟩, |−−−⟩}`.
* `PhaseFlip3.phaseFlipError`: the errors `1, Z₁, Z₂, Z₃`.

## Main statements

* `PhaseFlip3.toMatrix_phaseFlipError_eq`: `Z_j = H^⊗3 X_j (H^⊗3)†`.
* `PhaseFlip3.corrects_phaseFlipErrors`: the code corrects a phase flip on any one qubit.
-/

open Matrix Pauli

namespace PhaseFlip3

/-- The code space of the three-qubit phase-flip code: `H` applied to every qubit of the
bit-flip code `span {|000⟩, |111⟩}` (Gottesman, Section 2.2.3, eqs. (2.14)-(2.15)). -/
noncomputable def codewordSpan : QCode (Fin 3 → F2) :=
  BitFlip3.codewordSpan.map (Clifford.transversalH (Fin 3)).mulVecLin

/-- The errors `1, Z₁, Z₂, Z₃`: no error, or a phase flip on one qubit (Gottesman,
Section 2.2.3). -/
def phaseFlipError : Option (Fin 3) → Pauli (Fin 3)
  | none => 1
  | some j => Pauli.Z j

/-- `H^⊗3` is unitary, in the form `(H^⊗3)† H^⊗3 = 1`. -/
theorem conjTranspose_transversalH_mul_self :
    (Clifford.transversalH (Fin 3))ᴴ * Clifford.transversalH (Fin 3) = 1 := by
  rw [← Matrix.star_eq_conjTranspose]
  exact Matrix.mem_unitaryGroup_iff'.1 Clifford.transversalH_mem_unitaryGroup

/-- `H^⊗3` is unitary, in the form `H^⊗3 (H^⊗3)† = 1`. -/
theorem transversalH_mul_conjTranspose_self :
    Clifford.transversalH (Fin 3) * (Clifford.transversalH (Fin 3))ᴴ = 1 := by
  rw [← Matrix.star_eq_conjTranspose]
  exact Matrix.mem_unitaryGroup_iff.1 Clifford.transversalH_mem_unitaryGroup

/-- The Hadamard transform exchanges bit flips and phase flips (Gottesman, Section 2.2.3,
eqs. (2.12)-(2.13)): `Z_j = H^⊗3 X_j (H^⊗3)†`, and `1 = H^⊗3 1 (H^⊗3)†`. -/
theorem toMatrix_phaseFlipError_eq (k : Option (Fin 3)) :
    toMatrix (phaseFlipError k) =
      Clifford.transversalH (Fin 3) * toMatrix (BitFlip3.bitFlipError k) *
        (Clifford.transversalH (Fin 3))ᴴ := by
  cases k with
  | none =>
    simp only [phaseFlipError, BitFlip3.bitFlipError, map_one, Matrix.mul_one,
      transversalH_mul_conjTranspose_self]
  | some j =>
    simp only [phaseFlipError, BitFlip3.bitFlipError]
    rw [Clifford.transversalH_mul_toMatrix, GenPauli.X_def, PauliAut.transversalH_ofX,
      Matrix.mul_assoc, transversalH_mul_conjTranspose_self, Matrix.mul_one, GenPauli.Z_def]

/-- **The three-qubit phase-flip code corrects a phase flip on any one qubit** (Gottesman,
Section 2.2.3, pp. 27-28): the error-correction conditions hold for the errors `1, Z₁, Z₂, Z₃`
on the Hadamard transform of the bit-flip code. -/
theorem corrects_phaseFlipErrors :
    QCode.Corrects codewordSpan (Set.range fun k ↦ toMatrix (phaseFlipError k)) := by
  have h := BitFlip3.corrects_bitFlipErrors.map_isometry conjTranspose_transversalH_mul_self
  rintro _ ⟨k, rfl⟩ _ ⟨l, rfl⟩
  have hkl := h _ ⟨_, ⟨k, rfl⟩, rfl⟩ _ ⟨_, ⟨l, rfl⟩, rfl⟩
  have heq : (toMatrix (phaseFlipError k))ᴴ * toMatrix (phaseFlipError l) =
      (toMatrix (BitFlip3.bitFlipError k) * (Clifford.transversalH (Fin 3))ᴴ)ᴴ *
        (toMatrix (BitFlip3.bitFlipError l) * (Clifford.transversalH (Fin 3))ᴴ) := by
    simp only [toMatrix_phaseFlipError_eq, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Clifford.transversalH (Fin 3))ᴴ,
      conjTranspose_transversalH_mul_self, Matrix.one_mul]
  rw [heq]
  exact hkl

end PhaseFlip3
