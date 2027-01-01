/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Small.Repetition
import FTQCLean.FT.Transversal.CSSGates

/-!
# The three-qubit phase-flip code

**§2.2.3** (Gottesman, p. 28): applying the Hadamard transform `H` to every qubit of the
three-qubit bit-flip code gives a code with `|0̄⟩ = |+⟩|+⟩|+⟩` and `|1̄⟩ = |−⟩|−⟩|−⟩`
(eqs. (2.14)–(2.15)). Since `H` exchanges `X` and `Z`, it corrects a single phase flip, and
it cannot correct any bit flip.

The code space here is the image of `BitFlip3.codewordSpan` under `H^⊗3`, and the correction of
the errors `1, Z₁, Z₂, Z₃` is the Hadamard conjugate of `BitFlip3.corrects_bitFlipErrors`.
The qubits are numbered `0, 1, 2`. The same code as a stabilizer code, with stabilizer generated
by `X₀X₁` and `X₁X₂`, is `PhaseFlip3.code` of `FTQCLean.Stabilizer.Concatenation.Decoding`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), §2.2.3, eqs. (2.10)–(2.15).

## Main definitions

* `PhaseFlip3.codewordSpan`: the code space `H^⊗3 span {|000⟩, |111⟩} = span {|+++⟩, |−−−⟩}`.
* `PhaseFlip3.codeword a`: `|+++⟩` for `a = 0`, `|−−−⟩` for `a = 1`.
* `PhaseFlip3.phaseFlipError`: the errors `1, Z₁, Z₂, Z₃`.

## Main statements

* `PhaseFlip3.codeword_apply`: the amplitudes of `|±±±⟩`.
* `PhaseFlip3.codewordSpan_eq_span`, `PhaseFlip3.codewordSpan_eq_codeSpace`: the code is the
  span of `|+++⟩, |−−−⟩` and the code of the stabilizer `⟨X₀X₁, X₁X₂⟩`.
* `PhaseFlip3.toMatrix_phaseFlipError_eq`: `Z_j = H^⊗3 X_j (H^⊗3)†`.
* `PhaseFlip3.corrects_phaseFlipErrors`: the code corrects a phase flip on any one qubit.
* `PhaseFlip3.not_corrects_X`: the code cannot correct any bit flip.
-/

open Matrix Pauli

namespace PhaseFlip3

/-- The code space of the three-qubit phase-flip code: `H` applied to every qubit of the
bit-flip code `span {|000⟩, |111⟩}` (Gottesman, §2.2.3, eqs. (2.14)–(2.15)). -/
noncomputable def codewordSpan : QCode (Fin 3 → F2) :=
  BitFlip3.codewordSpan.map (Clifford.transversalH (Fin 3)).mulVecLin

/-- The errors `1, Z₁, Z₂, Z₃`: no error, or a phase flip on one qubit (Gottesman, §2.2.3). -/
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

/-- The Hadamard transform exchanges bit flips and phase flips (Gottesman, §2.2.3,
eqs. (2.12)–(2.13)): `Z_j = H^⊗3 X_j (H^⊗3)†`, and `1 = H^⊗3 1 (H^⊗3)†`. -/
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
§2.2.3, p. 28): the error-correction conditions hold for the errors `1, Z₁, Z₂, Z₃` on the
Hadamard transform of the bit-flip code. -/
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

/-! ### The codewords `|+++⟩` and `|−−−⟩` -/

/-- The encoded basis of the phase-flip code (Gottesman, §2.2.3, eqs. (2.14)–(2.15)):
`|+++⟩` for `a = 0` and `|−−−⟩` for `a = 1`, the image of `|aaa⟩` under `H^⊗3`. -/
noncomputable def codeword (a : F2) : (Fin 3 → F2) → ℂ :=
  Clifford.transversalH (Fin 3) *ᵥ BitFlip3.codeword a

/-- The amplitudes of `|±±±⟩` are the products of the amplitudes of `|±⟩`
(Gottesman, §2.2.3, eqs. (2.10), (2.11), (2.14), (2.15)): `⟨t|ā⟩ = ∏ᵢ ⟨tᵢ|H|a⟩`. -/
theorem codeword_apply (a : F2) (t : Fin 3 → F2) :
    codeword a t = ∏ i, Qubit.hadamard (t i) a := by
  rw [codeword, BitFlip3.codeword, Matrix.mulVec_single_one]
  rfl

/-- The phase-flip code is the span of `|+++⟩` and `|−−−⟩` (Gottesman, §2.2.3). -/
theorem codewordSpan_eq_span : codewordSpan = Submodule.span ℂ (Set.range codeword) := by
  rw [codewordSpan, BitFlip3.codewordSpan, Submodule.map_span, ← Set.range_comp]
  rfl

/-- **The phase-flip code is a stabilizer code**: the span of `|+++⟩` and `|−−−⟩` is the code
space of the stabilizer generated by `X₀X₁` and `X₁X₂` (Gottesman, §2.2.3). -/
theorem codewordSpan_eq_codeSpace : codewordSpan = code.codeSpace := by
  rw [codewordSpan, ← BitFlip3.codeSpace_stab, BitFlip3.stab_eq_code, BitFlip3.code]
  conv_lhs => rw [StabCode.codeSpace]
  rw [Pauli.map_fixedSpace_of_forall_mul_eq
    Clifford.transversalH_mem_unitaryGroup (PauliAut.transversalH (Fin 3))
    Clifford.transversalH_mul_toMatrix]
  change (BitFlip3.css.toStabCode.mapAut (PauliAut.transversalH (Fin 3))).codeSpace = _
  rw [CSSCode.mapAut_transversalH]
  rfl

/-- **The phase-flip code cannot correct any bit flip** (Gottesman, §2.2.3): for every qubit
`j`, the errors `1` and `X_j` do not satisfy the error-correction conditions. -/
theorem not_corrects_X (j : Fin 3) :
    ¬ QCode.Corrects codewordSpan (toMatrix '' {1, Pauli.X j}) := by
  rw [codewordSpan_eq_codeSpace, code, StabCode.corrects_codeSpace_iff]
  intro h
  have hX : (Pauli.X j : Pauli (Fin 3)) = ofX (Pi.single j 1) := rfl
  have hN : (1 : Pauli (Fin 3))⁻¹ * Pauli.X j ∈ css.toStabCode.normalizer := by
    rw [inv_one, one_mul, hX, CSSCode.ofX_mem_normalizer_toStabCode_iff, css_C_Z,
      LinearCode.mem_dual]
    intro x hx
    rw [(Submodule.mem_bot F2).1 hx, zero_dotProduct]
  have hH := h 1 (by simp) (Pauli.X j) (by simp) hN
  have hx := (CSSCode.mem_hat_toStabCode.1 hH).1
  rw [inv_one, one_mul, hX, css_C_X, Repetition3.dual_code, LinearCode.mem_ofCheck] at hx
  revert hx
  fin_cases j <;> decide

end PhaseFlip3
