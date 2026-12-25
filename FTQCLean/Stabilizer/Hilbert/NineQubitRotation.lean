/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Small
import FTQCLean.Stabilizer.Hilbert.AncillaMeasurement

/-!
# A coherent rotation on the nine-qubit code

Gottesman's Section 2.4.1 lets the nine-qubit code suffer the rotation `R_θ = cos θ I - i sin θ Z`
on one qubit and runs the usual syndrome measurement of the code. The rotated codeword is
entangled with the syndrome register as `cos θ |ψ⟩|I⟩_syn - i sin θ Z_i |ψ⟩|Z_i⟩_syn`
(eq. (2.22)), and measuring the syndrome leaves either no error, with probability `cos² θ`, or
the error `Z_i`, with probability `sin² θ` (eqs. (2.23)–(2.24)).

`AncillaMeas.extract_rot` and `AncillaMeas.syndrome_measurement_rot` prove this for a stabilizer
code whose generators detect `Z_i`. This file applies them to the nine-qubit code
`Shor913.code` with its eight check operators, the two `X`-type checks `X^{⊗6}` on two blocks
and the six `Z`-type checks `Z Z` within a block of Section 2.3, numbered by `Fin 8`: every
`Z_i` has a nonzero syndrome.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), §2.3 and §2.4.1, eqs. (2.20)–(2.24).

## Main definitions

* `Shor913.checks`: the eight check operators of the nine-qubit code, numbered by `Fin 8`.

## Main statements

* `Shor913.isGeneratedBy_checks`: the checks generate the stabilizer.
* `Shor913.syndrome_Z_ne_zero`: every phase flip has a nonzero syndrome.
* `Shor913.extract_rot`: eq. (2.22) for the nine-qubit code.
* `Shor913.syndrome_measurement_rot`: eqs. (2.23)–(2.24) for the nine-qubit code.
-/

open Matrix Pauli

namespace Shor913

/-- The numbering of the check operators of the nine-qubit code by `Fin 8`: first the two
`X`-type checks, then the six `Z`-type checks, block by block. -/
def checkIndex : Fin 8 ≃ Fin 2 ⊕ (Fin 3 × Fin 2) :=
  (finSumFinEquiv (m := 2) (n := 6)).symm.trans
    (Equiv.sumCongr (Equiv.refl _) (finProdFinEquiv (m := 3) (n := 2)).symm)

/-- The eight check operators of the nine-qubit code (Gottesman, Section 2.3): the `X`-type
checks `X^{⊗6}` on blocks `0, 1` and on blocks `1, 2`, and the `Z`-type checks `Z Z` on qubits
`0, 1` and on qubits `1, 2` of each block, numbered by `Fin 8`. -/
def checks : Fin 8 → Pauli (Fin 3 × Fin 3) :=
  CSSCode.checkGenerators HX HZ ∘ checkIndex

/-- The eight checks generate the stabilizer of the nine-qubit code. -/
theorem isGeneratedBy_checks : code.IsGeneratedBy checks := by
  have h := CSSCode.ofCheck_isGeneratedBy HX HZ HX_mul_transpose_HZ
  rw [StabCode.IsGeneratedBy] at h ⊢
  rw [checks, EquivLike.range_comp]
  exact h

/-- Every phase flip `Z_i` of the nine-qubit code has a nonzero syndrome: an `X`-type check
anticommutes with it. -/
theorem syndrome_Z_ne_zero (i : Fin 3 × Fin 3) : syndrome checks (Pauli.Z i) ≠ 0 := by
  revert i
  decide

/-- **Gottesman, eq. (2.22), for the nine-qubit code.** Syndrome extraction entangles a codeword
rotated by `R_θ` on qubit `i` with the syndrome register as
`cos θ |ψ⟩|I⟩_syn - i sin θ Z_i|ψ⟩|Z_i⟩_syn`. -/
theorem extract_rot {ψ : (Fin 3 × Fin 3 → F2) → ℂ} (hψ : ψ ∈ code.codeSpace) (θ : ℝ)
    (i : Fin 3 × Fin 3) :
    AncillaMeas.extract checks (Clifford.rot θ i *ᵥ ψ) =
      (Real.cos θ : ℂ) • AncillaMeas.joint ψ (AncillaMeas.ancKet 0) -
        (Complex.I * Real.sin θ) • AncillaMeas.joint (toMatrix (Pauli.Z i) *ᵥ ψ)
          (AncillaMeas.ancKet (syndrome checks (Pauli.Z i))) :=
  AncillaMeas.extract_rot isGeneratedBy_checks hψ θ i

/-- **Gottesman, eqs. (2.23)–(2.24), for the nine-qubit code** (Section 2.4.1). Suppose a codeword
`ψ` of the nine-qubit code suffers the rotation `R_θ` on qubit `i` and the syndrome of the eight
checks is measured. The syndrome `0` occurs with probability `cos² θ` and leaves `ψ`; the syndrome
of `Z_i` occurs with probability `sin² θ` and leaves `Z_i ψ` up to a phase; no other syndrome
occurs. -/
theorem syndrome_measurement_rot {ψ : (Fin 3 × Fin 3 → F2) → ℂ} (hψ : ψ ∈ code.codeSpace)
    (θ : ℝ) (i : Fin 3 × Fin 3) :
    AncillaMeas.synProj checks 0 *ᵥ (Clifford.rot θ i *ᵥ ψ) = (Real.cos θ : ℂ) • ψ ∧
    AncillaMeas.synProj checks (syndrome checks (Pauli.Z i)) *ᵥ (Clifford.rot θ i *ᵥ ψ) =
      (-(Complex.I * Real.sin θ)) • (toMatrix (Pauli.Z i) *ᵥ ψ) ∧
    (∀ s, s ≠ 0 → s ≠ syndrome checks (Pauli.Z i) →
      AncillaMeas.synProj checks s *ᵥ (Clifford.rot θ i *ᵥ ψ) = 0) ∧
    star (AncillaMeas.synProj checks 0 *ᵥ (Clifford.rot θ i *ᵥ ψ)) ⬝ᵥ
        (AncillaMeas.synProj checks 0 *ᵥ (Clifford.rot θ i *ᵥ ψ)) =
      ((Real.cos θ ^ 2 : ℝ) : ℂ) * (star ψ ⬝ᵥ ψ) ∧
    star (AncillaMeas.synProj checks (syndrome checks (Pauli.Z i)) *ᵥ (Clifford.rot θ i *ᵥ ψ)) ⬝ᵥ
        (AncillaMeas.synProj checks (syndrome checks (Pauli.Z i)) *ᵥ (Clifford.rot θ i *ᵥ ψ)) =
      ((Real.sin θ ^ 2 : ℝ) : ℂ) * (star ψ ⬝ᵥ ψ) :=
  AncillaMeas.syndrome_measurement_rot isGeneratedBy_checks hψ θ i (syndrome_Z_ne_zero i)

end Shor913
