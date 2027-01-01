/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Measurement.GHZControlledMeasurement

/-!
# The GHZ-controlled `H_XY` check on the Steane code

The check of Gidney–Shutty–Jones (§2.3) on the `[[7, 1, 3]]` color code `tri7`: a GHZ register
of seven ancilla qubits controls `H_XY` on each of the seven data qubits, and the ancilla parity
is read out. For a data state in the code space of `tri7`, the projection onto the parity `b`
leaves `|GHZ_b⟩ ⊗ φ_b` with `φ_b = (ψ + (-1)^b H_XY^{⊗7} ψ)/2` in the code space of `tri7` and
an eigenvector of `H_XY^{⊗7}` with eigenvalue `(-1)^b`. Together with the logical action
(`HXY.hxy_mulVec_xMat_one`, `HXY.hxy_mulVec_zMat_one`), the check measures the logical `H_XY`
and keeps the state in the code.

Source: C. Gidney, N. Shutty, C. Jones, *Magic state cultivation: growing T states as cheap as
CNOT gates*, arXiv:2409.17595, §2.3 (the GHZ-controlled check of the `T` state on the color
code).

**Scope restriction (noiseless check):** ideal gates and measurements, as in
`FTQCLean/Stabilizer/Measurement/GHZControlledMeasurement.lean`
(`docs/paper-gaps/gsj24_transversal_hxy.tex`).
-/

open Matrix RotatedCSS HXY ColorCode2D

namespace GHZCheck

/-- **The GHZ-controlled `H_XY` check on the Steane code** (Gidney–Shutty–Jones,
arXiv:2409.17595, §2.3). For `ψ` in the code space of `tri7` and each ancilla parity `b`,
projecting `C(a_i → H_XY on qubit i) (|GHZ_0⟩ ⊗ ψ)` onto the parity `b` gives `|GHZ_b⟩ ⊗ φ_b`,
where `φ_b = (ψ + (-1)^b H_XY^{⊗7} ψ)/2` lies in the code space of `tri7` and satisfies
`H_XY^{⊗7} φ_b = (-1)^b φ_b`. -/
theorem parityProj_ctrlTransversal_ghz_tri7 {ψ : (Fin 7 → F2) → ℂ}
    (hψ : ψ ∈ tri7.toStabCode.codeSpace) (b : F2) :
    parityProj b *ᵥ (ctrlTransversal (aMat omega8) *ᵥ tens (ghz 0) ψ) =
        tens (ghz b) ((2 : ℂ)⁻¹ • (ψ + ((-1 : ℂ) ^ b.val) • (rotOp (aMat omega8) 1 *ᵥ ψ))) ∧
      (2 : ℂ)⁻¹ • (ψ + ((-1 : ℂ) ^ b.val) • (rotOp (aMat omega8) 1 *ᵥ ψ)) ∈
        tri7.toStabCode.codeSpace ∧
      rotOp (aMat omega8) 1 *ᵥ
          ((2 : ℂ)⁻¹ • (ψ + ((-1 : ℂ) ^ b.val) • (rotOp (aMat omega8) 1 *ᵥ ψ))) =
        ((-1 : ℂ) ^ b.val) •
          ((2 : ℂ)⁻¹ • (ψ + ((-1 : ℂ) ^ b.val) • (rotOp (aMat omega8) 1 *ᵥ ψ))) := by
  obtain ⟨h1, h2⟩ := parityProj_ctrlTransversal_ghz (ι := Fin 7) omega8_pow_eight b ψ
  refine ⟨h1, ?_, h2⟩
  exact Submodule.smul_mem _ _ (Submodule.add_mem _ hψ
    (Submodule.smul_mem _ _ (hxy_mem_codeSpace_tri7 hψ)))

end GHZCheck
