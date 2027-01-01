/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.ExtractionLimits.SyndromeLocality

/-!
# A vanishing observable on one side of a separated cut

When transfer coefficients factor across the cut, an observable with zero
pullback still has zero pullback after multiplying by any observable on the
other side. It suffices to check all Hermitian Pauli coefficients on the input.
-/

open Matrix Finset Pauli LocalCode

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : KrausFamily (ι → F2) (ι → F2)}
  {U V : Finset ι} {dist : ι → ι → ℕ} {r : ℕ}
  {P Q : Matrix (ι → F2) (ι → F2) ℂ}

theorem KrausFamily.FactorsAt.adjoint_mul_zero (hf : K.FactorsAt dist r)
    (he : IsSeparated dist r U V) (hp : P.IsSupportedOn U) (hq : Q.IsSupportedOn V)
    (hz : K.adjoint.map P = 0) : K.adjoint.map (P * Q) = 0 := by
  obtain ⟨W, hw⟩ := hf he
  rw [Pauli.eq_sum_trace_smul_toMatrix_herm (K.adjoint.map (P * Q))]
  refine sum_eq_zero fun v _ => ?_
  obtain ⟨T, hR, hT, _, _, _, _, hsplit⟩ := split_matrix W (isHermitian_toMatrix_herm v)
  have h := hw hp hq hR hT
  rw [← hsplit, transfer, transfer, hz, Matrix.zero_mul, trace_zero, zero_mul,
    (isHermitian_toMatrix_herm v).eq, Matrix.trace_mul_comm] at h
  rw [(mul_eq_zero.mp h).resolve_left (by positivity), mul_zero, zero_smul]
