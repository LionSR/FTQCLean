/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.LinearAlgebra.Oppenheim

/-!
# Hadamard's inequality for positive semidefinite matrices

**Theorem** (`HadamardPSD.det_le_prod_diag`). For a real positive semidefinite `n × n` matrix `A`,
`det A ≤ ∏ᵢ Aᵢᵢ`.

**Proof.** This is Oppenheim's inequality `det A · ∏ᵢ Bᵢᵢ ≤ det (A ⊙ B)` for `B = 1`.

## References

* R. A. Horn, C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press (2013),
  Theorem 7.8.1.
-/

open Matrix

namespace HadamardPSD

/-- **Hadamard's inequality**: the determinant of a positive semidefinite matrix is at most the
product of its diagonal entries. -/
theorem det_le_prod_diag {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) :
    A.det ≤ ∏ i, A i i := by
  simpa [hadamard_one] using Oppenheim.det_mul_prod_le_det_hadamard hA PosSemidef.one

/-- Hadamard's inequality for Gram matrices: `det (Mᵀ M) ≤ ∏ⱼ ‖column j‖²`. -/
theorem det_gram_le {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    (Mᵀ * M).det ≤ ∏ j, ∑ i, M i j ^ 2 := by
  have hpsd : (Mᵀ * M).PosSemidef := by
    have := posSemidef_conjTranspose_mul_self M
    simpa using this
  refine (det_le_prod_diag hpsd).trans_eq ?_
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [Matrix.mul_apply, sq]

end HadamardPSD
