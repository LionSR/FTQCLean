/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Jacobi's formula for the derivative of the determinant

**Theorem** (`JacobiFormula.hasDerivAt_det`). If the entries of `A(t)` are differentiable with
derivatives `A'`, then
`d/dt det A(t) = tr (adj A(t) · A'(t))`.

**Proof.** Differentiate the Leibniz formula `det A = ∑_σ ε(σ) ∏ᵢ A_{σ i, i}` with the product
rule. The `i`-th term of the product rule is the Leibniz expansion of `A` with its `i`-th column
replaced by the `i`-th column of `A'`, and by Cramer's rule
`det (A with column i replaced by c) = (adj A · c)ᵢ`. Summing over `i` gives `tr (adj A · A')`.

* `det_updateCol_eq` : `det (updateCol A i c) = ∑ₖ (adj A)ᵢₖ cₖ`.
* `trace_adjugate_mul` : `tr (adj A · B) = ∑ᵢ det (updateCol A i (B · i))`.
* `hasDerivAt_det` : Jacobi's formula.
* `hasDerivAt_det_of_isUnit` : for invertible `A(t)`,
  `d/dt det A = det A · tr (A⁻¹ A')`.
-/

open Matrix Finset Equiv

namespace JacobiFormula

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem det_updateCol_eq {R : Type*} [CommRing R] (A : Matrix n n R) (i : n) (c : n → R) :
    (A.updateCol i c).det = ∑ k, A.adjugate i k * c k := by
  rw [← cramer_apply, cramer_eq_adjugate_mulVec]
  rfl

theorem trace_adjugate_mul {R : Type*} [CommRing R] (A B : Matrix n n R) :
    trace (A.adjugate * B) = ∑ i, (A.updateCol i fun k => B k i).det := by
  simp only [trace, Matrix.diag, Matrix.mul_apply, det_updateCol_eq]

/-- The Leibniz expansion with one column replaced. -/
theorem det_updateCol_leibniz {R : Type*} [CommRing R] (A : Matrix n n R) (i : n) (c : n → R) :
    (A.updateCol i c).det =
      ∑ σ : Perm n, (Perm.sign σ : R) * ((∏ j ∈ univ.erase i, A (σ j) j) * c (σ i)) := by
  rw [det_apply']
  refine sum_congr rfl fun σ _ => ?_
  congr 1
  rw [← mul_prod_erase univ _ (mem_univ i), updateCol_self, mul_comm]
  congr 1
  refine prod_congr rfl fun j hj => ?_
  rw [updateCol_ne (ne_of_mem_erase hj)]

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- **Jacobi's formula**: `d/dt det A(t) = tr (adj A(t) · A'(t))`. -/
theorem hasDerivAt_det {A : 𝕜 → Matrix n n 𝕜} {A' : Matrix n n 𝕜} {t : 𝕜}
    (h : ∀ i j, HasDerivAt (fun s => A s i j) (A' i j) t) :
    HasDerivAt (fun s => (A s).det) (trace ((A t).adjugate * A')) t := by
  have e : (fun s => (A s).det) =
      fun s => ∑ σ : Perm n, (Perm.sign σ : 𝕜) * ∏ i, A s (σ i) i := by
    funext s
    exact det_apply' (A s)
  rw [e]
  have hσ : ∀ σ : Perm n, HasDerivAt (fun s => (Perm.sign σ : 𝕜) * ∏ i, A s (σ i) i)
      ((Perm.sign σ : 𝕜) * ∑ i, (∏ j ∈ univ.erase i, A t (σ j) j) • A' (σ i) i) t :=
    fun σ => (HasDerivAt.fun_finsetProd fun i _ => h (σ i) i).const_mul _
  convert HasDerivAt.fun_sum (u := univ) fun σ _ => hσ σ using 1
  rw [trace_adjugate_mul]
  simp_rw [det_updateCol_leibniz, smul_eq_mul, mul_sum]
  exact sum_comm

/-- Jacobi's formula for invertible `A(t)`: `d/dt det A = det A · tr (A⁻¹ A')`. -/
theorem hasDerivAt_det_of_isUnit {A : 𝕜 → Matrix n n 𝕜} {A' : Matrix n n 𝕜} {t : 𝕜}
    (h : ∀ i j, HasDerivAt (fun s => A s i j) (A' i j) t) (hA : IsUnit (A t).det) :
    HasDerivAt (fun s => (A s).det) ((A t).det * trace ((A t)⁻¹ * A')) t := by
  convert hasDerivAt_det h using 1
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_mul, trace_smul, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ hA.ne_zero, one_mul]

end JacobiFormula
