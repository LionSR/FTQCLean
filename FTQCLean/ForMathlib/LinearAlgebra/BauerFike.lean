/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.LinearAlgebra.CourantFischer

/-!
# The Bauer–Fike theorem for self-adjoint operators

Let `T` be self-adjoint with eigenvalues `λⱼ`, and let `S` be an arbitrary (not necessarily
self-adjoint) perturbation with `‖S y‖ ≤ ε ‖y‖`.

* `norm_sub_smul_sq`: for every scalar `μ ∈ 𝕜`, `‖T x - μ x‖² = ∑ⱼ |λⱼ - μ|² |cⱼ|²`;
* `exists_eigenvalue_near`: some `j` has `|λⱼ - μ| ‖x‖ ≤ ‖T x - μ x‖` (complex `μ` allowed);
* `bauer_fike` (Bauer–Fike 1960): every eigenvalue `μ` of `T + S` lies within `ε` of some `λⱼ`.

## References

* F. L. Bauer and C. T. Fike, *Norms and exclusion theorems*, Numer. Math. 2 (1960).
-/

open RCLike Module Finset CourantFischer

namespace BauerFike

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] {n : ℕ} (hn : finrank 𝕜 E = n) {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric)

/-- The residual in eigencoordinates, for an arbitrary scalar `μ`. -/
theorem norm_sub_smul_sq (μ : 𝕜) (x : E) :
    ‖T x - μ • x‖ ^ 2 = ∑ j, ‖(hT.eigenvalues hn j : 𝕜) - μ‖ ^ 2 * ‖coord hn hT x j‖ ^ 2 := by
  rw [norm_sq_eq hn hT]
  refine sum_congr rfl fun j _ => ?_
  simp only [coord, map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    hT.eigenvectorBasis_apply_self_apply hn]
  rw [← sub_mul, norm_mul, mul_pow]

/-- Some eigenvalue is within `‖T x - μ x‖ / ‖x‖` of `μ`. -/
theorem exists_eigenvalue_near (hpos : 0 < n) (μ : 𝕜) (x : E) :
    ∃ j : Fin n, ‖(hT.eigenvalues hn j : 𝕜) - μ‖ * ‖x‖ ≤ ‖T x - μ • x‖ := by
  obtain ⟨j, -, hj⟩ := exists_min_image (univ : Finset (Fin n))
    (fun j => ‖(hT.eigenvalues hn j : 𝕜) - μ‖) ⟨⟨0, hpos⟩, mem_univ _⟩
  refine ⟨j, ?_⟩
  have hsq : (‖(hT.eigenvalues hn j : 𝕜) - μ‖ * ‖x‖) ^ 2 ≤ ‖T x - μ • x‖ ^ 2 := by
    rw [norm_sub_smul_sq hn hT, mul_pow, norm_sq_eq hn hT, mul_sum]
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact pow_le_pow_left₀ (norm_nonneg _) (hj i (mem_univ i)) 2
  exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 hsq

/-- **Bauer–Fike**: an eigenvalue of `T + S` lies within `ε` of the spectrum of `T`. -/
theorem bauer_fike (hpos : 0 < n) {S : E →ₗ[𝕜] E} {ε : ℝ} (hS : ∀ y, ‖S y‖ ≤ ε * ‖y‖)
    {μ : 𝕜} {x : E} (hx0 : x ≠ 0) (hx : (T + S) x = μ • x) :
    ∃ j : Fin n, ‖(hT.eigenvalues hn j : 𝕜) - μ‖ ≤ ε := by
  obtain ⟨j, hj⟩ := exists_eigenvalue_near hn hT hpos μ x
  refine ⟨j, ?_⟩
  have hres : T x - μ • x = -S x := by
    rw [LinearMap.add_apply] at hx
    rw [← hx]; abel
  rw [hres, norm_neg] at hj
  exact le_of_mul_le_mul_right (hj.trans (hS x)) (norm_pos_iff.2 hx0)

end BauerFike
