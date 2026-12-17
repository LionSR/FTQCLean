/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.LinearAlgebra.CourantFischer

/-!
# Residual bounds for eigenvalues (Weinstein)

Let `T` be self-adjoint on an `n`-dimensional inner product space with eigenvalues `λⱼ`.
For an approximate eigenpair `(μ, x)` with residual `r = T x - μ x`:

* `exists_eigenvalue_near` (**Weinstein's bound**, the self-adjoint Bauer–Fike theorem):
  some eigenvalue satisfies `|λⱼ - μ| ‖x‖ ≤ ‖T x - μ x‖`;
* `norm_sub_smul_sq`: `‖T x - μ x‖² = ∑ⱼ (λⱼ - μ)² |cⱼ|²` in eigencoordinates.

In quantum mechanics with `T = H` and a unit state `x`, take `μ = ⟨H⟩`.  Then
`‖H x - ⟨H⟩ x‖² = ⟨H²⟩ - ⟨H⟩²` is the energy variance (`norm_sub_rayleigh_sq`).  So some
energy eigenvalue lies within one standard deviation `ΔH` of the mean energy.
-/

open RCLike Module Finset CourantFischer

namespace ResidualEigenvalueBound

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] {n : ℕ} (hn : finrank 𝕜 E = n) {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric)

/-- The residual in eigencoordinates. -/
theorem norm_sub_smul_sq (μ : ℝ) (x : E) :
    ‖T x - (μ : 𝕜) • x‖ ^ 2 = ∑ j, (hT.eigenvalues hn j - μ) ^ 2 * ‖coord hn hT x j‖ ^ 2 := by
  rw [norm_sq_eq hn hT]
  refine sum_congr rfl fun j _ => ?_
  simp only [coord, map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    hT.eigenvectorBasis_apply_self_apply hn]
  rw [← sub_mul, ← ofReal_sub, norm_mul, norm_ofReal, mul_pow, sq_abs]

/-- **Weinstein's bound.** -/
theorem exists_eigenvalue_near (hpos : 0 < n) (μ : ℝ) (x : E) :
    ∃ j : Fin n, |hT.eigenvalues hn j - μ| * ‖x‖ ≤ ‖T x - (μ : 𝕜) • x‖ := by
  obtain ⟨j, -, hj⟩ := exists_min_image (univ : Finset (Fin n))
    (fun j => |hT.eigenvalues hn j - μ|) ⟨⟨0, hpos⟩, mem_univ _⟩
  refine ⟨j, ?_⟩
  have hsq : (|hT.eigenvalues hn j - μ| * ‖x‖) ^ 2 ≤ ‖T x - (μ : 𝕜) • x‖ ^ 2 := by
    rw [norm_sub_smul_sq hn hT, mul_pow, norm_sq_eq hn hT, mul_sum]
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [← sq_abs (hT.eigenvalues hn i - μ)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hj i (mem_univ i)) 2
  exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 hsq

omit [FiniteDimensional 𝕜 E] in
include hT in
/-- The energy variance identity: for `‖x‖ = 1` and `μ = re ⟪T x, x⟫`,
`‖T x - μ x‖² = ‖T x‖² - μ²`. -/
theorem norm_sub_rayleigh_sq {x : E} (hx : ‖x‖ = 1) :
    ‖T x - ((re (inner 𝕜 (T x) x) : ℝ) : 𝕜) • x‖ ^ 2 =
      ‖T x‖ ^ 2 - re (inner 𝕜 (T x) x) ^ 2 := by
  set μ := re (inner 𝕜 (T x) x)
  have hreal : inner 𝕜 (T x) x = (μ : 𝕜) :=
    (LinearMap.IsSymmetric.coe_re_inner_apply_self hT x).symm
  rw [@norm_sub_sq 𝕜, inner_smul_right, hreal, norm_smul, norm_ofReal, hx]
  simp only [mul_one, ← ofReal_mul, ofReal_re, sq_abs]
  ring

end ResidualEigenvalueBound
