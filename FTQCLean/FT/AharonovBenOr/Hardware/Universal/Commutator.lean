/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Density.Polynomial.Generators

/-!
# Commutators of tangent directions

Differentiating conjugation keeps the new direction inside the real
submodule. This proof works even if the generated subgroup is not closed.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.PolynomialDensity

noncomputable section

variable {N : Type} [Fintype N] [DecidableEq N]

local notation "Mat" => Matrix N N ℂ
local notation "Un" => Matrix.unitaryGroup N ℂ

variable {K : Subgroup (Matrix.unitaryGroup N ℂ)} {i j k : N}

open ClosedSubgroupTangent
open scoped Matrix.Norms.L2Operator

theorem tangent_bracket {X Y : Mat} (hx : X ∈ lieAlgebra K) (hy : Y ∈ lieAlgebra K) :
    X * Y - Y * X ∈ lieAlgebra K := by
  have _ : CompleteSpace Mat := FiniteDimensional.completeSpace ℂ Mat
  let u : Mat → ℝ → Mat := fun Z t => NormedSpace.exp (t • Z)
  have hu (Z : Mat) : HasDerivAt (u Z) Z 0 := by
    simpa [u, NormedSpace.exp_zero] using hasDerivAt_exp_smul_const (𝕂 := ℝ) Z 0
  let f : ℝ → Mat := fun t => u X t * Y * u (-X) t
  have hf : HasDerivAt f (X * Y - Y * X) 0 := by
    simpa [f, u, Pi.mul_def, NormedSpace.exp_zero, sub_eq_add_neg] using!
      ((hu X).mul_const Y).mul (hu (-X))
  have hm (t : ℝ) : f t ∈ lieAlgebra K := by
    obtain ⟨hs, h⟩ := mem_lieAlgebra_iff.mp hx
    obtain ⟨g, hg, e⟩ := h t
    have h' := conj_mem_lieAlgebra hg hy
    rw [e, ← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, star_trivial, hs] at h'
    exact h'
  exact (lieAlgebra K).isClosed_of_finiteDimensional.mem_of_tendsto hf.tendsto_slope_zero
    (Filter.Eventually.of_forall fun t =>
      (lieAlgebra K).smul_mem _ ((lieAlgebra K).sub_mem (hm _) (hm _)))

theorem chain_edge (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (z : ℂ) :
    edge i j z * edge j k 1 - edge j k 1 * edge i j z = edge i k z := by
  simp [edge, sub_mul, mul_sub, Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne,
    hij, Ne.symm hij, hjk, Ne.symm hjk, hik, Ne.symm hik]

theorem bracket_poles (h : i ≠ j) :
    edge i j 1 * edge i j Complex.I - edge i j Complex.I * edge i j 1 =
      (2 : ℝ) • poles i j Complex.I := by
  simp [edge, poles, sub_mul, mul_sub, add_mul, mul_add,
    Matrix.single_mul_single_same,
    Matrix.single_mul_single_of_ne, h, Ne.symm h, two_smul, ← Matrix.single_neg]
  abel

end

end FTQCLean.AharonovBenOr.PolynomialDensity
