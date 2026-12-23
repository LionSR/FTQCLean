/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Density.Polynomial.Differences

/-!
# The complete space of skew-Hermitian tangent vectors

Global phases supply the scalar direction. Adding all differences
from one basis state isolates that state's diagonal projection.
Together with the off-diagonal pairs this spans the tangent space.
-/

open scoped Kronecker
open Matrix Finset ClosedSubgroupTangent

namespace FTQCLean.AharonovBenOr.PolynomialDensity

noncomputable section

variable {N : Type} [Fintype N] [DecidableEq N]

local notation "Mat" => Matrix N N ℂ
local notation "Un" => Matrix.unitaryGroup N ℂ

variable {K : Subgroup (Matrix.unitaryGroup N ℂ)} {a b i j : N}

open scoped Matrix.Norms.L2Operator

theorem scalar_tangent (hg : AllPhases K) : Complex.I • (1 : Mat) ∈ lieAlgebra K := by
  let H := Complex.I • (1 : Mat)
  have hs : Hᴴ = -H := by simp [H]
  refine mem_lieAlgebra_iff.mpr ⟨hs, fun t => ?_⟩
  let g : Un := ⟨NormedSpace.exp (t • H), EastinKnill.exp_smul_mem_unitaryGroup hs t⟩
  refine ⟨g, K.le_topologicalClosure (hg g ⟨NormedSpace.exp (t • Complex.I), ?_⟩), rfl⟩
  have he := NormedSpace.map_exp (algebraMap ℂ Mat) (continuous_algebraMap _ _) (t • Complex.I)
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_assoc] at he
  exact he.symm

theorem basis_diagonal (hg : AllPhases K) (hp : AllPerm K) (he : AllEdges K)
    {F : Un} (hf : F ∈ K) (hm : Mixes F) (i : N) :
    Matrix.single i i Complex.I ∈ lieAlgebra K := by
  let : Nonempty N := ⟨i⟩
  have hs : ∑ j, poles i j Complex.I ∈ lieAlgebra K :=
    Submodule.sum_mem _ fun j _ => differences hp he hf hm i j
  have hu : ∑ j : N, Matrix.single j j Complex.I = Complex.I • (1 : Mat) := by
    rw [← Matrix.sum_single_one, Finset.smul_sum]
    simp only [Matrix.smul_single, smul_eq_mul, mul_one]
  simp only [poles, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hu] at hs
  have hx := (lieAlgebra K).add_mem hs (scalar_tangent hg)
  rw [sub_add_cancel, ← Nat.cast_smul_eq_nsmul ℝ] at hx
  have hw := (lieAlgebra K).smul_mem (Fintype.card N : ℝ)⁻¹ hx
  rwa [smul_smul, inv_mul_cancel₀ (by positivity : (Fintype.card N : ℝ) ≠ 0), one_smul] at hw

theorem full_tangent (hg : AllPhases K) (hp : AllPerm K) (he : AllEdges K)
    {F : Un} (hf : F ∈ K) (hm : Mixes F) {X : Mat} (hx : Xᴴ = -X) :
    X ∈ lieAlgebra K := by
  have hd : diagonal X.diag ∈ lieAlgebra K := by
    rw [← Matrix.sum_single_eq_diagonal]
    refine Submodule.sum_mem _ fun i _ => ?_
    have hs : star (X.diag i) = -X.diag i := congrArg (fun M : Mat => M i i) hx
    rw [imaginary hs, ← Matrix.smul_single]
    exact (lieAlgebra K).smul_mem _ (basis_diagonal hg hp he hf hm i)
  have ht := (lieAlgebra K).add_mem (he.off hx) hd
  rwa [sub_add_cancel] at ht

end

end FTQCLean.AharonovBenOr.PolynomialDensity
