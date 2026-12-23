/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.Commutator

/-!
# Density from off-diagonal edges and scalar phases

Commutators supply every diagonal difference, also in dimensions
where the available reversible gates only permute with even parity.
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

theorem AllEdges.poles (he : AllEdges K) (i j : N) :
    PolynomialDensity.poles i j Complex.I ∈ lieAlgebra K := by
  by_cases h : i = j
  · simp [h, PolynomialDensity.poles]
  have hd := tangent_bracket (he i j h 1) (he i j h Complex.I)
  rw [bracket_poles h] at hd
  have hl := (lieAlgebra K).smul_mem (2 : ℝ)⁻¹ hd
  rwa [smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul] at hl

theorem AllEdges.unit_diagonal (he : AllEdges K) (hg : AllPhases K)
    (i : N) :
    Matrix.single i i Complex.I ∈ lieAlgebra K := by
  let : Nonempty N := ⟨i⟩
  have hs : ∑ j, PolynomialDensity.poles i j Complex.I ∈ lieAlgebra K :=
    Submodule.sum_mem _ fun j _ => he.poles i j
  have hu : ∑ j : N, Matrix.single j j Complex.I = Complex.I • (1 : Mat) := by
    rw [← Matrix.sum_single_one, Finset.smul_sum]
    simp only [Matrix.smul_single, smul_eq_mul, mul_one]
  simp only [PolynomialDensity.poles, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, hu] at hs
  have hx := (lieAlgebra K).add_mem hs (scalar_tangent hg)
  rw [sub_add_cancel, ← Nat.cast_smul_eq_nsmul ℝ] at hx
  have hw := (lieAlgebra K).smul_mem (Fintype.card N : ℝ)⁻¹ hx
  rwa [smul_smul, inv_mul_cancel₀ (by positivity : (Fintype.card N : ℝ) ≠ 0), one_smul] at hw

theorem AllEdges.full (he : AllEdges K) (hg : AllPhases K)
    {X : Mat} (hx : Xᴴ = -X) :
    X ∈ lieAlgebra K := by
  have hd : diagonal X.diag ∈ lieAlgebra K := by
    rw [← Matrix.sum_single_eq_diagonal]
    refine Submodule.sum_mem _ fun i _ => ?_
    have hs : star (X.diag i) = -X.diag i := congrArg (fun M : Mat => M i i) hx
    rw [imaginary hs, ← Matrix.smul_single]
    exact (lieAlgebra K).smul_mem _ (he.unit_diagonal hg i)
  have ht := (lieAlgebra K).add_mem (he.off hx) hd
  rwa [sub_add_cancel] at ht

theorem AllEdges.dense (he : AllEdges K) (hg : AllPhases K) :
    Dense (K : Set Un) :=
  dense_of_tangent (fun _ h => he.full hg h)

end

end FTQCLean.AharonovBenOr.PolynomialDensity
