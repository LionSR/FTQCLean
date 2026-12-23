/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Density.Polynomial.Edges

/-!
# Separating the diagonal part in the tangent space

Summing the two-entry generators and dividing by two gives every
skew-Hermitian matrix with zero diagonal. Subtracting recovers the
diagonal of each known tangent vector.
-/

open scoped Kronecker
open Matrix Finset ClosedSubgroupTangent

namespace FTQCLean.AharonovBenOr.PolynomialDensity

noncomputable section

variable {N : Type} [Fintype N] [DecidableEq N]

local notation "Mat" => Matrix N N ℂ
local notation "Un" => Matrix.unitaryGroup N ℂ

variable {K : Subgroup (Matrix.unitaryGroup N ℂ)} {a b i j : N}

variable {X : Matrix N N ℂ}

theorem edge_sum (X : Mat) :
    ∑ i, ∑ j, edge i j (X i j) = X - Xᴴ := by
  simp only [edge, Finset.sum_sub_distrib, ← Matrix.conjTranspose_single,
    ← Matrix.conjTranspose_sum, ← Matrix.matrix_eq_sum_single]

theorem AllEdges.zero_diag (he : AllEdges K) (hx : Xᴴ = -X) (hd : ∀ i, X i i = 0) :
    X ∈ lieAlgebra K := by
  have hm : ∑ i, ∑ j, edge i j (X i j) ∈ lieAlgebra K := by
    refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
    by_cases hij : i = j
    · subst j
      simp [edge, hd]
    exact he i j hij _
  rw [edge_sum, hx, sub_neg_eq_add, ← two_smul ℝ X] at hm
  have ht := (lieAlgebra K).smul_mem (1 / 2 : ℝ) hm
  rwa [smul_smul, one_div, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul] at ht

omit [Fintype N] in
theorem skew_diag (hx : Xᴴ = -X) : (diagonal X.diag)ᴴ = -diagonal X.diag := by
  rw [diagonal_conjTranspose, diagonal_neg]
  exact congrArg diagonal (show star X.diag = -X.diag by
    funext i
    exact congrArg (fun M : Mat => M i i) hx)

theorem AllEdges.off (he : AllEdges K) (hx : Xᴴ = -X) :
    X - diagonal X.diag ∈ lieAlgebra K := by
  apply he.zero_diag
  · rw [Matrix.conjTranspose_sub, hx, skew_diag hx, neg_sub_neg, neg_sub]
  intro i
  simp

theorem AllEdges.diag (he : AllEdges K) (hx : X ∈ lieAlgebra K) :
    diagonal X.diag ∈ lieAlgebra K := by
  have ht := (lieAlgebra K).sub_mem hx (he.off (mem_lieAlgebra_iff.mp hx).1)
  rwa [sub_sub_cancel] at ht

end

end FTQCLean.AharonovBenOr.PolynomialDensity
