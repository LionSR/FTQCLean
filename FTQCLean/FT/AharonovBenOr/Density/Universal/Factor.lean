/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Density.Polynomial.Generators

/-!
# A local matrix algebra on a chosen tensor factor

The identification of the full register with the local and idle wires
is explicit. Reindexing in both directions uses the same permutation.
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

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (e : N ≃ A × B)

local notation "MA" => Matrix A A ℂ
local notation "MB" => Matrix B B ℂ
local notation "UA" => Matrix.unitaryGroup A ℂ

def factor (e : N ≃ A × B) : MA →ₐ[ℂ] Mat where
  toFun X := (X ⊗ₖ (1 : MB)).submatrix e e
  map_add' X Y := by rw [add_kronecker]; rfl
  map_zero' := by rw [zero_kronecker]; rfl
  map_one' := by rw [one_kronecker_one, submatrix_one_equiv]
  map_mul' X Y := by rw [submatrix_mul_equiv, ← mul_kronecker_mul, one_mul]
  commutes' z := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_kronecker,
      one_kronecker_one]
    change z • (1 : Matrix (A × B) (A × B) ℂ).submatrix e e = _
    rw [submatrix_one_equiv]

theorem factor_entry (X : MA) (u v : N) :
    factor e X u v =
      if (e u).2 = (e v).2 then X (e u).1 (e v).1 else 0 := by
  change ((X ⊗ₖ (1 : MB)).submatrix e e) u v = _
  simp [kroneckerMap_apply, Matrix.one_apply]

theorem factor_star (X : MA) : (factor e X)ᴴ = factor e Xᴴ := by
  ext u v
  by_cases h : (e u).2 = (e v).2
  · simp [Matrix.conjTranspose_apply, factor_entry, h]
  simp [Matrix.conjTranspose_apply, factor_entry, h, Ne.symm h]

theorem factor_continuous : Continuous (factor e) :=
  (factor e).toLinearMap.continuous_of_finiteDimensional

theorem factor_real (s : ℝ) (X : MA) : factor e (s • X) = s • factor e X := by
  ext u v
  simp [factor_entry]

theorem factor_exp (X : MA) :
    factor e (NormedSpace.exp X) = NormedSpace.exp (factor e X) := by
  have _ : CompleteSpace MA := FiniteDimensional.completeSpace ℂ MA
  apply NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) (factor e) (factor_continuous e) X
  rw [NormedSpace.expSeries_radius_eq_top]
  exact edist_lt_top _ _

def located (e : N ≃ A × B) : UA →* Un where
  toFun g := ⟨factor e g.val, by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    rw [factor_star, ← map_mul, conjTranspose_mul_self' g.property, map_one]⟩
  map_one' := Subtype.ext (map_one (factor e))
  map_mul' g h := Subtype.ext (map_mul (factor e) g.val h.val)

theorem located_continuous : Continuous (located e) :=
  ((factor_continuous e).comp continuous_subtypeVal).subtype_mk _

end

end FTQCLean.AharonovBenOr.PolynomialDensity
