/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Density.Polynomial.Order
import FTQCLean.FT.AharonovBenOr.Network.Induction.Monomial

/-!
# Exchange of two basis words as a reflection

Its direction is the difference of two standard columns. No
choice of an orthonormal basis for their span is necessary.
-/

open scoped Kronecker
open Matrix Finset ClosedSubgroupTangent

namespace FTQCLean.AharonovBenOr.PolynomialDensity

noncomputable section

variable {N : Type} [Fintype N] [DecidableEq N]

local notation "Mat" => Matrix N N ℂ
local notation "Un" => Matrix.unitaryGroup N ℂ

variable {K : Subgroup (Matrix.unitaryGroup N ℂ)} {a b i j : N}

open ReversibleArithmetic LevelReduction

def permutation (e : Equiv.Perm N) : Un :=
  ⟨forwardMatrix e, Matrix.mem_unitaryGroup_iff'.mpr (forward_gram e)⟩

def exchange (a b : N) : Un := permutation (Equiv.swap a b)

def direction (a b : N) : N → ℂ := Pi.single a 1 - Pi.single b 1
def gap (a b : N) (v : N → ℂ) := v a - v b

omit [Fintype N] in
theorem gap_direction (h : a ≠ b) : gap a b (direction a b) = 2 := by
  simp [gap, direction, h, h.symm]
  norm_num

theorem exchange_apply (v : N → ℂ) :
    (exchange a b : Mat) *ᵥ v = fun i => v (Equiv.swap a b i) := by
  rw [exchange, permutation]
  exact (forwardMatrix_mulVec _ _).trans (by simp)

theorem exchange_twice (a b : N) : exchange a b * exchange a b = 1 := by
  apply Subtype.ext
  change (exchange a b : Mat) * (exchange a b : Mat) = 1
  rw [Matrix.ext_iff_mulVec]
  intro v
  rw [← mulVec_mulVec, exchange_apply, exchange_apply, one_mulVec]
  exact funext fun i => congrArg v (Equiv.swap_apply_self _ _ _)

theorem exchange_inv (a b : N) : (exchange a b)⁻¹ = exchange a b :=
  inv_eq_of_mul_eq_one_right (exchange_twice a b)

theorem reflect (h : a ≠ b) (v : N → ℂ) :
    (exchange a b : Mat) *ᵥ v = v - gap a b v • direction a b := by
  rw [exchange_apply]
  funext i
  by_cases hi : i = a
  · subst i
    simp [gap, direction, h]
  by_cases hj : i = b
  · subst i
    simp [gap, direction, h.symm]
  simp [direction, Equiv.swap_apply_of_ne_of_ne hi hj, hi, hj]

theorem gap_mul (M : Mat) (a b : N) :
    gap a b (M *ᵥ direction a b) = M a a - M a b - (M b a - M b b) := by
  simp [gap, direction, mulVec_sub]

end

end FTQCLean.AharonovBenOr.PolynomialDensity
