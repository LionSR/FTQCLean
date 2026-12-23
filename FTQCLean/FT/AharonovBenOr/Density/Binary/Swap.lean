/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Density.Binary.Edges
import Mathlib.GroupTheory.Perm.Sign

/-!
# Generating permutations by connected transpositions

The relation of implementing an exchange in a matrix subgroup
is invariant under conjugation by each available permutation.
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

open ReversibleArithmetic

theorem permutation_one : permutation (1 : Equiv.Perm N) = 1 := by
  apply Subtype.ext
  change forwardMatrix (1 : Equiv.Perm N) = 1
  rw [Matrix.ext_iff_mulVec]
  intro v
  rw [forwardMatrix_mulVec, one_mulVec]
  rfl

theorem permutation_mul (e f : Equiv.Perm N) :
    permutation (e * f) = permutation e * permutation f := by
  apply Subtype.ext
  change forwardMatrix (e * f) = forwardMatrix e * forwardMatrix f
  rw [Matrix.ext_iff_mulVec]
  intro v
  rw [← mulVec_mulVec, forwardMatrix_mulVec, forwardMatrix_mulVec, forwardMatrix_mulVec]
  rfl

theorem permutation_inv (e : Equiv.Perm N) : permutation e⁻¹ = (permutation e)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [← permutation_mul, mul_inv_cancel, permutation_one]

def Connected (K : Subgroup Un) (i j : N) := exchange i j ∈ K

namespace Connected

theorem refl (K : Subgroup Un) (i : N) : Connected K i i := by
  rw [Connected, exchange, Equiv.swap_self, show Equiv.refl N = (1 : Equiv.Perm N) from rfl,
    permutation_one]
  exact K.one_mem

theorem symm (h : Connected K i j) : Connected K j i := by
  simpa only [Connected, exchange, Equiv.swap_comm j i] using h

theorem move (h : Connected K i j) {e : Equiv.Perm N} (he : permutation e ∈ K) :
    Connected K (e i) (e j) := by
  rw [Connected, exchange, Equiv.swap_apply_apply, permutation_mul,
    permutation_mul, permutation_inv]
  exact K.mul_mem (K.mul_mem he h) (K.inv_mem he)

theorem trans (hi : Connected K i j) (hj : Connected K j k) : Connected K i k := by
  by_cases h : i = j
  · exact h ▸ hj
  by_cases h' : i = k
  · exact h' ▸ refl K _
  rw [Connected, exchange, Equiv.swap_comm, ← Equiv.swap_mul_swap_mul_swap h h',
    permutation_mul, permutation_mul]
  exact K.mul_mem (K.mul_mem hj hi) hj

theorem all (a : N) (h : ∀ i, Connected K a i) : AllPerm K := by
  intro e
  induction e using Equiv.Perm.swap_induction_on with
  | one => rw [permutation_one]; exact K.one_mem
  | swap_mul f i j _ ih =>
    rw [permutation_mul]
    exact K.mul_mem ((h i).symm.trans (h j)) ih

end Connected

end

end FTQCLean.AharonovBenOr.PolynomialDensity
