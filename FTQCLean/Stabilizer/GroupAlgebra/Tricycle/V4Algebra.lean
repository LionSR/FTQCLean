/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.GroupAlgebra.Tricycle.Blocks

/-!
# The group algebra of the Klein four-group

`K[ℤ₂ × ℤ₂]` in coordinates.
-/

open Finset Matrix Module

namespace Tricycle

/-- The Klein four-group `ℤ₂ × ℤ₂`. -/
abbrev V4 := ZMod 2 × ZMod 2

/-- Every element of `ℤ₂ × ℤ₂` has order at most two. -/
theorem v4_add_self (v : V4) : v + v = 0 := by
  revert v; decide

/-- The element of `K[V₄]` with coefficients `x` at `(0,0)`, `(1,0)`, `(0,1)`, `(1,1)`. -/
noncomputable def v4Alg {K : Type*} [CommSemiring K] (x : K × K × K × K) :
    AddMonoidAlgebra K V4 :=
  AddMonoidAlgebra.single (0, 0) x.1 + AddMonoidAlgebra.single (1, 0) x.2.1 +
    AddMonoidAlgebra.single (0, 1) x.2.2.1 + AddMonoidAlgebra.single (1, 1) x.2.2.2

/-- The convolution of `ℤ₂ × ℤ₂` on coefficient tuples. -/
def v4Conv {K : Type*} [CommSemiring K] (x y : K × K × K × K) : K × K × K × K :=
  (x.1 * y.1 + x.2.1 * y.2.1 + x.2.2.1 * y.2.2.1 + x.2.2.2 * y.2.2.2,
    x.1 * y.2.1 + x.2.1 * y.1 + x.2.2.1 * y.2.2.2 + x.2.2.2 * y.2.2.1,
    x.1 * y.2.2.1 + x.2.1 * y.2.2.2 + x.2.2.1 * y.1 + x.2.2.2 * y.2.1,
    x.1 * y.2.2.2 + x.2.1 * y.2.2.1 + x.2.2.1 * y.2.1 + x.2.2.2 * y.1)

theorem v4Alg_coeffs {K : Type*} [CommSemiring K] (r : AddMonoidAlgebra K V4) :
    v4Alg (r.coeff (0, 0), r.coeff (1, 0), r.coeff (0, 1), r.coeff (1, 1)) = r := by
  conv_rhs => rw [← sum_single_coeff r]
  have hu : (Finset.univ : Finset V4) = {(0, 0), (1, 0), (0, 1), (1, 1)} := by decide
  rw [v4Alg, hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [add_assoc]

theorem exists_v4Alg_eq {K : Type*} [CommSemiring K] (r : AddMonoidAlgebra K V4) :
    ∃ x, v4Alg x = r :=
  ⟨_, v4Alg_coeffs r⟩

theorem v4Alg_mul {K : Type*} [CommSemiring K] (x y : K × K × K × K) :
    v4Alg x * v4Alg y = v4Alg (v4Conv x y) := by
  have h : (1 : ZMod 2) + 1 = 0 := by decide
  simp only [v4Alg, v4Conv, add_mul, mul_add, AddMonoidAlgebra.single_mul_single, Prod.mk_add_mk,
    add_zero, zero_add, h, AddMonoidAlgebra.single_add]
  abel

theorem augHom_v4Alg {K : Type*} [CommSemiring K] (x : K × K × K × K) :
    augHom (v4Alg x) = x.1 + x.2.1 + x.2.2.1 + x.2.2.2 := by
  simp only [v4Alg, map_add, augHom_single]

section Coefficients

variable {K : Type*} [CommSemiring K] (x : K × K × K × K) (c : K)

@[simp] theorem coeff_v4Alg_00 : (v4Alg x).coeff (0, 0) = x.1 := by
  simp +decide [v4Alg, AddMonoidAlgebra.coeff_single]

@[simp] theorem coeff_v4Alg_10 : (v4Alg x).coeff (1, 0) = x.2.1 := by
  simp +decide [v4Alg, AddMonoidAlgebra.coeff_single]

@[simp] theorem coeff_v4Alg_01 : (v4Alg x).coeff (0, 1) = x.2.2.1 := by
  simp +decide [v4Alg, AddMonoidAlgebra.coeff_single]

@[simp] theorem coeff_v4Alg_11 : (v4Alg x).coeff (1, 1) = x.2.2.2 := by
  simp +decide [v4Alg, AddMonoidAlgebra.coeff_single]

theorem single_eq_v4Alg : AddMonoidAlgebra.single ((0 : ZMod 2), (0 : ZMod 2)) c =
    v4Alg (c, 0, 0, 0) := by
  simp [v4Alg]

theorem v4Alg_add (y : K × K × K × K) : v4Alg (x + y) = v4Alg x + v4Alg y := by
  simp only [v4Alg, Prod.fst_add, Prod.snd_add, AddMonoidAlgebra.single_add]
  abel

theorem smul_v4Alg : c • v4Alg x = v4Alg (c • x) := by
  simp [v4Alg, smul_add, AddMonoidAlgebra.smul_single]

@[simp] theorem v4Alg_zero : v4Alg (0 : K × K × K × K) = 0 := by
  simp [v4Alg]

end Coefficients

theorem v4Alg_injective {K : Type*} [CommSemiring K] :
    Function.Injective (v4Alg (K := K)) := by
  refine Function.LeftInverse.injective
    (g := fun r => (r.coeff (0, 0), r.coeff (1, 0), r.coeff (0, 1), r.coeff (1, 1))) fun x => ?_
  simp

/-- The four elements of `ℤ₂ × ℤ₂`. -/
theorem v4_cases (v : V4) :
    v = (0, 0) ∨ v = (1, 0) ∨ v = (0, 1) ∨ v = (1, 1) := by
  revert v; decide

/-- A sum over `ℤ₂ × ℤ₂`. -/
theorem sum_v4 {M : Type*} [AddCommMonoid M] (f : V4 → M) :
    ∑ v : V4, f v = f (0, 0) + f (1, 0) + f (0, 1) + f (1, 1) := by
  have hu : (Finset.univ : Finset V4) = {(0, 0), (1, 0), (0, 1), (1, 1)} := by decide
  rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  abel

/-- The product of `K[V₄]` as a convolution. -/
theorem coeff_mul_v4 {K : Type*} [CommRing K] (r s : AddMonoidAlgebra K V4) (v : V4) :
    (r * s).coeff v = ∑ x : V4, r.coeff x * s.coeff (v + x) := by
  rw [coeff_mul_sub]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [sub_eq_add_neg, neg_eq_of_add_eq_zero_left (v4_add_self x)]

/-- The augmentation of `K[V₄]`. -/
theorem augHom_v4 {K : Type*} [CommRing K] (r : AddMonoidAlgebra K V4) :
    augHom r = r.coeff (0, 0) + r.coeff (1, 0) + r.coeff (0, 1) + r.coeff (1, 1) := by
  rw [augHom_apply, sum_v4]

end Tricycle
