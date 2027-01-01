/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.GroupAlgebra.Tricycle.Code

/-!
# Characteristic two and the augmentation map

Facts about rings of characteristic two and about group algebras used by the tricycle code files.
-/

open Finset Matrix Module

namespace Tricycle

section CharTwo

variable {R : Type*} [Ring R]

theorem add_self_of_two_eq_zero (h2 : (2 : R) = 0) (r : R) : r + r = 0 := by
  rw [← two_mul, h2, zero_mul]

theorem eq_of_add_eq_zero_of_two_eq_zero (h2 : (2 : R) = 0) {r s : R} (h : r + s = 0) :
    r = s := by
  rw [eq_neg_of_add_eq_zero_left h, neg_eq_of_add_eq_zero_left (add_self_of_two_eq_zero h2 s)]

/-- Every element of `𝔽₂` is `0` or `1`. -/
theorem f2_eq_zero_or_one (x : F2) : x = 0 ∨ x = 1 :=
  (by decide : ∀ y : F2, y = 0 ∨ y = 1) x

end CharTwo

section Augmentation

variable {K G : Type*} [CommSemiring K] [AddCommMonoid G]

/-- The augmentation `K[G] → K`, the sum of the coefficients. -/
noncomputable def augHom : AddMonoidAlgebra K G →ₐ[K] K := AddMonoidAlgebra.lift K K G 1

@[simp] theorem augHom_single (g : G) (c : K) : augHom (AddMonoidAlgebra.single g c) = c := by
  simp [augHom, AddMonoidAlgebra.lift_single]

theorem augHom_apply [Fintype G] (r : AddMonoidAlgebra K G) : augHom r = ∑ g, r.coeff g := by
  rw [augHom, AddMonoidAlgebra.lift_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp

omit [AddCommMonoid G] in
/-- An element of `K[G]` is the sum of its monomials. -/
theorem sum_single_coeff [Fintype G] (r : AddMonoidAlgebra K G) :
    ∑ g, AddMonoidAlgebra.single g (r.coeff g) = r := by
  have h := AddMonoidAlgebra.sum_coeff_single r
  rwa [Finsupp.sum_fintype _ _ (fun _ => by simp)] at h

/-- The product in `K[G]` is convolution. -/
theorem coeff_mul_sub {K G : Type*} [CommSemiring K] [AddCommGroup G] [Fintype G]
    (r s : AddMonoidAlgebra K G) (x : G) :
    (r * s).coeff x = ∑ y, r.coeff y * s.coeff (x - y) := by
  conv_lhs => rw [← sum_single_coeff r, Finset.sum_mul]
  simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    AddMonoidAlgebra.coeff_single_mul_apply, neg_add_eq_sub]

end Augmentation

section GroupAlgebraF2

variable {G : Type*} [AddCommGroup G]

/-- Characteristic 2 of `AddMonoidAlgebra F2 G`. -/
theorem two_eq_zero_addMonoidAlgebra : (2 : AddMonoidAlgebra F2 G) = 0 := by
  have h11 : (2 : AddMonoidAlgebra F2 G) = 1 + 1 := one_add_one_eq_two.symm
  rw [h11]
  ext g
  simp [F2.add_self]

theorem add_self_addMonoidAlgebra (r : AddMonoidAlgebra F2 G) : r + r = 0 :=
  add_self_of_two_eq_zero two_eq_zero_addMonoidAlgebra r

theorem eq_of_add_eq_zero_addMonoidAlgebra {r s : AddMonoidAlgebra F2 G} (h : r + s = 0) :
    r = s :=
  eq_of_add_eq_zero_of_two_eq_zero two_eq_zero_addMonoidAlgebra h

end GroupAlgebraF2

/-- The Frobenius identity in characteristic two. -/
theorem pow_two_pow_add_charTwo {R : Type*} [CommRing R] (h2 : (2 : R) = 0)
    (a b : R) (e : ℕ) : (a + b) ^ (2 ^ e) = a ^ (2 ^ e) + b ^ (2 ^ e) := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, pow_mul, pow_mul, pow_mul, ih]
    grind

end Tricycle
