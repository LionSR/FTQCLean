/-
Copyright (c) 2027 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Symplectic.Basic

/-!
# Symplectic vectors as pairs of vectors and as words of site pairs

`Symp ι K` is `ι ⊕ ι → K`. Many developments carry the same data as a pair `(x, z)` of vectors
`ι → K` or as a word `ι → K × K` of single-site pairs, and convert by hand. This file gives the
two identifications once, as linear equivalences, and writes the symplectic form through them.

## Main definitions

* `Symp.equivProd`: `Symp ι K ≃ₗ[K] (ι → K) × (ι → K)`, `v ↦ (x v, z v)`.
* `Symp.equivPi`: `Symp ι K ≃ₗ[K] (ι → K × K)`, `v ↦ (i ↦ (x v i, z v i))`.

## Main statements

* `Symp.form_equivProd_symm`: the form on pairs, `ω((a, b), (a', b')) = b ⬝ᵥ a' - a ⬝ᵥ b'`.
* `Symp.form_equivPi_symm`: the form as a sum over the sites of the single-site forms.
-/

namespace Symp

variable {ι K : Type*} [CommRing K]

/-- **A symplectic vector is a pair of vectors**: its `X` part and its `Z` part. -/
def equivProd : Symp ι K ≃ₗ[K] (ι → K) × (ι → K) where
  toFun v := (x v, z v)
  invFun p := mk p.1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := mk_x_z v
  right_inv _ := rfl

@[simp] theorem equivProd_apply (v : Symp ι K) : equivProd v = (x v, z v) := rfl

@[simp] theorem equivProd_symm_apply (p : (ι → K) × (ι → K)) :
    equivProd.symm p = mk p.1 p.2 := rfl

theorem equivProd_mk (a b : ι → K) : equivProd (mk a b) = (a, b) := rfl

variable (ι K) in
/-- **A symplectic vector is a word of single-site pairs** `(x i, z i)`. -/
def equivPi : Symp ι K ≃ₗ[K] (ι → K × K) where
  toFun v i := (v (Sum.inl i), v (Sum.inr i))
  invFun f := mk (fun i => (f i).1) (fun i => (f i).2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := funext fun j => by cases j <;> rfl
  right_inv _ := rfl

@[simp] theorem equivPi_apply (v : Symp ι K) (i : ι) :
    equivPi ι K v i = (x v i, z v i) := rfl

@[simp] theorem equivPi_symm_apply (f : ι → K × K) :
    (equivPi ι K).symm f = mk (fun i => (f i).1) (fun i => (f i).2) := rfl

/-- The two identifications differ by exchanging the product and the function type. -/
theorem equivPi_apply_eq (v : Symp ι K) (i : ι) :
    equivPi ι K v i = ((equivProd v).1 i, (equivProd v).2 i) := rfl

variable [Fintype ι]

/-- **The symplectic form on pairs** of vectors. -/
theorem form_equivProd_symm (p q : (ι → K) × (ι → K)) :
    form (equivProd.symm p) (equivProd.symm q) = p.2 ⬝ᵥ q.1 - p.1 ⬝ᵥ q.2 := rfl

/-- **The symplectic form as a sum over the sites** of the single-site forms
`(a, b), (a', b') ↦ b a' - a b'`. -/
theorem form_equivPi_symm (f g : ι → K × K) :
    form ((equivPi ι K).symm f) ((equivPi ι K).symm g) =
      ∑ i, ((f i).2 * (g i).1 - (f i).1 * (g i).2) := by
  rw [equivPi_symm_apply, equivPi_symm_apply, form_mk, Finset.sum_sub_distrib]
  rfl

end Symp
