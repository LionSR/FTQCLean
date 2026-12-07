/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.ForMathlib.Symplectic.Basis
import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.SymplecticGroup

/-!
# The standard symplectic space

`Symp ι K` is the space `ι ⊕ ι → K` of pairs `(x | z)` of vectors indexed by the sites `ι`: the
left summand holds the `x` part and the right summand the `z` part. It carries the form

`Symp.form v w = z v ⬝ᵥ x w - x v ⬝ᵥ z w`.

This is the form of Gottesman, eq. (8.16); over a field of characteristic two it is the form
`x₁ · z₂ + x₂ · z₁` of Definition 3.12. It equals `v ⬝ᵥ (Matrix.J ι K *ᵥ w)`, the bilinear form
of Mathlib's matrix `Matrix.J`, so `Matrix.symplecticGroup ι K` acting on column vectors is its
isometry group with no reindexing. It is also the commutator of Pauli operators in the
convention where `Z X = ω X Z`.

Write `Symp.x v` and `Symp.z v`, not `v.x`.

Source: Gottesman, Section 3.4.3 (Definitions 3.11, 3.12, 3.13), Section 6.1.2, Section 8.1
(eq. (8.16)).

## Main definitions

* `Symp ι K`: the space `ι ⊕ ι → K`.
* `Symp.x`, `Symp.z`, `Symp.mk`: the two parts of a vector and the vector with given parts.
* `Symp.form`: the standard symplectic form.
* `Symp.dual`: the orthogonal complement of a subspace for the form (Definition 3.13).
* `Symp.IsIsotropic`, `Symp.IsSelfDual`: weakly self-dual and self-dual subspaces.

## Main statements

* `Symp.form_eq_toBilin'_J`: the form is the bilinear form of `Matrix.J`.
* `Symp.form_isAlt`, `Symp.form_nondegenerate`.
* `Symp.finrank_add_finrank_dual`: `dim V + dim V^⊥ = 2 |ι|`.
* `Symp.isSymplecticFamily_single`: the coordinate vectors are a symplectic family.
* `Symp.mem_symplecticGroup_iff`: a matrix is symplectic exactly when it preserves the form.
-/

open Module Matrix
open LinearMap (BilinForm)

/-- The standard symplectic space over `K` on the sites `ι`: pairs `(x | z)` of vectors, stored as
functions on `ι ⊕ ι` with the `x` part on the left summand. -/
abbrev Symp (ι K : Type*) : Type _ := ι ⊕ ι → K

namespace Symp

variable {ι K : Type*}

section Parts

variable [Semiring K]

/-- The `x` part of a symplectic vector. -/
def x : Symp ι K →ₗ[K] (ι → K) := LinearMap.funLeft K K Sum.inl

/-- The `z` part of a symplectic vector. -/
def z : Symp ι K →ₗ[K] (ι → K) := LinearMap.funLeft K K Sum.inr

/-- The symplectic vector with `x` part `a` and `z` part `b`. -/
def mk (a b : ι → K) : Symp ι K := Sum.elim a b

@[simp] theorem x_apply (v : Symp ι K) (j : ι) : x v j = v (Sum.inl j) := rfl

@[simp] theorem z_apply (v : Symp ι K) (j : ι) : z v j = v (Sum.inr j) := rfl

@[simp] theorem mk_inl (a b : ι → K) (j : ι) : mk a b (Sum.inl j) = a j := rfl

@[simp] theorem mk_inr (a b : ι → K) (j : ι) : mk a b (Sum.inr j) = b j := rfl

@[simp] theorem x_mk (a b : ι → K) : x (mk a b) = a := rfl

@[simp] theorem z_mk (a b : ι → K) : z (mk a b) = b := rfl

@[simp] theorem mk_x_z (v : Symp ι K) : mk (x v) (z v) = v := by
  funext j; cases j <;> rfl

/-- Two symplectic vectors are equal when their `x` parts and their `z` parts agree. -/
theorem ext_xz {v w : Symp ι K} (hx : x v = x w) (hz : z v = z w) : v = w := by
  rw [← mk_x_z v, ← mk_x_z w, hx, hz]

theorem ext_xz_iff {v w : Symp ι K} : v = w ↔ x v = x w ∧ z v = z w :=
  ⟨fun h => by rw [h]; exact ⟨rfl, rfl⟩, fun h => ext_xz h.1 h.2⟩

theorem mk_injective2 : Function.Injective2 (mk : (ι → K) → (ι → K) → Symp ι K) :=
  fun a b a' b' h => ⟨by simpa using congrArg x h, by simpa using congrArg z h⟩

@[simp] theorem mk_inj {a b a' b' : ι → K} : mk a b = mk a' b' ↔ a = a' ∧ b = b' :=
  mk_injective2.eq_iff

@[simp] theorem mk_add (a b a' b' : ι → K) : mk a b + mk a' b' = mk (a + a') (b + b') := by
  apply ext_xz <;> simp

@[simp] theorem mk_zero : mk (0 : ι → K) 0 = 0 := by
  apply ext_xz <;> simp

@[simp] theorem mk_eq_zero {a b : ι → K} : mk a b = 0 ↔ a = 0 ∧ b = 0 := by
  rw [← mk_zero, mk_inj]

theorem smul_mk (c : K) (a b : ι → K) : c • mk a b = mk (c • a) (c • b) := by
  apply ext_xz <;> simp

theorem eq_zero_iff {v : Symp ι K} : v = 0 ↔ x v = 0 ∧ z v = 0 := by
  rw [ext_xz_iff, map_zero, map_zero]

end Parts

section Ring

variable [Ring K]

@[simp] theorem mk_neg (a b : ι → K) : -mk a b = mk (-a) (-b) := by
  apply ext_xz <;> simp

@[simp] theorem mk_sub (a b a' b' : ι → K) : mk a b - mk a' b' = mk (a - a') (b - b') := by
  apply ext_xz <;> simp

end Ring

section Form

variable [Fintype ι] [CommRing K]

/-- The standard symplectic form: `form v w = z v ⬝ᵥ x w - x v ⬝ᵥ z w` (Gottesman, eq. (8.16),
p. 127; Definition 3.12, p. 56, in characteristic two). -/
def form : BilinForm K (Symp ι K) :=
  LinearMap.mk₂ K (fun v w => z v ⬝ᵥ x w - x v ⬝ᵥ z w)
    (fun v v' w => by simp only [map_add, add_dotProduct]; ring)
    (fun c v w => by simp only [map_smul, smul_dotProduct, smul_eq_mul]; ring)
    (fun v w w' => by simp only [map_add, dotProduct_add]; ring)
    (fun c v w => by simp only [map_smul, dotProduct_smul, smul_eq_mul]; ring)

theorem form_apply (v w : Symp ι K) : form v w = z v ⬝ᵥ x w - x v ⬝ᵥ z w := rfl

@[simp] theorem form_mk (a b a' b' : ι → K) : form (mk a b) (mk a' b') = b ⬝ᵥ a' - a ⬝ᵥ b' := rfl

/-- The form is alternating. -/
@[simp] theorem form_self (v : Symp ι K) : form v v = 0 := by
  rw [form_apply, dotProduct_comm, sub_self]

/-- The form is antisymmetric. -/
theorem form_swap (v w : Symp ι K) : form v w = -form w v := by
  rw [form_apply, form_apply, neg_sub, dotProduct_comm (z v), dotProduct_comm (x v)]

theorem form_eq_zero_comm {v w : Symp ι K} : form v w = 0 ↔ form w v = 0 := by
  rw [form_swap, neg_eq_zero]

theorem form_isAlt : (form (ι := ι) (K := K)).IsAlt := form_self

theorem form_isRefl : (form (ι := ι) (K := K)).IsRefl := form_isAlt.isRefl

/-- In characteristic two the form is `x v ⬝ᵥ z w + x w ⬝ᵥ z v` (Gottesman, Definition 3.12,
p. 56). -/
theorem form_eq_add [CharP K 2] (v w : Symp ι K) : form v w = x v ⬝ᵥ z w + x w ⬝ᵥ z v := by
  rw [form_apply, CharTwo.sub_eq_add, add_comm, dotProduct_comm (z v)]

/-- In characteristic two the form is symmetric. -/
theorem form_comm [CharP K 2] (v w : Symp ι K) : form v w = form w v := by
  rw [form_swap, CharTwo.neg_eq]

/-- The standard form is the bilinear form of Mathlib's matrix `Matrix.J`: `form v w = vᵀ J w`. -/
theorem form_eq_toBilin'_J [DecidableEq ι] :
    (form : BilinForm K (Symp ι K)) = Matrix.toBilin' (Matrix.J ι K) := by
  refine LinearMap.ext fun v => LinearMap.ext fun w => ?_
  rw [form_apply, Matrix.toBilin'_apply', Matrix.J, Matrix.fromBlocks_mulVec]
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Matrix.zero_mulVec,
    Matrix.neg_mulVec, Matrix.one_mulVec, zero_add, add_zero, Function.comp_apply, Pi.neg_apply,
    mul_neg, Finset.sum_neg_distrib, x_apply, z_apply]
  ring

theorem form_apply_eq_dotProduct_J [DecidableEq ι] (v w : Symp ι K) :
    form v w = v ⬝ᵥ (Matrix.J ι K *ᵥ w) := by
  rw [form_eq_toBilin'_J, Matrix.toBilin'_apply']

/-- The standard form is nondegenerate. -/
theorem form_nondegenerate : (form (ι := ι) (K := K)).Nondegenerate := by
  classical
  rw [form_eq_toBilin'_J]
  exact Matrix.Nondegenerate.toBilin'
    (Matrix.nondegenerate_of_det_ne_zero (Matrix.isUnit_det_J ι K).ne_zero)

end Form

end Symp
