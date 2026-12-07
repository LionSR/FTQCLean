/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import FTQCLean.Binary.F2

/-!
# The binary symplectic space

For a finite set `ι` of qubits, `Symp ι` is the space `F2 ^ ι × F2 ^ ι` of pairs `(x | z)` of
binary vectors, written as functions on `ι ⊕ ι` with the left summand the `x` part. It carries
the symplectic form `(x₁ | z₁) ⊙ (x₂ | z₂) = x₁ · z₂ + x₂ · z₁`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 7 May
2024), Section 3.5, Definitions 3.11 to 3.13, pp. 56–57.

## Main definitions

* `Symp ι`: the space `ι ⊕ ι → F2`.
* `Symp.x`, `Symp.z`: the two halves of a vector, as linear maps.
* `Symp.mk`: the vector `(x | z)`.
* `Symp.form`: the symplectic form (Gottesman, Definition 3.12).
* `Symp.dual`: the dual `V^⊥` of a subspace with respect to the form (Gottesman,
  Definition 3.13).

## Main statements

* `Symp.form_self`: the form is alternating.
* `Symp.form_comm`: the form is symmetric (the field has characteristic two).
-/

open Matrix

/-- The binary symplectic space on the qubits `ι`: pairs `(x | z)` of binary vectors, written as
functions on `ι ⊕ ι` whose left summand is the `x` part (Gottesman, Definition 3.11, p. 56). -/
abbrev Symp (ι : Type*) : Type _ := ι ⊕ ι → F2

namespace Symp

variable {ι : Type*}

/-- The `x` part of a symplectic vector, as a linear map. -/
def x : Symp ι →ₗ[F2] (ι → F2) := LinearMap.funLeft F2 F2 Sum.inl

/-- The `z` part of a symplectic vector, as a linear map. -/
def z : Symp ι →ₗ[F2] (ι → F2) := LinearMap.funLeft F2 F2 Sum.inr

/-- The symplectic vector `(x | z)` with the given two halves. -/
def mk (a b : ι → F2) : Symp ι := Sum.elim a b

@[simp] theorem x_apply (v : Symp ι) (j : ι) : x v j = v (Sum.inl j) := rfl

@[simp] theorem z_apply (v : Symp ι) (j : ι) : z v j = v (Sum.inr j) := rfl

@[simp] theorem x_mk (a b : ι → F2) : x (mk a b) = a := rfl

@[simp] theorem z_mk (a b : ι → F2) : z (mk a b) = b := rfl

@[simp] theorem mk_x_z (v : Symp ι) : mk (x v) (z v) = v := by
  funext j; cases j <;> rfl

/-- Two symplectic vectors are equal when their `x` parts and their `z` parts agree. -/
theorem ext_xz {v w : Symp ι} (hx : x v = x w) (hz : z v = z w) : v = w := by
  rw [← mk_x_z v, ← mk_x_z w, hx, hz]

@[simp] theorem mk_add (a b a' b' : ι → F2) : mk (a + a') (b + b') = mk a b + mk a' b' := by
  funext j; cases j <;> rfl

@[simp] theorem mk_zero : mk (0 : ι → F2) 0 = 0 := by
  funext j; cases j <;> rfl

variable [Fintype ι]

/-- The symplectic form `(x₁ | z₁) ⊙ (x₂ | z₂) = x₁ · z₂ + x₂ · z₁` on `Symp ι`
(Gottesman, Definition 3.12, p. 56). -/
def form : LinearMap.BilinForm F2 (Symp ι) :=
  LinearMap.mk₂ F2 (fun v w => x v ⬝ᵥ z w + x w ⬝ᵥ z v)
    (fun v v' w => by simp only [map_add, add_dotProduct, dotProduct_add]; abel)
    (fun c v w => by simp only [map_smul, smul_dotProduct, dotProduct_smul, smul_add])
    (fun v w w' => by simp only [map_add, add_dotProduct, dotProduct_add]; abel)
    (fun c v w => by simp only [map_smul, smul_dotProduct, dotProduct_smul, smul_add])

theorem form_apply (v w : Symp ι) : form v w = x v ⬝ᵥ z w + x w ⬝ᵥ z v := rfl

@[simp] theorem form_mk (a b a' b' : ι → F2) : form (mk a b) (mk a' b') = a ⬝ᵥ b' + a' ⬝ᵥ b :=
  rfl

/-- The symplectic form is alternating: `v ⊙ v = 0`. -/
@[simp] theorem form_self (v : Symp ι) : form v v = 0 := by
  rw [form_apply]; exact CharTwo.add_self_eq_zero _

/-- The symplectic form is symmetric, because the field has characteristic two. -/
theorem form_comm (v w : Symp ι) : form v w = form w v := by
  rw [form_apply, form_apply, add_comm]

/-- The symplectic form is a symmetric bilinear form. -/
theorem form_isSymm : (form (ι := ι)).IsSymm :=
  ⟨form_comm⟩

/-- The symplectic form is an alternating bilinear form. -/
theorem form_isAlt : (form (ι := ι)).IsAlt :=
  form_self

/-- The dual `V^⊥ = {w | ∀ v ∈ V, v ⊙ w = 0}` of a subspace of `Symp ι` with respect to the
symplectic form (Gottesman, Definition 3.13, p. 57). -/
def dual (V : Submodule F2 (Symp ι)) : Submodule F2 (Symp ι) :=
  LinearMap.BilinForm.orthogonal form V

theorem mem_dual {V : Submodule F2 (Symp ι)} {w : Symp ι} :
    w ∈ dual V ↔ ∀ v ∈ V, form v w = 0 :=
  LinearMap.BilinForm.mem_orthogonal_iff

end Symp
