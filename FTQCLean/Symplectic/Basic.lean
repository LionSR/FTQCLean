/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Symplectic.Basis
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

/-- The symplectic vector with `x` part `a` and `z` part `b`. -/
def mk (a b : ι → K) : Symp ι K := Sum.elim a b

@[simp] theorem mk_inl (a b : ι → K) (j : ι) : mk a b (Sum.inl j) = a j := rfl

@[simp] theorem mk_inr (a b : ι → K) (j : ι) : mk a b (Sum.inr j) = b j := rfl

section Parts

variable [Semiring K]

/-- The `x` part of a symplectic vector. -/
def x : Symp ι K →ₗ[K] (ι → K) := LinearMap.funLeft K K Sum.inl

/-- The `z` part of a symplectic vector. -/
def z : Symp ι K →ₗ[K] (ι → K) := LinearMap.funLeft K K Sum.inr

@[simp] theorem x_apply (v : Symp ι K) (j : ι) : x v j = v (Sum.inl j) := rfl

@[simp] theorem z_apply (v : Symp ι K) (j : ι) : z v j = v (Sum.inr j) := rfl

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

/-- The coordinate vector with a one in the `x` part at the site `j`: the Pauli `X` on `j`. -/
def eX [DecidableEq ι] (j : ι) : Symp ι K := mk (Pi.single j 1) 0

/-- The coordinate vector with a one in the `z` part at the site `j`: the Pauli `Z` on `j`. -/
def eZ [DecidableEq ι] (j : ι) : Symp ι K := mk 0 (Pi.single j 1)

/-- The action of the controlled-NOT with control `c` and target `t` on Pauli classes: `x_c` is
added to `x_t` and `z_t` to `z_c` (Gottesman, Table 6.1 and eq. (6.12)). -/
def cnotAct [DecidableEq ι] (c t : ι) (v : Symp ι K) : Symp ι K :=
  mk (Function.update (x v) t (x v t + x v c)) (Function.update (z v) c (z v c + z v t))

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

/-- The standard form is nondegenerate, over any commutative ring. -/
theorem form_nondegenerate : (form (ι := ι) (K := K)).Nondegenerate := by
  classical
  have hl : ∀ v : Symp ι K, (∀ w, form v w = 0) → v = 0 := by
    intro v hv
    apply ext_xz <;> funext j
    · simpa [form_apply] using hv (mk 0 (Pi.single j 1))
    · simpa [form_apply] using hv (mk (Pi.single j 1) 0)
  exact ⟨hl, fun w hw => hl w fun v => form_eq_zero_comm.1 (hw v)⟩

/-- A matrix belongs to Mathlib's symplectic group exactly when its action on column vectors
preserves the standard form (Gottesman, eq. (6.54), p. 99, for column vectors). -/
theorem mem_symplecticGroup_iff [DecidableEq ι] (A : Matrix (ι ⊕ ι) (ι ⊕ ι) K) :
    A ∈ Matrix.symplecticGroup ι K ↔ ∀ v w : Symp ι K, form (A *ᵥ v) (A *ᵥ w) = form v w := by
  rw [SymplecticGroup.mem_iff']
  simp only [form_apply_eq_dotProduct_J]
  constructor
  · intro h v w
    rw [Matrix.mulVec_mulVec, dotProduct_mulVec, vecMul_mulVec, ← dotProduct_mulVec,
      ← Matrix.mul_assoc, h]
  · intro h
    ext i j
    have := h (Pi.single i 1) (Pi.single j 1)
    rw [Matrix.mulVec_mulVec, dotProduct_mulVec, vecMul_mulVec, ← dotProduct_mulVec,
      ← Matrix.mul_assoc] at this
    simpa using this

end Form

section Dual

variable [Fintype ι] [Field K]

/-- The dual of a subspace of the symplectic space: the vectors orthogonal to all of it for the
standard form (Gottesman, Definition 3.13, p. 57). -/
def dual (V : Submodule K (Symp ι K)) : Submodule K (Symp ι K) :=
  form.orthogonal V

theorem mem_dual {V : Submodule K (Symp ι K)} {w : Symp ι K} :
    w ∈ dual V ↔ ∀ v ∈ V, form v w = 0 :=
  Iff.rfl

/-- A vector is in the dual of a span if it is orthogonal to the spanning vectors. -/
theorem mem_dual_span {S : Set (Symp ι K)} {w : Symp ι K} :
    w ∈ dual (Submodule.span K S) ↔ ∀ v ∈ S, form v w = 0 :=
  Submodule.mem_orthogonalBilin_span

/-- The span of pairwise orthogonal vectors is isotropic. -/
theorem span_range_le_dual {κ : Type*} {S : κ → Symp ι K} (h : ∀ i j, form (S i) (S j) = 0) :
    Submodule.span K (Set.range S) ≤ dual (Submodule.span K (Set.range S)) := by
  rw [Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  exact mem_dual_span.2 (Set.forall_mem_range.2 fun i => h i j)

theorem mem_dual' {V : Submodule K (Symp ι K)} {w : Symp ι K} :
    w ∈ dual V ↔ ∀ v ∈ V, form w v = 0 :=
  forall₂_congr fun _ _ => form_eq_zero_comm

/-- A subspace is isotropic, or weakly self-dual, when it lies in its dual (Gottesman,
Definition 3.13, p. 57). -/
def IsIsotropic (V : Submodule K (Symp ι K)) : Prop :=
  form.IsTotallyIsotropic V

/-- A subspace is self-dual when it equals its dual (Gottesman, Definition 3.13, p. 57). -/
def IsSelfDual (V : Submodule K (Symp ι K)) : Prop :=
  form.IsLagrangian V

theorem isIsotropic_iff_le_dual {V : Submodule K (Symp ι K)} : IsIsotropic V ↔ V ≤ dual V :=
  Iff.rfl

theorem isIsotropic_iff {V : Submodule K (Symp ι K)} :
    IsIsotropic V ↔ ∀ v ∈ V, ∀ w ∈ V, form v w = 0 :=
  BilinForm.isTotallyIsotropic_iff

theorem isSelfDual_iff {V : Submodule K (Symp ι K)} : IsSelfDual V ↔ dual V = V :=
  Iff.rfl

/-- Taking the dual reverses inclusions. -/
theorem dual_le_dual {V W : Submodule K (Symp ι K)} (h : V ≤ W) : dual W ≤ dual V :=
  BilinForm.orthogonal_le h

/-- The dual of the dual is the subspace itself. -/
@[simp] theorem dual_dual (V : Submodule K (Symp ι K)) : dual (dual V) = V :=
  BilinForm.orthogonal_orthogonal form_nondegenerate form_isRefl V

/-- The dimensions of a subspace of the symplectic space and of its dual add up to `2 |ι|`. -/
theorem finrank_add_finrank_dual (V : Submodule K (Symp ι K)) :
    finrank K V + finrank K (dual V) = 2 * Fintype.card ι := by
  rw [dual, BilinForm.finrank_add_finrank_orthogonal_of_nondegenerate form_nondegenerate V]
  simp [two_mul]

/-- An isotropic subspace has dimension at most `|ι|`. -/
theorem IsIsotropic.finrank_le {V : Submodule K (Symp ι K)} (h : IsIsotropic V) :
    finrank K V ≤ Fintype.card ι := by
  have h₁ := finrank_add_finrank_dual V
  have h₂ := Submodule.finrank_mono (isIsotropic_iff_le_dual.1 h)
  omega

/-- A subspace is self-dual exactly when it is isotropic of dimension `|ι|`. -/
theorem isSelfDual_iff_finrank {V : Submodule K (Symp ι K)} :
    IsSelfDual V ↔ IsIsotropic V ∧ finrank K V = Fintype.card ι := by
  rw [IsSelfDual, BilinForm.isLagrangian_iff_two_mul_finrank form_nondegenerate, IsIsotropic]
  refine and_congr_right fun _ => ?_
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum]
  omega

/-- The coordinate vectors `(e_j | 0)` and `(0 | e_j)` form a symplectic family for the standard
form: `form (0 | e_i) (e_j | 0)` is `1` for `i = j` and `0` otherwise. -/
theorem isSymplecticFamily_single [DecidableEq ι] :
    (form (ι := ι) (K := K)).IsSymplecticFamily (fun j => mk (Pi.single j (1 : K)) 0)
      (fun j => mk 0 (Pi.single j (1 : K))) where
  apply_x_x i j := by simp
  apply_z_z i j := by simp
  apply_z_x_self i := by simp
  apply_z_x_of_ne i j hij := by simp [hij]

/-- The symplectic dual of a sum of subspaces is the intersection of their duals. -/
theorem dual_sup (V W : Submodule K (Symp ι K)) : dual (V ⊔ W) = dual V ⊓ dual W :=
  LinearMap.BilinForm.orthogonal_sup

/-- The symplectic dual of an intersection of subspaces is the sum of their duals. -/
theorem dual_inf (V W : Submodule K (Symp ι K)) : dual (V ⊓ W) = dual V ⊔ dual W :=
  LinearMap.BilinForm.orthogonal_inf_of_nondegenerate form_nondegenerate form_isRefl

end Dual

end Symp
