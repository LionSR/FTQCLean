/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# Totally isotropic and Lagrangian subspaces of a bilinear form

For a bilinear form `B` on a vector space `V` over a field, a subspace `W` is *totally isotropic*
when `B` vanishes on `W × W`, that is, when `W` is contained in its orthogonal complement, and
*Lagrangian* when it equals its orthogonal complement. This file states the dimension facts for a
nondegenerate form on a finite-dimensional space. The orthogonal complement is Mathlib's
`LinearMap.BilinForm.orthogonal`, with `B.orthogonal W = {w | ∀ v ∈ W, B v w = 0}`.

Source: Gottesman, Section 3.4.3 (Definition 3.13 and the dimension count used with it),
Section 8.1.

## Main definitions

* `LinearMap.BilinForm.IsTotallyIsotropic`: `W ≤ B.orthogonal W`.
* `LinearMap.BilinForm.IsLagrangian`: `B.orthogonal W = W`.

## Main statements

* `LinearMap.BilinForm.finrank_add_finrank_orthogonal_of_nondegenerate`:
  `dim W + dim W^⊥ = dim V`.
* `LinearMap.BilinForm.isLagrangian_iff_two_mul_finrank`: Lagrangian means totally isotropic of
  half the dimension.
* `LinearMap.BilinForm.IsTotallyIsotropic.exists_isLagrangian_ge`: for an alternating
  nondegenerate form, a totally isotropic subspace lies in a Lagrangian one.
-/

open Module
open LinearMap (BilinForm)

namespace LinearMap.BilinForm

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {B : BilinForm K V}
  {W W₁ W₂ : Submodule K V}

/-- A subspace is totally isotropic for `B` when it lies in its own orthogonal complement. -/
def IsTotallyIsotropic (B : BilinForm K V) (W : Submodule K V) : Prop :=
  W ≤ B.orthogonal W

/-- A subspace is Lagrangian for `B` when it equals its own orthogonal complement. -/
def IsLagrangian (B : BilinForm K V) (W : Submodule K V) : Prop :=
  B.orthogonal W = W

/-- A subspace is totally isotropic exactly when the form vanishes on all pairs of its
elements. -/
theorem isTotallyIsotropic_iff : B.IsTotallyIsotropic W ↔ ∀ v ∈ W, ∀ w ∈ W, B v w = 0 :=
  ⟨fun h v hv _ hw => h hw v hv, fun h _ hw v hv => h v hv _ hw⟩

/-- The form vanishes on pairs of elements of a totally isotropic subspace. -/
theorem IsTotallyIsotropic.apply_eq_zero (h : B.IsTotallyIsotropic W) {v w : V} (hv : v ∈ W)
    (hw : w ∈ W) : B v w = 0 :=
  isTotallyIsotropic_iff.1 h v hv w hw

/-- The zero subspace is totally isotropic. -/
theorem isTotallyIsotropic_bot : B.IsTotallyIsotropic ⊥ := fun _ hw _ hv => by
  rw [Submodule.mem_bot] at hw hv
  simp [hw]

/-- A subspace of a totally isotropic subspace is totally isotropic. -/
theorem IsTotallyIsotropic.mono (h : B.IsTotallyIsotropic W₂) (h₁₂ : W₁ ≤ W₂) :
    B.IsTotallyIsotropic W₁ :=
  isTotallyIsotropic_iff.2 fun _ hv _ hw => h.apply_eq_zero (h₁₂ hv) (h₁₂ hw)

/-- A Lagrangian subspace is totally isotropic. -/
theorem IsLagrangian.isTotallyIsotropic (h : B.IsLagrangian W) : B.IsTotallyIsotropic W :=
  le_of_eq h.symm

-- SKEL unit=symp.abstract size=S route=two nested `Submodule.span_induction`, bilinearity
/-- The span of a set is totally isotropic exactly when the form vanishes on all pairs of
elements of the set. -/
theorem isTotallyIsotropic_span_iff {s : Set V} :
    B.IsTotallyIsotropic (Submodule.span K s) ↔ ∀ v ∈ s, ∀ w ∈ s, B v w = 0 := by
  sorry

section FiniteDimensional

variable [FiniteDimensional K V]

/-- For a nondegenerate form on a finite-dimensional space, the dimensions of a subspace and of
its orthogonal complement add up to the dimension of the space. -/
theorem finrank_add_finrank_orthogonal_of_nondegenerate (hB : B.Nondegenerate)
    (W : Submodule K V) : finrank K W + finrank K (B.orthogonal W) = finrank K V := by
  have h := BilinForm.finrank_add_finrank_orthogonal' (B := B) W
  rwa [hB.ker_eq_bot, inf_bot_eq, finrank_bot, add_zero] at h

/-- A totally isotropic subspace of a nondegenerate form has at most half the dimension. -/
theorem IsTotallyIsotropic.two_mul_finrank_le (hB : B.Nondegenerate)
    (hW : B.IsTotallyIsotropic W) : 2 * finrank K W ≤ finrank K V := by
  have h := finrank_add_finrank_orthogonal_of_nondegenerate hB W
  have h' := Submodule.finrank_mono hW
  omega

/-- For a nondegenerate form, a subspace is Lagrangian exactly when it is totally isotropic and
has half the dimension of the space. -/
theorem isLagrangian_iff_two_mul_finrank (hB : B.Nondegenerate) :
    B.IsLagrangian W ↔ B.IsTotallyIsotropic W ∧ 2 * finrank K W = finrank K V := by
  have h := finrank_add_finrank_orthogonal_of_nondegenerate hB W
  constructor
  · intro hW
    refine ⟨hW.isTotallyIsotropic, ?_⟩
    have hW' : B.orthogonal W = W := hW
    rw [hW'] at h
    omega
  · rintro ⟨hW, hd⟩
    exact (Submodule.eq_of_le_of_finrank_eq hW (by omega)).symm

-- SKEL unit=symp.abstract size=S route=antitone both ways, then `orthogonal_orthogonal`
/-- For a reflexive nondegenerate form, taking orthogonal complements reverses inclusions. -/
theorem orthogonal_le_orthogonal_iff (hB : B.Nondegenerate) (hr : B.IsRefl) :
    B.orthogonal W₁ ≤ B.orthogonal W₂ ↔ W₂ ≤ W₁ := by
  sorry

-- SKEL unit=symp.abstract size=S route=apply `orthogonal_orthogonal` to the join of complements
/-- For a reflexive nondegenerate form, the orthogonal complement of an intersection is the sum
of the orthogonal complements. -/
theorem orthogonal_inf_of_nondegenerate (hB : B.Nondegenerate) (hr : B.IsRefl) :
    B.orthogonal (W₁ ⊓ W₂) = B.orthogonal W₁ ⊔ B.orthogonal W₂ := by
  sorry

-- SKEL unit=symp.basis size=M route=induction on `finrank V - 2 finrank W`; add `v ∈ W^⊥ \ W`
/-- For an alternating nondegenerate form on a finite-dimensional space, every totally isotropic
subspace is contained in a Lagrangian subspace. -/
theorem IsTotallyIsotropic.exists_isLagrangian_ge (hB : B.Nondegenerate) (hA : B.IsAlt)
    (hW : B.IsTotallyIsotropic W) : ∃ L, W ≤ L ∧ B.IsLagrangian L := by
  sorry

end FiniteDimensional

end LinearMap.BilinForm
