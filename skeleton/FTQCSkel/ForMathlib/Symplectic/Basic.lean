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

/-- The span of a set is totally isotropic exactly when the form vanishes on all pairs of
elements of the set. -/
theorem isTotallyIsotropic_span_iff {s : Set V} :
    B.IsTotallyIsotropic (Submodule.span K s) ↔ ∀ v ∈ s, ∀ w ∈ s, B v w = 0 := by
  refine ⟨fun h v hv w hw => h.apply_eq_zero (Submodule.subset_span hv)
    (Submodule.subset_span hw), fun h => isTotallyIsotropic_iff.2 fun v hv w hw => ?_⟩
  induction hv using Submodule.span_induction with
  | mem v hv =>
    induction hw using Submodule.span_induction with
    | mem w hw => exact h v hv w hw
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | smul a x _ hx => simp [hx]
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul a x _ hx => simp [hx]

/-- The orthogonal complement of a sum of subspaces is the intersection of their orthogonal
complements. -/
theorem orthogonal_sup : B.orthogonal (W₁ ⊔ W₂) = B.orthogonal W₁ ⊓ B.orthogonal W₂ :=
  le_antisymm (le_inf (orthogonal_le le_sup_left) (orthogonal_le le_sup_right))
    fun x ⟨h₁, h₂⟩ v hv => by
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hv
      simp [h₁ y hy, h₂ z hz]

/-- For a reflexive form, adjoining to a totally isotropic subspace a vector orthogonal to it and
to itself keeps the subspace totally isotropic. -/
theorem IsTotallyIsotropic.sup_span_singleton (hr : B.IsRefl) (hW : B.IsTotallyIsotropic W)
    {v : V} (hv : v ∈ B.orthogonal W) (hvv : B v v = 0) :
    B.IsTotallyIsotropic (W ⊔ Submodule.span K {v}) := by
  refine isTotallyIsotropic_iff.2 fun x hx y hy => ?_
  obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.1 hx
  obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.1 hy
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx₂
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hy₂
  simp [hW.apply_eq_zero hx₁ hy₁, hv x₁ hx₁, hr _ _ (hv y₁ hy₁), hvv]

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

/-- For a reflexive nondegenerate form, taking orthogonal complements reverses inclusions. -/
theorem orthogonal_le_orthogonal_iff (hB : B.Nondegenerate) (hr : B.IsRefl) :
    B.orthogonal W₁ ≤ B.orthogonal W₂ ↔ W₂ ≤ W₁ := by
  refine ⟨fun h => ?_, orthogonal_le⟩
  rw [← orthogonal_orthogonal hB hr W₁, ← orthogonal_orthogonal hB hr W₂]
  exact orthogonal_le h

/-- For a reflexive nondegenerate form, the orthogonal complement of an intersection is the sum
of the orthogonal complements. -/
theorem orthogonal_inf_of_nondegenerate (hB : B.Nondegenerate) (hr : B.IsRefl) :
    B.orthogonal (W₁ ⊓ W₂) = B.orthogonal W₁ ⊔ B.orthogonal W₂ := by
  conv_lhs => rw [← orthogonal_orthogonal hB hr W₁, ← orthogonal_orthogonal hB hr W₂,
    ← orthogonal_sup]
  exact orthogonal_orthogonal hB hr _

/-- For an alternating nondegenerate form on a finite-dimensional space, every totally isotropic
subspace is contained in a Lagrangian subspace. -/
theorem IsTotallyIsotropic.exists_isLagrangian_ge (hB : B.Nondegenerate) (hA : B.IsAlt)
    (hW : B.IsTotallyIsotropic W) : ∃ L, W ≤ L ∧ B.IsLagrangian L := by
  induction hn : finrank K V - 2 * finrank K W using Nat.strong_induction_on generalizing W with
  | _ n ih =>
    by_cases hd : 2 * finrank K W = finrank K V
    · exact ⟨W, le_rfl, (isLagrangian_iff_two_mul_finrank hB).2 ⟨hW, hd⟩⟩
    have hL : ¬B.orthogonal W ≤ W := fun hL =>
      hd ((isLagrangian_iff_two_mul_finrank hB).1 (le_antisymm hL hW)).2
    have h₀ := hW.two_mul_finrank_le hB
    obtain ⟨v, hv, hvW⟩ := IsConcreteLE.not_le_iff_exists.1 hL
    have hlt : W < W ⊔ Submodule.span K {v} :=
      lt_of_le_of_ne le_sup_left fun h =>
        hvW (h ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self v))
    have h₁ := Submodule.finrank_lt_finrank_of_lt hlt
    have hW' := hW.sup_span_singleton hA.isRefl hv (hA.self_eq_zero v)
    have h₂ := hW'.two_mul_finrank_le hB
    obtain ⟨L, hWL, hL⟩ := ih _ (by omega) hW' rfl
    exact ⟨L, le_sup_left.trans hWL, hL⟩

end FiniteDimensional

end LinearMap.BilinForm
