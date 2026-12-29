/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Symplectic.Reindex

/-!
# Extending symplectic words by zero along an embedding

Pulling checks back to a subset of sites and extending errors by
zero are adjoint operations for the symplectic form.
-/

open Finset Function

noncomputable section

namespace Symp

variable {ι α K : Type*} [CommRing K] (f : α ↪ ι)

/-- Place a word on the specified sites, with zero on all other sites. -/
def embedSites (v : Symp α K) : Symp ι K :=
  mk (extend f (x v) 0) (extend f (z v) 0)

@[simp] theorem embedSites_inl (v : Symp α K) (i : α) :
    embedSites f v (.inl (f i)) = v (.inl i) :=
  f.injective.extend_apply _ _ _

@[simp] theorem embedSites_inr (v : Symp α K) (i : α) :
    embedSites f v (.inr (f i)) = v (.inr i) :=
  f.injective.extend_apply _ _ _

@[simp] theorem comap_embedSites (v : Symp α K) : comap f (embedSites f v) = v := by
  funext j
  cases j <;> simp

variable [Fintype ι] [Fintype α]

theorem form_embedSites (u : Symp ι K) (v : Symp α K) :
    form u (embedSites f v) = form (comap f u) v := by
  have he (a : ι → K) (b : α → K) : a ⬝ᵥ extend f b 0 = (a ∘ f) ⬝ᵥ b := by
    symm
    exact Fintype.sum_of_injective f f.injective _ _
      (fun i hi => by rw [extend_apply' b (0 : ι → K) i hi, Pi.zero_apply, mul_zero])
      (fun i => by rw [f.injective.extend_apply]; rfl)
  rw [form_apply, form_apply, embedSites, x_mk, z_mk, he, he]
  rfl

variable [DecidableEq K]

theorem support_embedSites [DecidableEq ι] (v : Symp α K) :
    support (embedSites f v) = (support v).image f := by
  ext i
  by_cases h : i ∈ Set.range f
  · obtain ⟨j, rfl⟩ := h
    simp [mem_support, f.injective.eq_iff]
  · rw [embedSites, support_mk, mem_filter, extend_apply' _ _ i h, extend_apply' _ _ i h]
    simp only [Pi.zero_apply, ne_eq, not_true_eq_false, or_self, and_false, false_iff]
    intro hi
    obtain ⟨j, _, he⟩ := mem_image.mp hi
    exact h ⟨j, he⟩

theorem weight_embedSites (v : Symp α K) : weight (embedSites f v) = weight v := by
  classical
  rw [weight, support_embedSites, card_image_of_injective _ f.injective]; rfl

theorem weight_comap_le (v : Symp ι K) : weight (comap f v) ≤ weight v := by
  refine card_le_card_of_injOn f ?_ f.injective.injOn
  intro i hi
  simpa only [mem_coe, mem_support, comap_apply_inl, comap_apply_inr] using hi

/-- Losing a site can reduce the weight by at most one. -/
theorem weight_add_card_le_comap (v : Symp ι K) :
    weight v + Fintype.card α ≤ weight (comap f v) + Fintype.card ι := by
  classical
  have hl : #(support (comap f v))ᶜ ≤ #(support v)ᶜ := by
    refine card_le_card_of_injOn f ?_ f.injective.injOn
    intro i hi
    simpa only [mem_coe, mem_compl, mem_support, comap_apply_inl, comap_apply_inr] using hi
  rw [card_compl, card_compl] at hl
  have h := card_le_univ (support v)
  unfold weight
  omega

end Symp
