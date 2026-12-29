/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Register.Support
import Mathlib.Algebra.Module.Submodule.Union

/-!
# Uniform support for a space of low-weight operators

A bound on the operator weight of every element of a complex linear
space also bounds the size of the union of all their supports. Indeed,
missing any one active site imposes a proper linear subspace, and finitely
many such subspaces cannot cover the whole space over an infinite field.
-/

open Finset

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*}

private def supportSpace (X : ι → Type*) (S : Finset ι) :
    Submodule ℂ (Matrix (∀ i, X i) (∀ i, X i) ℂ) :=
  { carrier := {v | v.IsSupportedOn S}
    zero_mem' := IsSupportedOn.zero _
    add_mem' := fun hx hy => IsSupportedOn.add hx hy
    smul_mem' := fun c _ hx => IsSupportedOn.smul c hx }

/-- A single operator in a linear family attains the union of the supports
of all its members. -/
theorem exists_greatest_opSupport (V : Submodule ℂ (Matrix (∀ i, X i) (∀ i, X i) ℂ)) :
    ∃ E ∈ V, ∀ F ∈ V, F.opSupport ⊆ E.opSupport := by
  let J := {i : ι // ∃ E ∈ V, i ∈ E.opSupport}
  let W (i : J) := (supportSpace X (univ.erase i.val)).comap V.subtype
  have hproper (i : J) : W i ≠ ⊤ := by
    obtain ⟨E, he, hi⟩ := i.property
    intro htop
    have hv : (⟨E, he⟩ : V) ∈ W i := htop.symm ▸ Submodule.mem_top
    have hs : E.opSupport ⊆ univ.erase i.val := opSupport_subset_iff.2 hv
    exact notMem_erase _ _ (hs hi)
  obtain ⟨E, he⟩ := Submodule.exists_forall_notMem_of_forall_ne_top W hproper
  refine ⟨E.val, E.property, fun F hf i hi => ?_⟩
  by_contra hn
  exact he ⟨i, F, hf, hi⟩ (opSupport_subset_iff.1 (fun j hj => mem_erase.2
    ⟨fun he' => hn ((show j = i from he') ▸ hj), mem_univ _⟩))

/-- Every operator supported on `S` is mapped to the same set of at most
`t |S|` sites by a linear map of spread `t`. -/
theorem exists_support_image_of_opWeight_le
    (L : Matrix (∀ i, X i) (∀ i, X i) ℂ →ₗ[ℂ] Matrix (∀ i, X i) (∀ i, X i) ℂ)
    {t : ℕ} (hL : ∀ E, (L E).opWeight ≤ t * E.opWeight) (S : Finset ι) :
    ∃ T : Finset ι, T.card ≤ t * S.card ∧ ∀ E, E.IsSupportedOn S → (L E).IsSupportedOn T := by
  let V := supportSpace X S
  obtain ⟨_, ⟨E, he, rfl⟩, h⟩ := exists_greatest_opSupport (V.map L)
  have hs : E.IsSupportedOn S := he
  exact ⟨(L E).opSupport, (hL E).trans (Nat.mul_le_mul_left _ hs.opWeight_le),
    fun F hf => opSupport_subset_iff.1 (h _ ⟨F, hf, rfl⟩)⟩

end Matrix
