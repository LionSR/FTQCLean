/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Symplectic.Reindex
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Puncturing a symplectic check space

Deleting sites can destroy isotropy. The distance test in terms of
low-weight words of the dual survives deletion, since a word on the
remaining sites extends by zeros. The exact loss in check rank counts
the independent checks entirely supported on the deleted sites.
-/

open Module

namespace Symp

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

/-- Delete the sites in `W`, retaining the other coordinates in both halves. -/
def puncture (W : Finset ι) : Symp ι K →ₗ[K] Symp {i // i ∉ W} K :=
  comap Subtype.val

/-- Extend a punctured word by zeros. -/
def padSites (W : Finset ι) (y : Symp {i // i ∉ W} K) : Symp ι K :=
  reindex (Equiv.sumCompl (· ∈ W)) (sumElim 0 y)

omit [Fintype ι] in
theorem puncture_eq_snd (W : Finset ι) (v : Symp ι K) :
    puncture W v = snd (reindex (Equiv.sumCompl (· ∈ W)).symm v) := by
  funext j
  cases j <;> rfl

omit [Fintype ι] in
@[simp] theorem puncture_padSites (W : Finset ι) (y : Symp {i // i ∉ W} K) :
    puncture W (padSites W y) = y := by
  rw [puncture_eq_snd, padSites, ← reindex_symm, LinearEquiv.symm_apply_apply, snd_sumElim]

@[simp] theorem weight_padSites [DecidableEq K] (W : Finset ι) (y : Symp {i // i ∉ W} K) :
    weight (padSites W y) = weight y := by
  rw [padSites, weight_reindex, weight_sumElim, weight_zero, zero_add]

/-- The adjunction between puncturing and padding by zeros. -/
theorem form_padSites (W : Finset ι) (v : Symp ι K) (y : Symp {i // i ∉ W} K) :
    form v (padSites W y) = form (puncture W v) y := by
  let e := Equiv.sumCompl (· ∈ W)
  rw [← form_reindex e.symm, padSites, ← reindex_symm, LinearEquiv.symm_apply_apply]
  let u := (reindex e).symm v
  change form u (sumElim 0 y) = form (snd u) y
  conv_lhs => arg 1; rw [← sumElim_fst_snd u]
  rw [form_sumElim, map_zero, zero_add]

omit [Fintype ι] [DecidableEq ι] in
theorem ker_puncture (W : Finset ι) :
    LinearMap.ker (puncture (K := K) W) = supported (W : Set ι) := by
  ext v
  rw [LinearMap.mem_ker, mem_supported]
  constructor
  · intro h i hi
    exact ⟨congrFun h (.inl ⟨i, hi⟩), congrFun h (.inr ⟨i, hi⟩)⟩
  · intro h
    funext j
    rcases j with ⟨i, hi⟩ | ⟨i, hi⟩
    · exact (h i hi).1
    · exact (h i hi).2

omit [Fintype ι] [DecidableEq ι] in
/-- Rank lost by puncturing is precisely the dimension of the shortened
space. No commutativity or distance assumption is required. -/
theorem finrank_puncture_add [Finite ι] (U : Submodule K (Symp ι K)) (W : Finset ι) :
    finrank K (U.map (puncture W)) +
      finrank K (U ⊓ supported (W : Set ι) : Submodule K (Symp ι K)) =
      finrank K U := by
  have h := LinearMap.finrank_range_add_finrank_ker ((puncture W).domRestrict U)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, ker_puncture,
    ← Submodule.finrank_map_subtype_eq U, Submodule.map_comap_subtype] at h
  exact h

/-- Puncturing the check space preserves the distance test used by
entanglement-assisted codes. This does not assert that any logical
qubits remain. -/
theorem mem_map_puncture_of_weight_lt [DecidableEq K] {U : Submodule K (Symp ι K)} {d : ℕ}
    (hd : ∀ v ∈ dual U, weight v < d → v ∈ U) (W : Finset ι) :
    ∀ y ∈ dual (U.map (puncture W)), weight y < d → y ∈ U.map (puncture W) := by
  intro y hy hwt
  refine ⟨padSites W y, hd _ (mem_dual.mpr ?_) (by rwa [weight_padSites]), puncture_padSites W y⟩
  intro v hv
  rw [form_padSites]
  exact mem_dual.mp hy _ (Submodule.mem_map_of_mem hv)

end Symp
