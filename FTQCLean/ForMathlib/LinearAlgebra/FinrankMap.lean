/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The dimension of the image of a subspace

`Submodule.finrank_map_add_finrank_inf_ker`: rank–nullity for a linear map restricted to a
subspace.
-/

/-- **Rank–nullity on a subspace:** `dim f(P) + dim (P ∩ ker f) = dim P`. -/
theorem Submodule.finrank_map_add_finrank_inf_ker {K V W : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] (f : V →ₗ[K] W)
    (P : Submodule K V) [FiniteDimensional K P] :
    Module.finrank K (P.map f) + Module.finrank K (P ⊓ LinearMap.ker f : Submodule K V) =
      Module.finrank K P := by
  rw [← (f.domRestrict P).finrank_range_add_finrank_ker, LinearMap.range_domRestrict,
    LinearMap.ker_domRestrict, ← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]
