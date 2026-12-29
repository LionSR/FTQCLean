/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Normalizer

/-!
# Counting noncommuting pairs of binary Pauli labels

The rank of the symplectic form on an observable subspace determines
how many independent X coordinates must occur. Passing to the orthogonal
complement of an arbitrary collection of byproducts is allowed, including
mutually anticommuting byproducts.
-/

open Module

namespace Symp

variable {δ : Type} [Fintype δ]

local notation "Space" => Submodule F2 (Symp δ F2)

/-- Half the rank of the symplectic form restricted to a binary subspace.
For a centralizer this is the number of bare logical qubits. -/
noncomputable def pairCount (V : Space) : ℕ :=
  (finrank F2 V - finrank F2 ↥(V ⊓ dual V)) / 2

/-- Every invisible subspace is restricted by both its isotropy and
the radical of the observable space. -/
theorem pairCount_le_codim {V J : Space} (hJ : J ≤ V) (hi : IsIsotropic J) :
    pairCount V + finrank F2 J ≤ finrank F2 V := by
  have h₁ : J ⊔ dual V ≤ dual J := sup_le (isIsotropic_iff_le_dual.mp hi) (dual_le_dual hJ)
  have h₂ : J ⊓ dual V ≤ V ⊓ dual V := inf_le_inf_right _ hJ
  have := Submodule.finrank_sup_add_finrank_inf_eq J (dual V)
  have h₃ := Submodule.finrank_mono h₁
  have h₄ := Submodule.finrank_mono h₂
  have h₅ := finrank_add_finrank_dual J
  have h₆ := finrank_add_finrank_dual V
  have h₇ := Submodule.finrank_mono hJ
  unfold pairCount
  omega

/-- A linear observation with commuting kernel must see at least one
independent coordinate per symplectic pair. -/
theorem pairCount_le_rank (V : Space) {A : Type}
    (L : Symp δ F2 →ₗ[F2] (A → F2)) (h : IsIsotropic (LinearMap.ker L)) :
    pairCount V ≤ finrank F2 (LinearMap.range (L.comp V.subtype)) := by
  let f := L.comp V.subtype
  let J := (LinearMap.ker f).map V.subtype
  have hJ : J ≤ V := by
    rintro _ ⟨v, _, rfl⟩
    exact v.property
  have hL : J ≤ LinearMap.ker L := by
    rintro _ ⟨v, hv, rfl⟩
    exact hv
  have hi : IsIsotropic J :=
    isIsotropic_iff_le_dual.mpr (hL.trans
      ((isIsotropic_iff_le_dual.mp h).trans (dual_le_dual hL)))
  have hr := pairCount_le_codim hJ hi
  have he : finrank F2 (LinearMap.ker f) = finrank F2 J :=
    (Submodule.equivMapOfInjective V.subtype V.subtype_injective (LinearMap.ker f)).finrank_eq
  have hf := f.finrank_range_add_finrank_ker
  change pairCount V ≤ finrank F2 (LinearMap.range f)
  omega

theorem pairCount_dual_ge (W : Space) :
    Fintype.card δ - finrank F2 W ≤ pairCount (dual W) := by
  rw [pairCount, dual_dual]
  have := Submodule.finrank_mono (inf_le_right : dual W ⊓ W ≤ W)
  have := finrank_add_finrank_dual W
  omega

/-- For a stabilizer code the full normalizer gives exactly its logical size. -/
@[simp] theorem pairCount_normalizer (C : StabCode δ) :
    pairCount (dual C.hat) = C.numLogical := by
  rw [pairCount, dual_dual, inf_eq_right.mpr C.hat_le_dual, C.finrank_dual_hat]
  have h := C.rank_add_numLogical
  rw [StabCode.rank] at h
  omega

end Symp
