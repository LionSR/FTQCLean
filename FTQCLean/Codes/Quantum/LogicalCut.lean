/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.CutSyndromeRank
import FTQCLean.Stabilizer.BPT.Tradeoff

/-!
# Logical dimension and shared syndrome rank

A quantitative union argument for the number of independent logical Paulis.
When one part is correctable, the increase across the cut cannot exceed its
shared syndrome rank. For arbitrary regions, each extra site contributes at
most two independent logical Paulis.
-/

open Module Finset Symp LocalCode

variable {ι B : Type} [Fintype ι] [DecidableEq ι]
  {C : StabCode ι} {M : B → Pauli ι} {U V : Finset ι}

namespace StabCode

private abbrev checksOn (C : StabCode ι) (U : Finset ι) : Submodule F2 (Symp ι F2) :=
  C.hat ⊓ supported (U : Set ι)

/-- Effective logical dimension can increase by at most two per additional qubit.
No nesting of the two regions is assumed. -/
theorem logicalDim_le_sdiff (C : StabCode ι) (U V : Finset ι) :
    C.logicalDim U ≤ C.logicalDim V + 2 * (U \ V).card := by
  let X := normalizersOn C U ⊔ checksOn C V
  have hx : X ≤ dual C.hat :=
    sup_le inf_le_left (inf_le_left.trans C.hat_le_dual)
  have hu : U ⊆ U ∪ V := subset_union_left
  have hv : V ⊆ U ∪ V := subset_union_right
  have h₁ : normalizersOn C U ⊓ checksOn C V ≤ checksOn C U :=
    le_inf (inf_le_right.trans inf_le_left) (inf_le_left.trans inf_le_right)
  have h₂ : X ⊓ supported (V : Set ι) ≤ normalizersOn C V := inf_le_inf_right _ hx
  have h₃ : X ⊔ supported (V : Set ι) ≤ supported ((U ∪ V : Finset ι) : Set ι) :=
    sup_le (sup_le (inf_le_right.trans (supported_mono (coe_subset.mpr hu)))
      (inf_le_right.trans (supported_mono (coe_subset.mpr hv))))
      (supported_mono (coe_subset.mpr hv))
  have e₁ := Submodule.finrank_sup_add_finrank_inf_eq (normalizersOn C U) (checksOn C V)
  have e₂ := Submodule.finrank_sup_add_finrank_inf_eq X (supported (V : Set ι))
  have e₃ := Submodule.finrank_mono h₁
  have e₄ := Submodule.finrank_mono h₂
  have e₅ := Submodule.finrank_mono h₃
  have e₆ := C.logicalDim_add U
  have e₇ := C.logicalDim_add V
  have e₈ := card_union_add_card_inter U V
  have e₉ := card_sdiff_add_card_inter U V
  rw [finrank_supported] at e₂ e₅
  simp only [X, normalizersOn, checksOn] at e₁ e₂ e₃ e₄ e₅
  omega

/-- The partition bound with a penalty for each region's remaining logical dimension. -/
theorem logicalDim_cover (C : StabCode ι) (U V : Finset ι) :
    2 * C.numLogical ≤ C.logicalDim U + C.logicalDim V + 2 * (U ∪ V)ᶜ.card := by
  have h := C.logicalDim_le_sdiff Uᶜ V
  rw [show Uᶜ \ V = (U ∪ V)ᶜ by ext; simp] at h
  have := C.logicalDim_add_logicalDim_compl U
  omega

/-- If `U` is correctable, joining it to `V` adds at most one independent logical
operator per independent common syndrome shift. -/
theorem IsGeneratedBy.logicalDim_union_le (hM : C.IsGeneratedBy M)
    (hd : Disjoint U V) (hc : C.CorrectsErasure U) :
    C.logicalDim (↑(U ∪ V : Finset ι) : Set ι) ≤ C.logicalDim V + shiftRank C M U V := by
  let N := normalizersOn C (U ∪ V)
  let H := checksOn C (U ∪ V)
  have h₁ : N ⊓ LinearMap.ker (cutShift M U) ≤ H ⊔ normalizersOn C V := by
    intro v hv
    have hv' : v ∈ N := hv.1
    have he := eq_restrict_add_restrict hd (Set.Subset.refl _) hv'.2
    have hz := LinearMap.mem_ker.mp hv.2
    rw [cutShift_eq, hM.syndrome_eq_zero_iff, mem_normalizer_iff_toSymp,
      Pauli.toSymp_herm] at hz
    have hu := restrict_mem_supported (U : Set ι) v
    have hs := correctsErasure_iff_symp.mp hc ⟨hz, hu⟩
    have ht : restrict (V : Set ι) v ∈ dual C.hat := by
      have h := hv'.1
      rw [he] at h
      exact (Submodule.add_mem_iff_right _ hz).mp h
    exact Submodule.mem_sup.mpr
      ⟨_, ⟨hs, supported_mono (coe_subset.mpr subset_union_left) hu⟩,
        _, ⟨ht, restrict_mem_supported _ _⟩, he.symm⟩
  have h₂ : checksOn C V ≤ H ⊓ normalizersOn C V :=
    le_inf (inf_le_inf_left _ (supported_mono (coe_subset.mpr subset_union_right)))
      (C.hat_inf_le_dual_inf_set _)
  have e₁ := Submodule.finrank_mono h₁
  have e₂ := Submodule.finrank_mono h₂
  have e₃ := Submodule.finrank_sup_add_finrank_inf_eq H (normalizersOn C V)
  have e₄ := N.finrank_map_add_finrank_inf_ker (cutShift M U)
  have e₅ := C.logicalDim_add (↑(U ∪ V : Finset ι) : Set ι)
  have e₆ := C.logicalDim_add V
  simp only [shiftRank, H, N, checksOn, normalizersOn] at e₁ e₂ e₃ e₄ ⊢
  omega

end StabCode
