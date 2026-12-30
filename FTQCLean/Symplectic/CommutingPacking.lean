/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Symplectic.Basic
import Mathlib.FieldTheory.Finiteness

/-!
# Packing commuting errors, with degeneracy

New counting argument over any finite field. For a commuting
family of errors separated up to the check space, the number of
errors is at most the number of syndromes. The syndrome map on
the family may have collisions. Its image on the span loses at
least one dimension for each independent degeneracy there.

We prove this by translating the errors within their span by a
complement of the trivial shifts among the invisible ones.
-/

open Module Function

namespace Symp

variable {ι K α : Type*} [Fintype ι] [Field K] {S T : Submodule K (Symp ι K)}

/-- Inside any isotropic space `T`, at least `dim T - dim S`
independent shifts are invisible and independent modulo `S`. -/
theorem IsIsotropic.invisible (h : IsIsotropic T) (S : Submodule K (Symp ι K)) :
    ∃ W : Submodule K (Symp ι K), W ≤ dual S ⊓ T ∧ Disjoint S W ∧
      finrank K T ≤ finrank K S + finrank K W := by
  let V := dual S ⊓ T
  let U := S ⊓ V
  obtain ⟨R, hr⟩ := U.exists_isCompl
  let W := V ⊓ R
  have hd : Disjoint U W := hr.disjoint.mono_right inf_le_right
  have he : W ⊔ U = V := by
    rw [show W = V ⊓ R from rfl, inf_sup_assoc_of_le R (show U ≤ V from inf_le_right),
      hr.symm.sup_eq_top, inf_top_eq]
  refine ⟨W, inf_le_left, Submodule.disjoint_def.mpr ?_, ?_⟩
  · intro v hv hw
    exact Submodule.disjoint_def.mp hd _ ⟨hv, hw.1⟩ hw
  have h₁ := Submodule.finrank_sup_add_finrank_inf_eq W U
  rw [he, hd.symm.eq_bot, finrank_bot] at h₁
  have h₂ := Submodule.finrank_sup_add_finrank_inf_eq (dual S) T
  have h₃ := Submodule.finrank_mono (show dual S ⊔ T ≤ dual U from
    sup_le (dual_le_dual inf_le_left)
      ((isIsotropic_iff_le_dual.mp h).trans (dual_le_dual (inf_le_right.trans inf_le_right))))
  have h₄ := finrank_add_finrank_dual U
  have h₅ := finrank_add_finrank_dual S
  unfold V at h₁
  omega

/-- Commuting errors simultaneously correctable modulo `S`.
No purity, maximality, or even commutation of the checks is needed. -/
theorem commuting_packing [Fintype K] [Fintype α] {e : α → Symp ι K}
    (hi : Injective e) (hc : ∀ i j, form (e i) (e j) = 0)
    (hd : ∀ i j, e i - e j ∈ dual S → e i - e j ∈ S) :
    Fintype.card α ≤ Fintype.card K ^ finrank K S := by
  classical
  let T := Submodule.span K (Set.range e)
  have ht (i) : e i ∈ T := Submodule.subset_span (Set.mem_range_self i)
  obtain ⟨W, hw, hs, he⟩ :=
    (isIsotropic_iff_le_dual.mpr (span_range_le_dual hc)).invisible S
  let f : α × W → T := fun p => ⟨e p.1 + p.2.val, T.add_mem (ht _) (hw p.2.property).2⟩
  have hf : Injective f := by
    rintro ⟨i, x⟩ ⟨j, y⟩ h
    have hh : e i + x.val = e j + y.val := congrArg Subtype.val h
    have hm : e i - e j = y.val - x.val := by rw [sub_eq_sub_iff_add_eq_add, hh, add_comm]
    have hv : e i - e j ∈ W := hm.symm ▸ W.sub_mem y.property x.property
    obtain rfl := hi (sub_eq_zero.mp
      (Submodule.disjoint_def.mp hs _ (hd i j (hw hv).1) hv))
    exact Prod.ext rfl (Subtype.ext (add_left_cancel hh))
  have h := Fintype.card_le_of_injective f hf
  rw [Fintype.card_prod, Module.card_eq_pow_finrank (K := K) (V := W),
    Module.card_eq_pow_finrank (K := K) (V := T)] at h
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (Fintype.card_pos (α := K)) (finrank K W))
  rw [← pow_add]
  exact h.trans (Nat.pow_le_pow_right Fintype.card_pos he)

end Symp
