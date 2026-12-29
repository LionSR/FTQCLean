/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.RepeatedChecks
import FTQCLean.ForMathlib.Symplectic.Basic

/-!
# Eliminating all protected pairs with flagged checks

Extend the original stabilizer to a maximal isotropic space. Select
a basis of the complement, one commuting logical per encoded qubit.
Flagging those labels leaves no protected pair above the threshold of
the kernel tests, regardless of the original code's distance.
-/

open Symp Symp.Repetition Module

namespace StabCode

variable {ι α μ κ : Type*} [Fintype ι]

/-- Choose one logical from each pair, forming a maximal commuting set
together with the stabilizer. -/
theorem exists_logical_lagrangian (S : StabCode ι) [Fintype α]
    (hα : S.numLogical ≤ Fintype.card α) :
    ∃ L : α → Symp ι F2, IsSelfDual (S.hat ⊔ Submodule.span F2 (Set.range L)) := by
  obtain ⟨V, hv, hV⟩ := LinearMap.BilinForm.IsTotallyIsotropic.exists_isLagrangian_ge
    form_nondegenerate form_isAlt S.isIsotropic_hat
  have hd : dual V = V := hV
  obtain ⟨W, hw⟩ := S.hat.exists_isCompl
  let U := W ⊓ V
  have hs : S.hat ⊔ U = V := by
    rw [show U = _ from rfl, ← sup_inf_assoc_of_le W hv, hw.sup_eq_top, top_inf_eq]
  have hi : S.hat ⊓ U = ⊥ := by
    rw [show U = _ from rfl, ← inf_assoc, hw.inf_eq_bot, bot_inf_eq]
  have hr : Fintype.card (Fin (finrank F2 U)) ≤ Fintype.card α := by
    have h₁ := finrank_add_finrank_dual V
    rw [hd] at h₁
    have h₂ := Submodule.finrank_sup_add_finrank_inf_eq S.hat U
    rw [hs, hi, finrank_bot] at h₂
    have h₃ := S.rank_add_numLogical
    rw [rank] at h₃
    rw [Fintype.card_fin]
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hr
  let b := Module.finBasis F2 U
  let L := Function.extend f b 0
  have he : Submodule.span F2 (Set.range L) = ⊤ := by
    refine top_unique (b.span_eq.ge.trans (Submodule.span_mono ?_))
    rintro _ ⟨j, rfl⟩
    exact ⟨f j, f.injective.extend_apply b 0 j⟩
  refine ⟨U.subtype ∘ L, ?_⟩
  rw [Set.range_comp, Submodule.span_image, he, Submodule.map_top, Submodule.range_subtype, hs]
  exact hV

variable [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]

/-- Flag a complete commuting family of logical operators. Then no
noncommuting pair survives all short normalizer tests. -/
theorem exists_flagged_zero (S : StabCode ι) (hc : S.numLogical ≤ Fintype.card μ * Fintype.card κ) :
    ∃ (L : μ × κ → Symp ι F2) (T : StabCode (Site ι (Index μ κ))),
      T.hat = S.flaggedHat L ∧
      ∀ m, 3 ≤ m → Fintype.card μ + 2 ≤ m → T.distanceQubits m = 0 := by
  obtain ⟨L, hL⟩ := S.exists_logical_lagrangian (hc.trans_eq (Fintype.card_prod μ κ).symm)
  let V := S.hat ⊔ Submodule.span F2 (Set.range L)
  have hd : dual V = V := hL
  have hi : IsIsotropic V := isIsotropic_iff_le_dual.2 hd.ge
  have hm (j) : L j ∈ V := le_sup_right (a := S.hat)
    (Submodule.subset_span (Set.mem_range_self j))
  obtain ⟨T, ht⟩ := exists_flaggedHat (S := S) (L := L)
    (fun j => dual_le_dual le_sup_left (hd.ge (hm j)))
    (fun i j => isIsotropic_iff.1 hi _ (hm i) _ (hm j))
  refine ⟨L, T, ht, fun m h₃ hr => ?_⟩
  rw [distanceQubits_of_flagged ht h₃ hr]
  apply Nat.eq_zero_of_le_zero
  rw [← ebitNum_eq_zero_iff.2 hi]
  apply ebitNum_mono
  have he : dual S.hat ⊓ dual (Submodule.span F2 (Set.range L)) = V :=
    Eq.trans (LinearMap.BilinForm.orthogonal_sup.symm) hd
  exact (inf_le_inf (dual_le_dual le_sup_left) le_rfl).trans_eq he

/-- Every flag contributes one independent check, including any
unused coordinates. -/
theorem finrank_flaggedHat (S : StabCode ι) (L : μ × κ → Symp ι F2) :
    finrank F2 (S.flaggedHat L) = S.rank + Fintype.card μ * Fintype.card κ := by
  classical
  let U := S.hat.map (lift (Index μ κ))
  let W := Submodule.span F2 (Set.range (flag L))
  have ha (c : μ × κ → F2) (h : ∑ j, c j • flag L j ∈ U) (i : μ × κ) : c i = 0 := by
    obtain ⟨v, _, hv⟩ := h
    have hh := congrArg (form (aux (ι := ι) (i.1, Pi.single i.2 1))) hv
    rw [form_comm _ (lift _ _), form_lift, parity_aux, map_zero] at hh
    simpa [Fintype.sum_prod_type, bit, Pi.single_apply] using hh.symm
  have hi : LinearIndependent F2 (flag L) := Fintype.linearIndependent_iff.2 fun c hc =>
    ha c (hc.symm ▸ U.zero_mem)
  have hd : Disjoint U W := by
    apply Submodule.disjoint_def.2
    intro x hx hy
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F2).1 hy
    simp [ha c hx]
  have h := Submodule.finrank_sup_add_finrank_inf_eq U W
  rw [hd.eq_bot, finrank_bot, add_zero, show W = _ from rfl, finrank_span_eq_card hi,
    Fintype.card_prod, show U = _ from rfl,
    ← (Submodule.equivMapOfInjective _ lift_injective _).finrank_eq] at h
  exact h

end StabCode
