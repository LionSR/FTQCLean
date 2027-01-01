/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.LatinSquare.SquareRootWork
import FTQCLean.Stabilizer.CheckCost.LatinSquare.ReadoutWork

/-!
# Deleting fixed qubits with an exact accounting of incidences

A family of independent single-qubit stabilizers permits deletion
of any subset of those qubits. Every interaction on the deleted
sites can be removed. The distance and the payload survive.
-/

open Module Finset Symp Symp.Checks

namespace StabCode

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
  {S : StabCode ι} {M : κ → Pauli ι}

/-- Any two normalizer words commute locally on each fixed site. -/
theorem fixed_coordinate {i : ι} (h : ∃ t, letter (i, t) ∈ S.hat)
    {v w : Symp ι F2} (hv : v ∈ dual S.hat) (hw : w ∈ dual S.hat) :
    x v i * z w i + x w i * z v i = 0 := by
  obtain ⟨t, ht⟩ := h
  have h₁ := mem_dual'.mp hv _ ht
  have h₂ := mem_dual'.mp hw _ ht
  fin_cases t
  · simp [form_eq_add, letter, dotProduct_single] at h₁ h₂
    simp [h₁, h₂]
  · simp [form_eq_add, letter, single_dotProduct] at h₁ h₂
    simp [h₁, h₂]
  simp only [letter, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.reduceFinMk, Matrix.cons_val,
    form_eq_add, z_mk, dotProduct_single, mul_one, x_mk, single_dotProduct, one_mul] at h₁ h₂
  have ha : x v i = -z v i := add_eq_zero_iff_eq_neg.mp h₁
  have hb : x w i = -z w i := add_eq_zero_iff_eq_neg.mp h₂
  rw [ha, hb, neg_mul, neg_mul, ← neg_add, mul_comm (z w i), F2.add_self, neg_zero]

/-- A stabilizer code on the surviving sites with the original
check rows restricted coordinate by coordinate. Keeping this
correspondence allows simultaneous control of work and peak load. -/
theorem IsGeneratedBy.restrict_fixed (hm : S.IsGeneratedBy M) (hd : S.DistGE 3)
    (U : Finset ι) (hu : ∀ i ∈ U, ∃ t, letter (i, t) ∈ S.hat) :
    let g := fun j => comap (fun i : ↥(Uᶜ) => i.val) (M j).toSymp
    ∃ T : StabCode ↥(Uᶜ), T.hat = Submodule.span F2 (Set.range g) ∧
      T.DistGE 3 ∧ S.numLogical ≤ T.numLogical ∧
      (∑ j, weight (g j)) + ∑ i ∈ U, siteLoad (fun j => (M j).toSymp) i =
        ∑ j, (M j).weight := by
  classical
  intro g
  let f : ↥(Uᶜ) ↪ ι := Function.Embedding.subtype _
  let V := S.hat.map (comap f)
  have ho : IsIsotropic V := by
    rw [isIsotropic_iff]
    rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩
    have hh := isIsotropic_iff.mp S.isIsotropic_hat _ hv _ hw
    rw [form_eq_add, dotProduct, dotProduct, ← sum_add_distrib,
      ← sum_add_sum_compl U, sum_eq_zero (fun i hi =>
        fixed_coordinate (hu i hi) (S.hat_le_dual hv) (S.hat_le_dual hw)),
      zero_add, sum_subtype (F := inferInstanceAs (Fintype ↥(Uᶜ))) Uᶜ (fun _ => Iff.rfl)] at hh
    rw [form_eq_add, dotProduct, dotProduct, ← sum_add_distrib]
    exact hh
  let T := ofHat V ho
  have ht : T.hat = V := hat_ofHat _ _
  refine ⟨T, ?_, ?_, ?_, ?_⟩
  · rw [ht, show V = S.hat.map (comap f) from rfl, hm.hat_eq, Submodule.map_span,
      ← Set.range_comp]
    rfl
  · rw [distGE_iff_symp, ht]
    intro v hv hw
    refine ⟨embedSites f v, distGE_iff_symp.mp hd _ (mem_dual.mpr ?_)
      (by rwa [weight_embedSites]), comap_embedSites _ _⟩
    intro w h
    rw [form_embedSites]
    exact mem_dual.mp hv _ (Submodule.mem_map_of_mem h)
  · have hfix (i : ι) (hi : i ∈ U) (j : ↥(Uᶜ)) : f j ≠ i :=
      fun he => mem_compl.mp j.property (show f j ∈ U from he.symm ▸ hi)
    have hh := (Nat.add_le_add_left (fixed_kernel f hfix hu) _).trans_eq
      (LinearMap.finrank_range_add_finrank_ker _)
    rw [LinearMap.range_domRestrict] at hh
    have he := T.rank_add_numLogical
    rw [rank, ht, Fintype.card_coe, card_compl] at he
    have hr := S.rank_add_numLogical
    rw [rank] at hr
    change finrank F2 V + #U ≤ finrank F2 S.hat at hh
    omega
  simp only [GenPauli.weight_def]
  rw [← sum_siteLoad g, add_comm, ← sum_siteLoad (fun j => (M j).toSymp),
    ← sum_add_sum_compl U, sum_subtype (F := inferInstanceAs (Fintype ↥(Uᶜ))) Uᶜ (fun _ => Iff.rfl)]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  simp only [siteLoad, g, mem_support, comap_apply_inl, comap_apply_inr]

/-- The weight after deleting `U` is exactly the original work
minus the incidences on `U`. Extracting a basis may save more. -/
theorem IsGeneratedBy.drop_fixed (hm : S.IsGeneratedBy M) (hd : S.DistGE 3)
    (U : Finset ι) (hu : ∀ i ∈ U, ∃ t, letter (i, t) ∈ S.hat) :
    ∃ W, Work (Fintype.card ι - #U) S.numLogical 3 W ∧
      W + ∑ i ∈ U, siteLoad (fun j => (M j).toSymp) i = ∑ j, (M j).weight := by
  obtain ⟨T, hs, ht, hk, hw⟩ := hm.restrict_fixed hd U hu
  exact ⟨_, Work.of_span ((Fintype.card_coe _).trans (card_compl U)) hs ht hk le_rfl, hw⟩

/-- Any chosen set of singly touched sites can be dropped for
one gate each. -/
theorem IsGeneratedBy.drop_singles (hm : S.IsGeneratedBy M) (hd : S.DistGE 3)
    {a : ℕ} (ha : a ≤ #(singles M)) :
    ∃ W, Work (Fintype.card ι - a) S.numLogical 3 W ∧ W + a = ∑ j, (M j).weight := by
  obtain ⟨U, hu, he⟩ := exists_subset_card_eq ha
  have hh (i : ι) (hi : i ∈ U) : siteLoad (fun j => (M j).toSymp) i ≤ 1 :=
    (mem_filter.mp (hu hi)).2
  obtain ⟨W, hw, hw'⟩ := hm.drop_fixed hd U (fun i hi => hm.fixed_of_once hd (hh i hi))
  have hsum := sum_congr (s₁ := U) (g := fun _ => 1) rfl
    (fun i hi => (hh i hi).antisymm (hm.touched hd i))
  rw [sum_const, he, smul_eq_mul, mul_one] at hsum
  rw [hsum] at hw'
  exact ⟨W, he ▸ hw, hw'⟩

end StabCode
