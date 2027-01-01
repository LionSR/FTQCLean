/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Qudit.FiveQuditTable

/-!
# Five-register codes of distance three are pure, and local equivalence is an equivalence

Gottesman (Section 8.2.2, p. 134-135) compares the `[[5, 1, 3]]_p` codes up to equivalence.
This file collects what the comparison needs over an arbitrary field `K`.

* Local maps compose and invert, so `Symp.LocallyEquivalent` is reflexive, symmetric and
  transitive.
* For a subspace `V` of the symplectic space and a set `s` of registers, the vectors of the
  dual of `V` supported on `s` and the vectors of `V` supported off `s` have dimensions related
  by `dim (V^⊥ ∩ F_s) + dim V = 2 |s| + dim (V ∩ F_{sᶜ})`.
* An isotropic subspace of rank four on five registers whose dual has no vector of weight
  below three outside it (the stabilizer of a `[[5, 1, 3]]_q` code) has no nonzero vector of
  weight at most three: the code is pure and its stabilizer is a maximum distance separable
  code.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March
2026), Section 8.2.2, p. 134-135.
-/

open Module

namespace Symp

variable {K : Type*} [Field K] {ι : Type*}

/-- The composition of two local maps is the local map of the composed permutation and the
products of the blocks. -/
theorem localMap_comp (π π' : ι ≃ ι) (M M' : ι → Matrix (Fin 2) (Fin 2) K) :
    localMap π M ∘ₗ localMap π' M' = localMap (π.trans π') fun j => M j * M' (π j) := by
  refine LinearMap.ext fun v => ext_xz (funext fun j => ?_) (funext fun j => ?_)
  · simp only [LinearMap.comp_apply, x_localMap, z_localMap, Matrix.mul_apply, Fin.sum_univ_two,
      Equiv.trans_apply]
    ring
  · simp only [LinearMap.comp_apply, x_localMap, z_localMap, Matrix.mul_apply, Fin.sum_univ_two,
      Equiv.trans_apply]
    ring

/-- The local map of the identity permutation and identity blocks is the identity. -/
theorem localMap_refl_one :
    localMap (Equiv.refl ι) (fun _ => (1 : Matrix (Fin 2) (Fin 2) K)) = LinearMap.id :=
  LinearMap.ext fun v => ext_xz (funext fun j => by rw [x_localMap]; simp)
    (funext fun j => by rw [z_localMap]; simp)

/-- Local equivalence is reflexive. -/
theorem LocallyEquivalent.refl (V : Submodule K (Symp ι K)) : LocallyEquivalent V V :=
  ⟨Equiv.refl ι, fun _ => 1, fun j => by simp, by rw [localMap_refl_one, Submodule.map_id]⟩

/-- Local equivalence is transitive. -/
theorem LocallyEquivalent.trans {U V W : Submodule K (Symp ι K)} (h : LocallyEquivalent U V)
    (h' : LocallyEquivalent V W) : LocallyEquivalent U W := by
  obtain ⟨π, M, hM, rfl⟩ := h
  obtain ⟨π', M', hM', rfl⟩ := h'
  refine ⟨π'.trans π, fun j => M' j * M (π' j), fun j => ?_, ?_⟩
  · rw [Matrix.det_mul]
    exact mul_ne_zero (hM' j) (hM _)
  · rw [← localMap_comp, Submodule.map_comp]

/-- Local equivalence is symmetric. -/
theorem LocallyEquivalent.symm {V W : Submodule K (Symp ι K)} (h : LocallyEquivalent V W) :
    LocallyEquivalent W V := by
  obtain ⟨π, M, hM, rfl⟩ := h
  refine ⟨π.symm, fun j => (M (π.symm j))⁻¹, fun j => ?_, ?_⟩
  · rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_ne_zero (hM _)
  · rw [← Submodule.map_comp, localMap_comp, Equiv.symm_trans_self]
    have h : (fun j => (M (π.symm j))⁻¹ * M (π.symm j)) = fun _ => 1 :=
      funext fun j => Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (hM _))
    rw [h, localMap_refl_one, Submodule.map_id]

/-- The vectors supported on a finite set `S` of registers form a space isomorphic to the
symplectic space of the registers of `S`. -/
private def supportedEquivK [DecidableEq ι] (S : Finset ι) :
    (supported (S : Set ι) : Submodule K (Symp ι K)) ≃ₗ[K] Symp {i // i ∈ S} K where
  toFun v := comap Subtype.val v.val
  invFun w :=
    ⟨mk (fun i => if h : i ∈ S then x w ⟨i, h⟩ else 0)
      (fun i => if h : i ∈ S then z w ⟨i, h⟩ else 0),
      fun i hi => by
        have hi' : i ∉ S := hi
        simp [hi']⟩
  map_add' _ _ := map_add _ _ _
  map_smul' _ _ := map_smul _ _ _
  left_inv v := by
    apply Subtype.ext
    funext j
    rcases j with i | i <;> by_cases hi : i ∈ S
    · simp [hi]
    · simp [hi, (v.property i hi).1]
    · simp [hi]
    · simp [hi, (v.property i hi).2]
  right_inv w := by
    funext j
    rcases j with ⟨i, hi⟩ | ⟨i, hi⟩ <;> simp [hi]

/-- The vectors supported on a finite set `S` of registers form a space of dimension
`2 |S|`. -/
private theorem finrank_supportedK (S : Finset ι) :
    finrank K (supported (S : Set ι) : Submodule K (Symp ι K)) = 2 * S.card := by
  classical
  rw [(supportedEquivK S).finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_sum,
    Fintype.card_coe, two_mul]

variable [Fintype ι]

/-- The dual of the space of vectors supported on `s` is the space of vectors supported on the
complement of `s`. -/
private theorem dual_supportedK (s : Set ι) :
    dual (supported s : Submodule K (Symp ι K)) = supported sᶜ := by
  classical
  refine le_antisymm (fun w hw i hi => ?_)
    (fun w hw v hv => form_eq_zero_of_disjoint disjoint_compl_right hv hw)
  have his : i ∈ s := Set.notMem_compl_iff.mp hi
  have h1 : mk (0 : ι → K) (Pi.single i (1 : K)) ∈ supported s := fun j hj => by
    have hji : j ≠ i := fun h => hj (h ▸ his)
    simp [hji]
  have h2 : mk (Pi.single i (1 : K)) (0 : ι → K) ∈ supported s := fun j hj => by
    have hji : j ≠ i := fun h => hj (h ▸ his)
    simp [hji]
  have hx := hw _ h1
  have hz := hw _ h2
  simp only [form_apply, z_mk, x_mk, zero_dotProduct, single_dotProduct, one_mul,
    sub_zero, zero_sub, neg_eq_zero, x_apply] at hx hz
  exact ⟨hx, hz⟩

variable [DecidableEq ι]

/-- **Dimension of the dual vectors supported on a set of registers**: for a subspace `V` and
a set `s` of registers, `dim (V^⊥ ∩ F_s) + dim V = 2 |s| + dim (V ∩ F_{sᶜ})`, where `F_s` is
the space of vectors supported on `s`. -/
theorem finrank_dual_inf_supportedK_add (V : Submodule K (Symp ι K)) (s : Finset ι) :
    finrank K ↥(dual V ⊓ supported (s : Set ι)) + finrank K V =
      2 * s.card + finrank K ↥(V ⊓ supported ((sᶜ : Finset ι) : Set ι)) := by
  have h1 : dual V ⊓ supported (s : Set ι) = dual (V ⊔ supported ((sᶜ : Finset ι) : Set ι)) := by
    rw [show dual (V ⊔ supported ((sᶜ : Finset ι) : Set ι)) =
        dual V ⊓ dual (supported ((sᶜ : Finset ι) : Set ι)) from
      LinearMap.BilinForm.orthogonal_sup, dual_supportedK, Finset.coe_compl, compl_compl]
  have h2 := finrank_add_finrank_dual (V ⊔ supported ((sᶜ : Finset ι) : Set ι))
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq V (supported ((sᶜ : Finset ι) : Set ι))
  rw [finrank_supportedK, Finset.card_compl] at h3
  have h4 := Finset.card_le_univ s
  rw [h1]
  omega

end Symp

namespace FiveRegister

variable {K : Type*} [Field K] [DecidableEq K]

/-- For an isotropic subspace `V` of rank four on five registers whose dual has no vector of
weight below three outside it, and a pair `t` of registers, the vectors of `V` supported on `t`
and those supported on the complement of `t` form spaces of the same dimension. -/
private theorem finrank_inf_supported_pair {V : Submodule K (Symp (Fin 5) K)}
    (hV : Symp.IsIsotropic V) (hr : finrank K V = 4)
    (hd : ∀ v ∈ Symp.dual V, Symp.weight v < 3 → v ∈ V) {t : Finset (Fin 5)}
    (ht : t.card = 2) :
    finrank K ↥(V ⊓ Symp.supported (t : Set (Fin 5))) =
      finrank K ↥(V ⊓ Symp.supported ((tᶜ : Finset (Fin 5)) : Set (Fin 5))) := by
  have h := Symp.finrank_dual_inf_supportedK_add V t
  have heq : Symp.dual V ⊓ Symp.supported (t : Set (Fin 5)) =
      V ⊓ Symp.supported (t : Set (Fin 5)) := by
    refine le_antisymm (fun v hv => ⟨hd v hv.1 ?_, hv.2⟩)
      (inf_le_inf_right _ (Symp.isIsotropic_iff_le_dual.1 hV))
    have := Finset.card_le_card (Finset.coe_subset.1 (Symp.mem_supported_iff.1 hv.2))
    rw [Symp.weight]
    omega
  rw [heq, hr, ht] at h
  omega

/-- **The stabilizer of a five-register code of distance three with one logical register is
pure**: an isotropic subspace of rank four on five registers, whose dual has no vector of weight
below three outside it, has no nonzero vector of weight at most three. So any two registers
determine a vector of the stabilizer. -/
theorem eq_zero_of_mem_of_weight_le_three {V : Submodule K (Symp (Fin 5) K)}
    (hV : Symp.IsIsotropic V) (hr : finrank K V = 4)
    (hd : ∀ v ∈ Symp.dual V, Symp.weight v < 3 → v ∈ V) {v : Symp (Fin 5) K} (hv : v ∈ V)
    (hw : Symp.weight v ≤ 3) : v = 0 := by
  obtain ⟨u, hsu, hu⟩ := Finset.exists_superset_card_eq (n := 3) hw (by simp)
  have hvu : v ∈ V ⊓ Symp.supported (u : Set (Fin 5)) :=
    ⟨hv, Symp.mem_supported_iff.2 (Finset.coe_subset.2 hsu)⟩
  rw [← Symp.support_eq_empty, Finset.eq_empty_iff_forall_notMem]
  intro i hi
  have hiu : i ∈ u := hsu hi
  have hp : (u.erase i).card = 2 := by rw [Finset.card_erase_of_mem hiu, hu]
  have huc : uᶜ.card = 2 := by rw [Finset.card_compl, hu, Fintype.card_fin]
  have h1 := finrank_inf_supported_pair hV hr hd hp
  have h2 := finrank_inf_supported_pair hV hr hd huc
  rw [compl_compl] at h2
  have h3 := Submodule.finrank_mono (inf_le_inf_left V (Symp.supported_mono (K := K)
    (Finset.coe_subset.2 (Finset.compl_subset_compl.2 (Finset.erase_subset i u)))))
  have heq := Submodule.eq_of_le_of_finrank_le (inf_le_inf_left V (Symp.supported_mono
    (Finset.coe_subset.2 (Finset.erase_subset i u)))) (by omega)
  rw [← heq] at hvu
  simpa using Symp.mem_supported_iff.1 hvu.2 (Finset.mem_coe.2 hi)

end FiveRegister
