/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Qudit.PrimePowerCodesExtra

/-!
# Table 3.2 read for qudits, and two inequivalent `[[5, 1, 3]]_5` codes

Gottesman (Section 8.2.2, p. 134) remarks that the stabilizer of the five-qubit code in
Table 3.2, `XZZXI, IXZZX, XIXZZ, ZXIXZ`, read with the qudit Pauli operators `X` and `Z`, also
gives a `[[5, 1, 3]]_p` code, but a non-cyclic one, whereas the code of Table 8.1 is cyclic; and
that there are several inequivalent five-qudit codes for qudit dimension at least three.

Over every field `K`, the `K`-span of the rows of Table 3.2 (`FiveRegister.tableSubspace`) is the
image of the span of Table 8.1 (`FiveRegister.subspace`) under one-register maps of determinant
one and the exchange of registers `2` and `4`. Such a map preserves the symplectic form, the
weight and duals, so the Table 3.2 subspace is isotropic of rank four with no nonzero vector of
weight below three in its dual: a true `[[5, 1, 3]]_q` code for odd `q`
(`FieldStabCode.fiveTable`). The cyclic shift of the registers preserves Table 8.1 but preserves
Table 3.2 exactly in characteristic two.

For the inequivalence, the polynomial `[[5, 1, 3]]_5` code of Section 8.3.2 is a CSS code with a
local isotropic pencil, which the code of Table 8.1 has over no field; so the two `[[5, 1, 3]]_5`
codes are not related by a permutation of the registers and invertible `2 × 2` maps on each
register. Together with `FieldStabCode.exists_polynomial_five_one_three_not_locallyEquivalent`
(every `q > 5`) this gives inequivalent five-qudit codes for every odd prime power `q ≥ 5`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March
2026), Section 8.2.2 (Table 8.1 and the remarks after it, p. 134-135), Section 8.3.2 (p. 138),
Table 3.2.

## Main definitions

* `FiveRegister.tableGen`, `FiveRegister.tableSubspace`: Table 3.2 over a field.
* `FieldStabCode.fiveTable`: the `[[5, 1, 3]]_q` code of Table 3.2 for odd `q`.

## Main statements

* `Symp.form_localMap`, `Symp.weight_localMap`, `Symp.dual_map_localMap`: local maps of
  determinant one preserve the form and duals; invertible local maps preserve weights.
* `FiveRegister.map_localMap_subspace`, `FiveRegister.locallyEquivalent_subspace_tableSubspace`.
* `FiveRegister.isIsotropic_tableSubspace`, `finrank_tableSubspace`,
  `eq_zero_of_mem_dual_tableSubspace_of_weight_lt_three`.
* `FiveRegister.map_rotate_subspace`, `FiveRegister.map_rotate_tableSubspace_eq_iff`.
* `FieldStabCode.isTrue_fiveTable`, `numLogicalF_fiveTable`, `distance_fiveTable`.
* `FieldStabCode.hasLocalIsotropicPencil_hatF_polynomialFive`,
  `FieldStabCode.not_locallyEquivalent_hatF_polynomialFive_fiveRegister`.
-/

open Module

namespace Symp

variable {K : Type*} [Field K] {ι : Type*}

/-- The `x` part of a local map at register `j`. -/
@[simp] theorem x_localMap (π : ι ≃ ι) (M : ι → Matrix (Fin 2) (Fin 2) K) (v : Symp ι K)
    (j : ι) : x (localMap π M v) j = M j 0 0 * x v (π j) + M j 0 1 * z v (π j) :=
  rfl

/-- The `z` part of a local map at register `j`. -/
@[simp] theorem z_localMap (π : ι ≃ ι) (M : ι → Matrix (Fin 2) (Fin 2) K) (v : Symp ι K)
    (j : ι) : z (localMap π M v) j = M j 1 0 * x v (π j) + M j 1 1 * z v (π j) :=
  rfl

/-- A local map with invertible blocks preserves the dimension. -/
theorem finrank_map_localMap {π : ι ≃ ι} {M : ι → Matrix (Fin 2) (Fin 2) K}
    (hM : ∀ j, (M j).det ≠ 0) (V : Submodule K (Symp ι K)) :
    finrank K (V.map (localMap π M)) = finrank K V :=
  (Submodule.equivMapOfInjective _ (localMap_injective hM) V).finrank_eq.symm

/-- A local map with invertible blocks is surjective. -/
theorem localMap_surjective [Finite ι] {π : ι ≃ ι} {M : ι → Matrix (Fin 2) (Fin 2) K}
    (hM : ∀ j, (M j).det ≠ 0) : Function.Surjective (localMap π M) :=
  LinearMap.injective_iff_surjective.1 (localMap_injective hM)

/-- Membership of an image under a local map with invertible blocks. -/
theorem localMap_mem_map_iff {π : ι ≃ ι} {M : ι → Matrix (Fin 2) (Fin 2) K}
    (hM : ∀ j, (M j).det ≠ 0) {V : Submodule K (Symp ι K)} {v : Symp ι K} :
    localMap π M v ∈ V.map (localMap π M) ↔ v ∈ V := by
  refine ⟨fun ⟨u, hu, h⟩ => localMap_injective hM h ▸ hu, fun h => ⟨v, h, rfl⟩⟩

variable [Fintype ι]

/-- The symplectic form is the sum of the forms of the registers. -/
theorem form_eq_sum_localForm (v w : Symp ι K) : form v w = ∑ j, localForm j v w := by
  simp only [form_apply, localForm, dotProduct, ← Finset.sum_sub_distrib]

/-- A local map whose blocks have determinant one preserves the symplectic form. -/
theorem form_localMap {π : ι ≃ ι} {M : ι → Matrix (Fin 2) (Fin 2) K} (hM : ∀ j, (M j).det = 1)
    (v w : Symp ι K) : form (localMap π M v) (localMap π M w) = form v w := by
  simp only [form_eq_sum_localForm, localForm_localMap, hM, one_mul]
  exact Equiv.sum_comp π (fun j => localForm j v w)

/-- A local map of determinant one carries the dual of `V` onto the dual of the image of `V`. -/
theorem dual_map_localMap {π : ι ≃ ι} {M : ι → Matrix (Fin 2) (Fin 2) K}
    (hM : ∀ j, (M j).det = 1) (V : Submodule K (Symp ι K)) :
    dual (V.map (localMap π M)) = (dual V).map (localMap π M) := by
  have hM' : ∀ j, (M j).det ≠ 0 := fun j => by rw [hM]; exact one_ne_zero
  ext w'
  obtain ⟨w, rfl⟩ := localMap_surjective (π := π) hM' w'
  rw [localMap_mem_map_iff hM', mem_dual, mem_dual]
  constructor
  · intro h u hu
    rw [← form_localMap hM]
    exact h _ ⟨u, hu, rfl⟩
  · rintro h _ ⟨u, hu, rfl⟩
    rw [form_localMap hM]
    exact h u hu

/-- A local map of determinant one preserves isotropy. -/
theorem IsIsotropic.map_localMap {π : ι ≃ ι} {M : ι → Matrix (Fin 2) (Fin 2) K}
    (hM : ∀ j, (M j).det = 1) {V : Submodule K (Symp ι K)} (hV : IsIsotropic V) :
    IsIsotropic (V.map (localMap π M)) := by
  rw [isIsotropic_iff_le_dual, dual_map_localMap hM]
  exact Submodule.map_mono (isIsotropic_iff_le_dual.1 hV)

variable [DecidableEq K]

/-- A local map with invertible blocks moves supports along the permutation. -/
theorem mem_support_localMap {π : ι ≃ ι} {M : ι → Matrix (Fin 2) (Fin 2) K}
    (hM : ∀ j, (M j).det ≠ 0) (v : Symp ι K) (j : ι) :
    j ∈ support (localMap π M v) ↔ π j ∈ support v := by
  rw [← not_iff_not, notMem_support, notMem_support]
  change x (localMap π M v) j = 0 ∧ z (localMap π M v) j = 0 ↔
    x v (π j) = 0 ∧ z v (π j) = 0
  rw [x_localMap, z_localMap]
  constructor
  · rintro ⟨h1, h2⟩
    have hd := hM j
    rw [Matrix.det_fin_two] at hd
    constructor
    · refine (mul_eq_zero.1 ?_).resolve_left hd
      linear_combination M j 1 1 * h1 - M j 0 1 * h2
    · refine (mul_eq_zero.1 ?_).resolve_left hd
      linear_combination M j 0 0 * h2 - M j 1 0 * h1
  · rintro ⟨h1, h2⟩
    simp [h1, h2]

/-- A local map with invertible blocks preserves the weight. -/
theorem weight_localMap {π : ι ≃ ι} {M : ι → Matrix (Fin 2) (Fin 2) K}
    (hM : ∀ j, (M j).det ≠ 0) (v : Symp ι K) : weight (localMap π M v) = weight v := by
  have h : support (localMap π M v) = (support v).map π.symm.toEmbedding := by
    ext j
    rw [mem_support_localMap hM, Finset.mem_map_equiv, Equiv.symm_symm]
  rw [weight, weight, h, Finset.card_map]

end Symp

namespace FiveRegister

variable (K : Type*) [Field K]

/-- The rows `XZZXI, IXZZX, XIXZZ, ZXIXZ` of Table 3.2 read with the qudit `X` and `Z`: the
`k`-th row has `X` on registers `k, k + 3` and `Z` on registers `k + 1, k + 2` (indices
mod `5`) (Gottesman, Table 3.2 and Section 8.2.2, p. 134). -/
def tableGen (k : Fin 4) : Symp (Fin 5) K :=
  Symp.mk (fun i => if i = k.castSucc ∨ i = k.castSucc + 3 then 1 else 0)
    (fun i => if i = k.castSucc + 1 ∨ i = k.castSucc + 2 then 1 else 0)

/-- The `K`-span of the rows of Table 3.2. -/
def tableSubspace : Submodule K (Symp (Fin 5) K) :=
  Submodule.span K (Set.range (tableGen K))

/-- The one-register maps carrying Table 8.1 to Table 3.2, after exchanging registers `2`
and `4`. -/
def tableLocal : Fin 5 → Matrix (Fin 2) (Fin 2) K :=
  ![!![-1, 1; 0, -1], !![-1, 1; 0, -1], !![0, -1; 1, 0], !![1, 0; -1, 1], !![0, -1; 1, 0]]

/-- The one-register maps from Table 8.1 to Table 3.2 have determinant one. -/
theorem det_tableLocal (j : Fin 5) : (tableLocal K j).det = 1 := by
  fin_cases j <;> simp [tableLocal, Matrix.det_fin_two]

/-- The one-register maps from Table 8.1 to Table 3.2 are invertible. -/
theorem det_tableLocal_ne_zero (j : Fin 5) : (tableLocal K j).det ≠ 0 := by
  rw [det_tableLocal]; exact one_ne_zero

/-- The local map from Table 8.1 to Table 3.2. -/
abbrev tableMap : Symp (Fin 5) K →ₗ[K] Symp (Fin 5) K :=
  Symp.localMap (Equiv.swap 2 4) (tableLocal K)

/-- The images of the generators of Table 8.1 under `tableMap` in terms of the rows of
Table 3.2. -/
theorem tableMap_gen4 :
    tableMap K (gen4 K 0) = -tableGen K 0 + tableGen K 1 ∧ tableMap K (gen4 K 1) = -tableGen K 1 ∧
      tableMap K (gen4 K 2) = tableGen K 2 ∧
      tableMap K (gen4 K 3) = -tableGen K 2 + tableGen K 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · apply Symp.ext_xz <;> funext i <;>
      simp only [Symp.x_localMap, Symp.z_localMap, map_add, map_neg, Pi.add_apply,
        Pi.neg_apply] <;> fin_cases i <;>
      simp [tableLocal, gen4, genSymp, tableGen, Equiv.swap_apply_def]

/-- **Table 3.2 is the image of Table 8.1** under one-register maps of determinant one and the
exchange of registers `2` and `4` (Gottesman, Section 8.2.2, p. 134: the stabilizer of
Table 3.2 could be used instead of Table 8.1). -/
theorem map_localMap_subspace :
    (subspace K).map (Symp.localMap (Equiv.swap 2 4) (tableLocal K)) = tableSubspace K := by
  obtain ⟨h0, h1, h2, h3⟩ := tableMap_gen4 K
  rw [subspace, Submodule.map_span, ← Set.range_comp, tableSubspace]
  have hT : ∀ k, tableGen K k ∈ Submodule.span K (Set.range (tableGen K)) :=
    fun k => Submodule.subset_span ⟨k, rfl⟩
  have hL : ∀ k, tableMap K (gen4 K k) ∈
      Submodule.span K (Set.range (Symp.localMap (Equiv.swap 2 4) (tableLocal K) ∘ gen4 K)) :=
    fun k => Submodule.subset_span ⟨k, rfl⟩
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    fin_cases k
    · change tableMap K (gen4 K 0) ∈ _
      rw [h0]; exact add_mem (neg_mem (hT 0)) (hT 1)
    · change tableMap K (gen4 K 1) ∈ _
      rw [h1]; exact neg_mem (hT 1)
    · change tableMap K (gen4 K 2) ∈ _
      rw [h2]; exact hT 2
    · change tableMap K (gen4 K 3) ∈ _
      rw [h3]; exact add_mem (neg_mem (hT 2)) (hT 3)
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    have e0 : tableGen K 0 = -tableMap K (gen4 K 0) - tableMap K (gen4 K 1) := by
      rw [h0, h1]; abel
    have e1 : tableGen K 1 = -tableMap K (gen4 K 1) := by rw [h1, neg_neg]
    have e3 : tableGen K 3 = tableMap K (gen4 K 2) + tableMap K (gen4 K 3) := by
      rw [h2, h3]; abel
    fin_cases k
    · exact e0 ▸ sub_mem (neg_mem (hL 0)) (hL 1)
    · exact e1 ▸ neg_mem (hL 1)
    · exact h2 ▸ hL 2
    · exact e3 ▸ add_mem (hL 2) (hL 3)

/-- Table 8.1 and Table 3.2 are locally equivalent over every field. -/
theorem locallyEquivalent_subspace_tableSubspace :
    Symp.LocallyEquivalent (subspace K) (tableSubspace K) :=
  ⟨_, _, det_tableLocal_ne_zero K, map_localMap_subspace K⟩

/-- The rows of Table 3.2 commute, over every field. -/
theorem isIsotropic_tableSubspace : Symp.IsIsotropic (tableSubspace K) := by
  rw [← map_localMap_subspace]
  exact (isIsotropic_subspace K).map_localMap (det_tableLocal K)

/-- The four rows of Table 3.2 are independent, over every field. -/
theorem finrank_tableSubspace : finrank K (tableSubspace K) = 4 := by
  rw [← map_localMap_subspace, Symp.finrank_map_localMap (det_tableLocal_ne_zero K),
    finrank_subspace]

/-- **Distance three for Table 3.2 over every field**: every vector of the symplectic dual of
weight less than three is zero (Gottesman, Section 8.2.2, p. 134). -/
theorem eq_zero_of_mem_dual_tableSubspace_of_weight_lt_three [DecidableEq K]
    {v : Symp (Fin 5) K} (hv : v ∈ Symp.dual (tableSubspace K)) (hw : Symp.weight v < 3) :
    v = 0 := by
  rw [← map_localMap_subspace, Symp.dual_map_localMap (det_tableLocal K)] at hv
  obtain ⟨u, hu, rfl⟩ := hv
  rw [Symp.weight_localMap (det_tableLocal_ne_zero K)] at hw
  rw [eq_zero_of_mem_dual_of_weight_lt_three K hu hw, map_zero]

/-- A logical vector of Table 3.2, the image of `logicalSymp`. -/
def tableLogical : Symp (Fin 5) K :=
  tableMap K (logicalSymp K)

/-- The logical vector of Table 3.2 commutes with every row. -/
theorem tableLogical_mem_dual : tableLogical K ∈ Symp.dual (tableSubspace K) := by
  rw [← map_localMap_subspace, Symp.dual_map_localMap (det_tableLocal K)]
  exact ⟨_, logicalSymp_mem_dual K, rfl⟩

/-- The logical vector of Table 3.2 is not in the stabilizer. -/
theorem tableLogical_notMem : tableLogical K ∉ tableSubspace K := by
  rw [← map_localMap_subspace, tableLogical, Symp.localMap_mem_map_iff (det_tableLocal_ne_zero K)]
  exact logicalSymp_notMem K

/-- The logical vector of Table 3.2 has weight three. -/
theorem weight_tableLogical [DecidableEq K] : Symp.weight (tableLogical K) = 3 := by
  rw [tableLogical, Symp.weight_localMap (det_tableLocal_ne_zero K), weight_logicalSymp]

/-- The cyclic shift of the registers, `v ↦ (v_{j + 1})_j`. -/
abbrev rotMap : Symp (Fin 5) K →ₗ[K] Symp (Fin 5) K :=
  Symp.localMap (finRotate 5) fun _ => 1

/-- The cyclic shift sends the generators of Table 8.1 to generators of Table 8.1. -/
theorem rotMap_gen4 :
    rotMap K (gen4 K 0) = genSymp K 4 ∧ rotMap K (gen4 K 1) = genSymp K 0 ∧
      rotMap K (gen4 K 2) = genSymp K 1 ∧ rotMap K (gen4 K 3) = genSymp K 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · apply Symp.ext_xz <;> funext i <;>
      simp only [Symp.x_localMap, Symp.z_localMap] <;> fin_cases i <;>
      simp [gen4, genSymp, finRotate_apply]

/-- The identity blocks of the cyclic shift are invertible. -/
theorem det_one_ne_zero (j : Fin 5) :
    ((fun _ : Fin 5 => (1 : Matrix (Fin 2) (Fin 2) K)) j).det ≠ 0 := by
  simp

/-- **Table 8.1 is cyclic** (Gottesman, Section 8.2.2, p. 134): the cyclic shift of the
registers preserves its span, over every field. -/
theorem map_rotate_subspace :
    (subspace K).map (Symp.localMap (finRotate 5) fun _ => 1) = subspace K := by
  obtain ⟨h0, h1, h2, h3⟩ := rotMap_gen4 K
  refine Submodule.eq_of_le_of_finrank_eq ?_
    (Symp.finrank_map_localMap (det_one_ne_zero K) _)
  rw [subspace, Submodule.map_span, Submodule.span_le, ← subspace]
  rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
  fin_cases k
  · change rotMap K (gen4 K 0) ∈ _
    rw [h0]; exact genSymp_mem_subspace K 4
  · change rotMap K (gen4 K 1) ∈ _
    rw [h1]; exact genSymp_mem_subspace K 0
  · change rotMap K (gen4 K 2) ∈ _
    rw [h2]; exact genSymp_mem_subspace K 1
  · change rotMap K (gen4 K 3) ∈ _
    rw [h3]; exact genSymp_mem_subspace K 2

/-- The cyclic shift of the first row `XZZXI` of Table 3.2: `ZZXIX`. -/
def tableShift : Symp (Fin 5) K :=
  Symp.mk ![0, 0, 1, 0, 1] ![1, 1, 0, 0, 0]

/-- The cyclic shift sends the rows `1, 2, 3` of Table 3.2 to the rows `0, 1, 2`, and the
row `0` to `ZZXIX`. -/
theorem rotMap_tableGen :
    rotMap K (tableGen K 0) = tableShift K ∧ rotMap K (tableGen K 1) = tableGen K 0 ∧
      rotMap K (tableGen K 2) = tableGen K 1 ∧ rotMap K (tableGen K 3) = tableGen K 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · apply Symp.ext_xz <;> funext i <;>
      simp only [Symp.x_localMap, Symp.z_localMap] <;> fin_cases i <;>
      simp [tableGen, tableShift, finRotate_apply]

/-- A vector orthogonal to every row of Table 3.2 that pairs to `2` with `tableShift`. -/
def tableWitness : Symp (Fin 5) K :=
  Symp.mk ![-1, -1, 0, -1, 0] ![-1, -1, 0, 0, 0]

/-- `tableWitness` is orthogonal to every row of Table 3.2. -/
theorem form_tableWitness_tableGen (k : Fin 4) :
    Symp.form (tableWitness K) (tableGen K k) = 0 := by
  fin_cases k <;> simp [tableWitness, tableGen, Symp.form_apply, dotProduct, Fin.sum_univ_five]

/-- `tableWitness` pairs to `2` with the shifted row `ZZXIX`. -/
theorem form_tableWitness_tableShift : Symp.form (tableWitness K) (tableShift K) = 2 := by
  simp [tableWitness, tableShift, Symp.form_apply, dotProduct, Fin.sum_univ_five]
  norm_num

/-- **Table 3.2 is cyclic exactly in characteristic two** (Gottesman, Section 8.2.2, p. 134:
Table 3.2 "would give us a non-cyclic `[[5, 1, 3]]_p` code"): the cyclic shift of the registers
preserves the span of Table 3.2 if and only if `2 = 0` in `K`. -/
theorem map_rotate_tableSubspace_eq_iff :
    (tableSubspace K).map (Symp.localMap (finRotate 5) fun _ => 1) = tableSubspace K ↔
      (2 : K) = 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := rotMap_tableGen K
  constructor
  · intro h
    have hw : tableShift K ∈ tableSubspace K := by
      rw [← h, ← h0]
      exact ⟨_, Submodule.subset_span ⟨0, rfl⟩, rfl⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hw
    have := congrArg (Symp.form (tableWitness K)) hc
    simp only [map_sum, map_smul, form_tableWitness_tableGen, smul_zero, Finset.sum_const_zero,
      form_tableWitness_tableShift] at this
    exact this.symm
  · intro h2K
    refine Submodule.eq_of_le_of_finrank_eq ?_
      (Symp.finrank_map_localMap (det_one_ne_zero K) _)
    have hT : ∀ k, tableGen K k ∈ tableSubspace K := fun k => Submodule.subset_span ⟨k, rfl⟩
    have hS : tableShift K = tableGen K 0 + tableGen K 1 + tableGen K 2 + tableGen K 3 := by
      have h11 : (1 : K) + 1 = 0 := by rw [one_add_one_eq_two, h2K]
      apply Symp.ext_xz <;> funext i <;> fin_cases i <;>
        simp [tableGen, tableShift, h11]
    rw [tableSubspace, Submodule.map_span, Submodule.span_le, ← tableSubspace]
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    fin_cases k
    · change rotMap K (tableGen K 0) ∈ _
      rw [h0, hS]; exact add_mem (add_mem (add_mem (hT 0) (hT 1)) (hT 2)) (hT 3)
    · change rotMap K (tableGen K 1) ∈ _
      rw [h1]; exact hT 0
    · change rotMap K (tableGen K 2) ∈ _
      rw [h2]; exact hT 1
    · change rotMap K (tableGen K 3) ∈ _
      rw [h3]; exact hT 2

end FiveRegister

namespace FieldStabCode

variable {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Algebra (ZMod p) F] [Finite F]

/-- **The `[[5, 1, 3]]_q` code of Table 3.2 for odd `q`** (Gottesman, Section 8.2.2, p. 134:
"we could also have used the same stabilizer as for the qubit version of the code (table 3.2)"),
over `F = GF(q)` with all multiples `γ M` of the rows. -/
noncomputable def fiveTable (hp : Odd p) : FieldStabCode p F (Fin 5) :=
  ofIsotropicF hp (FiveRegister.tableSubspace F) (FiveRegister.isIsotropic_tableSubspace F)

/-- The code of Table 3.2 is a true `GF(q)` code. -/
theorem isTrue_fiveTable (hp : Odd p) : (fiveTable (F := F) hp).IsTrue :=
  isTrue_ofIsotropicF _ _ _

/-- The code of Table 3.2 has four `GF(q)` generators. -/
theorem rankF_fiveTable (hp : Odd p) :
    (fiveTable (F := F) hp).rankF (isTrue_fiveTable hp) = 4 :=
  (rankF_ofIsotropicF hp _ _).trans (FiveRegister.finrank_tableSubspace F)

/-- The code of Table 3.2 encodes one register of dimension `q`. -/
theorem numLogicalF_fiveTable (hp : Odd p) :
    (fiveTable (F := F) hp).numLogicalF (isTrue_fiveTable hp) = 1 := by
  have h := (fiveTable (F := F) hp).rankF_add_numLogicalF (isTrue_fiveTable hp)
  rw [rankF_fiveTable, Fintype.card_fin] at h
  omega

/-- The trace dual of the code of Table 3.2 is the symplectic dual over `GF(q)`. -/
theorem traceDual_hat_fiveTable (hp : Odd p) :
    Symp.traceDual p (fiveTable (F := F) hp).hat =
      (Symp.dual (FiveRegister.tableSubspace F)).restrictScalars (ZMod p) := by
  rw [fiveTable, hat_ofIsotropicF, Symp.traceDual_restrictScalars]

variable [DecidableEq F]

/-- **The code of Table 3.2 has distance three** for every odd `q` (Gottesman, Section 8.2.2,
p. 134: Table 3.2 "would give us a non-cyclic `[[5, 1, 3]]_p` code"). -/
theorem distance_fiveTable (hp : Odd p) : (fiveTable (F := F) hp).distance = 3 := by
  refine le_antisymm ?_ (le_distance_iff.2 ?_)
  · have h := distance_le_weight (S := fiveTable (F := F) hp)
      (v := FiveRegister.tableLogical F) ?_ ?_
    · rwa [FiveRegister.weight_tableLogical] at h
    · rw [traceDual_hat_fiveTable, Submodule.restrictScalars_mem]
      exact FiveRegister.tableLogical_mem_dual F
    · rw [fiveTable, hat_ofIsotropicF, Submodule.restrictScalars_mem]
      exact FiveRegister.tableLogical_notMem F
  · rw [distGE_iff_symp, traceDual_hat_fiveTable]
    intro v hv hw
    rw [FiveRegister.eq_zero_of_mem_dual_tableSubspace_of_weight_lt_three F hv hw]
    exact Submodule.zero_mem _

end FieldStabCode

namespace FieldStabCode

attribute [local instance] FieldDistTwo.fact_prime_five

open LinearCode

/-- The constants and the identity function on `GF(5)` are evaluations of polynomials of degree
less than two. -/
theorem one_mem_and_id_mem_reedSolomon_two :
    (fun _ => 1 : ZMod 5 → ZMod 5) ∈ reedSolomon (id : ZMod 5 → ZMod 5) 2 ∧
      (id : ZMod 5 → ZMod 5) ∈ reedSolomon (id : ZMod 5 → ZMod 5) 2 := by
  rw [reedSolomon_eq_ofGenerator, mem_ofGenerator, mem_ofGenerator]
  refine ⟨⟨![1, 0], ?_⟩, ⟨![0, 1], ?_⟩⟩ <;>
    funext j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]

/-- **The `q = 5` polynomial code has a local isotropic pencil**: its stabilizer is the CSS
subspace of `RS₃`, whose `X` and `Z` parts both contain the evaluations of `1` and of `x`. -/
theorem hasLocalIsotropicPencil_hatF_polynomialFive :
    Symp.HasLocalIsotropicPencil (polynomialFive.hatF isTrue_polynomialFive) := by
  obtain ⟨h1, hid⟩ := one_mem_and_id_mem_reedSolomon_two
  have hmem : ∀ a b : ZMod 5 → ZMod 5, a ∈ reedSolomon (id : ZMod 5 → ZMod 5) 2 →
      b ∈ reedSolomon (id : ZMod 5 → ZMod 5) 2 →
      Symp.mk a b ∈ polynomialFive.hatF isTrue_polynomialFive := by
    intro a b ha hb
    change _ ∈ (ofCSS (p := 5) dual_reedSolomon_three_le).hatF
      (isTrue_ofCSS dual_reedSolomon_three_le)
    rw [hatF_ofCSS, Symp.mem_cssSubspace, Symp.x_mk, Symp.z_mk,
      dual_reedSolomon_three]
    exact ⟨ha, hb⟩
  have h0 := Submodule.zero_mem (reedSolomon (id : ZMod 5 → ZMod 5) 2)
  refine ⟨_, hmem _ _ h1 h0, _, hmem _ _ hid h0, _, hmem _ _ h0 h1, _, hmem _ _ h0 hid, ?_,
    fun j => ⟨?_, ?_, ?_⟩⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    have e : ∀ s : ZMod 5 ⊕ ZMod 5, (∑ i, c i • ![Symp.mk (fun _ => (1 : ZMod 5)) 0,
        Symp.mk id 0, Symp.mk 0 (fun _ => 1), Symp.mk 0 id] i) s = 0 :=
      fun s => congrFun hc s
    have a0 := e (Sum.inl 0)
    have a1 := e (Sum.inl 1)
    have b0 := e (Sum.inr 0)
    have b1 := e (Sum.inr 1)
    simp [Fin.sum_univ_four] at a0 a1 b0 b1
    intro i
    fin_cases i <;> simp_all
  · simp [Symp.localForm]
  · simp [Symp.localForm]
  · simp [Symp.localForm]

/-- **Two `[[5, 1, 3]]_5` codes that are not locally equivalent** (Gottesman, Section 8.2.2,
p. 134-135: "there are multiple inequivalent 5-qudit codes for qudit dimension `p ≥ 3`"): the
code of Table 8.1 and the polynomial code of Section 8.3.2 over `GF(5)` are not related, in
either direction, by a permutation of the registers and invertible `2 × 2` maps on each register.

The book claims inequivalent five-qudit codes for every prime `p ≥ 3` (L6908–6912). This theorem is
`p = 5`; every field with more than five elements is
`FieldStabCode.exists_polynomial_five_one_three_not_locallyEquivalent`, and for `p = 3` the claim
fails among stabilizer codes (`QuditStabCode.exists_localMap_hat_eq_of_five_one_three`). -/
theorem not_locallyEquivalent_hatF_polynomialFive_fiveRegister :
    ¬ Symp.LocallyEquivalent (FiveRegister.subspace (ZMod 5))
        (polynomialFive.hatF isTrue_polynomialFive) ∧
      ¬ Symp.LocallyEquivalent (polynomialFive.hatF isTrue_polynomialFive)
        (FiveRegister.subspace (ZMod 5)) :=
  ⟨fun h => FiveRegister.not_hasLocalIsotropicPencil
      (h.hasLocalIsotropicPencil_of hasLocalIsotropicPencil_hatF_polynomialFive),
    fun h => FiveRegister.not_hasLocalIsotropicPencil
      (h.hasLocalIsotropicPencil hasLocalIsotropicPencil_hatF_polynomialFive)⟩

end FieldStabCode
