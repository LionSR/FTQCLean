/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Qudit.FiveRegisterPure

/-!
# A normal form for the stabilizers of five-register codes of distance three

Gottesman (Section 8.2.2, p. 134-135) compares the `[[5, 1, 3]]_p` codes up to equivalence.
Over a field `K`, the stabilizer `V` of such a code is pure
(`FiveRegister.eq_zero_of_mem_of_weight_le_three`), so its vectors are determined by their
components `a`, `b` in `K²` at registers `0` and `1`, and the other three components are
invertible linear functions of `a` and of `b`. Invertible maps on the single registers bring `V`
to the subspace

`N(C, D) = {(a, b, a + b, a + C b, a + D b)}`

for two `2 × 2` matrices `C`, `D` such that `C`, `C - 1`, `D`, `D - 1` and `C - D` are
invertible. The single-register maps need not have determinant one, so `N(C, D)` is isotropic
for a weighted sum `∑ j, c j * ω_j` of the symplectic forms of the registers with nonzero
weights, not necessarily for the standard form.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March
2026), Section 8.2.2, p. 134-135.
-/

open Module
open scoped Matrix

namespace FiveRegister

variable {K : Type*} [Field K]

/-- The component at register `j` of the vector of the normal form with parameters `a`, `b`:
`a`, `b`, `a + b`, `a + C b`, `a + D b`. -/
def normalComponent (C D : Matrix (Fin 2) (Fin 2) K) (j : Fin 5) :
    (Fin 2 → K) × (Fin 2 → K) →ₗ[K] (Fin 2 → K) :=
  ![LinearMap.fst K _ _, LinearMap.snd K _ _, LinearMap.fst K _ _ + LinearMap.snd K _ _,
    LinearMap.fst K _ _ + C.mulVecLin ∘ₗ LinearMap.snd K _ _,
    LinearMap.fst K _ _ + D.mulVecLin ∘ₗ LinearMap.snd K _ _] j

/-- The parametrization `(a, b) ↦ (a, b, a + b, a + C b, a + D b)` of the normal form: the
component at a register is its pair `(x | z)`. -/
def normalMap (C D : Matrix (Fin 2) (Fin 2) K) :
    (Fin 2 → K) × (Fin 2 → K) →ₗ[K] Symp (Fin 5) K where
  toFun ab := Symp.mk (fun j => normalComponent C D j ab 0) (fun j => normalComponent C D j ab 1)
  map_add' u w := by
    apply Symp.ext_xz <;> funext j <;> simp [map_add]
  map_smul' c u := by
    apply Symp.ext_xz <;> funext j <;> simp [map_smul]

@[simp] theorem x_normalMap (C D : Matrix (Fin 2) (Fin 2) K) (ab : (Fin 2 → K) × (Fin 2 → K))
    (j : Fin 5) : Symp.x (normalMap C D ab) j = normalComponent C D j ab 0 :=
  rfl

@[simp] theorem z_normalMap (C D : Matrix (Fin 2) (Fin 2) K) (ab : (Fin 2 → K) × (Fin 2 → K))
    (j : Fin 5) : Symp.z (normalMap C D ab) j = normalComponent C D j ab 1 :=
  rfl

/-- The normal form `N(C, D) = {(a, b, a + b, a + C b, a + D b)}`. -/
def normalSubspace (C D : Matrix (Fin 2) (Fin 2) K) : Submodule K (Symp (Fin 5) K) :=
  LinearMap.range (normalMap C D)

/-- The component `(x_j, z_j)` of a symplectic vector at register `j`, as a vector of `K²`. -/
private def reg (j : Fin 5) : Symp (Fin 5) K →ₗ[K] (Fin 2 → K) :=
  LinearMap.pi ![LinearMap.proj j ∘ₗ Symp.x, LinearMap.proj j ∘ₗ Symp.z]

/-- The component at register `j` is the pair `(x_j, z_j)`. -/
private theorem reg_apply (j : Fin 5) (v : Symp (Fin 5) K) :
    reg j v = ![Symp.x v j, Symp.z v j] := by
  ext k
  fin_cases k <;> rfl

/-- A local map without permutation acts on the component at register `j` by `M j`. -/
private theorem reg_localMap (M : Fin 5 → Matrix (Fin 2) (Fin 2) K) (j : Fin 5)
    (v : Symp (Fin 5) K) :
    reg j (Symp.localMap (Equiv.refl _) M v) = M j *ᵥ reg j v := by
  rw [reg_apply, reg_apply, Symp.x_localMap, Symp.z_localMap]
  ext k
  fin_cases k <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The component of the normal form at register `j` is `normalComponent C D j`. -/
private theorem reg_normalMap (C D : Matrix (Fin 2) (Fin 2) K)
    (ab : (Fin 2 → K) × (Fin 2 → K)) (j : Fin 5) :
    reg j (normalMap C D ab) = normalComponent C D j ab := by
  ext k
  fin_cases k <;> rfl

/-- Two symplectic vectors with the same components at all registers are equal. -/
private theorem ext_reg {v w : Symp (Fin 5) K} (h : ∀ j, reg j v = reg j w) : v = w := by
  refine Symp.ext_xz (funext fun j => ?_) (funext fun j => ?_)
  · simpa [reg_apply] using congrFun (h j) 0
  · simpa [reg_apply] using congrFun (h j) 1

/-- If no nonzero vector of the normal form `N(C, D)` has zero components at two distinct
registers, then `C`, `C - 1`, `D`, `D - 1` and `C - D` are invertible. -/
private theorem det_ne_zero_of_pure {C D : Matrix (Fin 2) (Fin 2) K}
    (hN : ∀ w ∈ normalSubspace C D, ∀ i j : Fin 5, i ≠ j → reg i w = 0 → reg j w = 0 → w = 0) :
    C.det ≠ 0 ∧ (C - 1).det ≠ 0 ∧ D.det ≠ 0 ∧ (D - 1).det ≠ 0 ∧ (C - D).det ≠ 0 := by
  have key : ∀ (X : Matrix (Fin 2) (Fin 2) K) (i j : Fin 5), i ≠ j →
      (∀ b, X *ᵥ b = 0 →
        ∃ a, normalComponent C D i (a, b) = 0 ∧ normalComponent C D j (a, b) = 0) →
      X.det ≠ 0 := by
    intro X i j hij h hX
    obtain ⟨b, hb, hXb⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hX
    obtain ⟨a, hi, hj⟩ := h b hXb
    have h0 := hN _ (LinearMap.mem_range_self _ (a, b)) i j hij
      (by rw [reg_normalMap, hi]) (by rw [reg_normalMap, hj])
    have h1 := reg_normalMap C D (a, b) 1
    rw [h0, map_zero] at h1
    exact hb h1.symm
  refine ⟨key C 0 3 (by decide) fun b hb => ⟨0, ?_, ?_⟩,
    key (C - 1) 2 3 (by decide) fun b hb => ⟨-b, ?_, ?_⟩,
    key D 0 4 (by decide) fun b hb => ⟨0, ?_, ?_⟩,
    key (D - 1) 2 4 (by decide) fun b hb => ⟨-b, ?_, ?_⟩,
    key (C - D) 3 4 (by decide) fun b hb => ⟨-(C *ᵥ b), ?_, ?_⟩⟩
  all_goals
    simp only [normalComponent, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.cons_val,
      LinearMap.add_apply, LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.comp_apply,
      Matrix.mulVecLin_apply, zero_add, neg_add_cancel, neg_add_eq_sub, sub_eq_zero] at hb ⊢
  all_goals first | exact hb | exact hb.symm

variable [DecidableEq K]

/-- A register at which a vector has zero component is outside its support. -/
private theorem notMem_support_of_reg {v : Symp (Fin 5) K} {i : Fin 5} (h : reg i v = 0) :
    i ∉ Symp.support v := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [reg_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply,
    Symp.x_apply, Symp.z_apply] at h0 h1
  exact Symp.notMem_support.2 ⟨h0, h1⟩

/-- A vector with zero components at two distinct registers has weight at most three. -/
private theorem weight_le_three_of_reg {v : Symp (Fin 5) K} {i j : Fin 5} (hij : i ≠ j)
    (hi : reg i v = 0) (hj : reg j v = 0) : Symp.weight v ≤ 3 := by
  have hsub : Symp.support v ⊆ (Finset.univ.erase i).erase j := fun k hk =>
    Finset.mem_erase.2 ⟨fun hkj => notMem_support_of_reg hj (hkj ▸ hk),
      Finset.mem_erase.2 ⟨fun hki => notMem_support_of_reg hi (hki ▸ hk), Finset.mem_univ k⟩⟩
  refine (Finset.card_le_card hsub).trans_eq ?_
  rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩),
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]

section Stabilizer

variable {V : Submodule K (Symp (Fin 5) K)}

/-- In the stabilizer of a five-register code of distance three, a vector with zero components
at two distinct registers is zero. -/
private theorem eq_zero_of_reg (hV : Symp.IsIsotropic V) (hr : finrank K V = 4)
    (hd : ∀ v ∈ Symp.dual V, Symp.weight v < 3 → v ∈ V) {v : Symp (Fin 5) K} (hv : v ∈ V)
    {i j : Fin 5} (hij : i ≠ j) (hi : reg i v = 0) (hj : reg j v = 0) : v = 0 :=
  eq_zero_of_mem_of_weight_le_three hV hr hd hv (weight_le_three_of_reg hij hi hj)

/-- The vectors of the stabilizer of a five-register code of distance three are determined by
their components `a`, `b` at registers `0` and `1`: the component at register `i` is
`A i a + B i b`, with `A i` and `B i` invertible for `i ≠ 0, 1`. -/
private theorem exists_reg_eq (hV : Symp.IsIsotropic V) (hr : finrank K V = 4)
    (hd : ∀ v ∈ Symp.dual V, Symp.weight v < 3 → v ∈ V) :
    ∃ A B : Fin 5 → Matrix (Fin 2) (Fin 2) K,
      (∀ v ∈ V, ∀ i, reg i v = A i *ᵥ reg 0 v + B i *ᵥ reg 1 v) ∧
      ∀ i, i ≠ 0 → i ≠ 1 → (A i).det ≠ 0 ∧ (B i).det ≠ 0 := by
  have h01 : (0 : Fin 5) ≠ 1 := by decide
  let P : V →ₗ[K] (Fin 2 → K) × (Fin 2 → K) := (reg 0 ∘ₗ V.subtype).prod (reg 1 ∘ₗ V.subtype)
  have hinj : Function.Injective P := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    exact Subtype.ext (eq_zero_of_reg hV hr hd v.property h01 (congrArg Prod.fst hv)
      (congrArg Prod.snd hv))
  have hsurj : Function.Surjective P :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hr])).1 hinj
  let e := LinearEquiv.ofBijective P ⟨hinj, hsurj⟩
  let g : (Fin 2 → K) × (Fin 2 → K) →ₗ[K] Symp (Fin 5) K := V.subtype ∘ₗ e.symm.toLinearMap
  have hgV : ∀ ab, g ab ∈ V := fun ab => (e.symm ab).property
  have hg : ∀ ab, reg 0 (g ab) = ab.1 ∧ reg 1 (g ab) = ab.2 := fun ab =>
    Prod.ext_iff.1 (e.apply_symm_apply ab)
  have hv_eq : ∀ v ∈ V, v = g (reg 0 v, reg 1 v) := fun v hv => by
    refine sub_eq_zero.1 (eq_zero_of_reg hV hr hd (sub_mem hv (hgV _)) h01 ?_ ?_)
    · rw [map_sub, (hg _).1, sub_self]
    · rw [map_sub, (hg _).2, sub_self]
  have hAB : ∀ ab i, reg i (g ab) =
      LinearMap.toMatrix' (reg i ∘ₗ g ∘ₗ LinearMap.inl K _ _) *ᵥ ab.1 +
        LinearMap.toMatrix' (reg i ∘ₗ g ∘ₗ LinearMap.inr K _ _) *ᵥ ab.2 := by
    intro ab i
    simp only [LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, ← map_add, LinearMap.inl_apply,
      LinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add]
  refine ⟨fun i => LinearMap.toMatrix' (reg i ∘ₗ g ∘ₗ LinearMap.inl K _ _),
    fun i => LinearMap.toMatrix' (reg i ∘ₗ g ∘ₗ LinearMap.inr K _ _), fun v hv i => ?_,
    fun i hi0 hi1 => ⟨fun hdet => ?_, fun hdet => ?_⟩⟩
  · conv_lhs => rw [hv_eq v hv]
    exact hAB _ i
  · obtain ⟨a, ha, hAa⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
    have h0 := eq_zero_of_reg hV hr hd (hgV (a, 0)) hi1
      (by rw [hAB, hAa, Matrix.mulVec_zero, add_zero]) (hg (a, 0)).2
    have ha0 := (hg (a, 0)).1
    rw [h0, map_zero] at ha0
    exact ha ha0.symm
  · obtain ⟨b, hb, hBb⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
    have h0 := eq_zero_of_reg hV hr hd (hgV (0, b)) hi0
      (by rw [hAB, hBb, Matrix.mulVec_zero, zero_add]) (hg (0, b)).1
    have hb0 := (hg (0, b)).2
    rw [h0, map_zero] at hb0
    exact hb hb0.symm

end Stabilizer

/-- **Normal form of a five-register stabilizer of distance three.** An isotropic subspace `V`
of rank four on five registers whose dual has no vector of weight below three outside it is
mapped by invertible maps on the single registers (no permutation) onto a normal form
`N(C, D)` with `C`, `C - 1`, `D`, `D - 1`, `C - D` invertible; the normal form is isotropic for
the weighted sum `∑ j, c j * ω_j` of the forms of the registers, with all `c j` nonzero. -/
theorem exists_localMap_eq_normalSubspace {V : Submodule K (Symp (Fin 5) K)}
    (hV : Symp.IsIsotropic V) (hr : finrank K V = 4)
    (hd : ∀ v ∈ Symp.dual V, Symp.weight v < 3 → v ∈ V) :
    ∃ (M : Fin 5 → Matrix (Fin 2) (Fin 2) K) (C D : Matrix (Fin 2) (Fin 2) K) (c : Fin 5 → K),
      (∀ j, (M j).det ≠ 0) ∧ V.map (Symp.localMap (Equiv.refl _) M) = normalSubspace C D ∧
      (∀ j, c j ≠ 0) ∧
      (∀ u ∈ normalSubspace C D, ∀ w ∈ normalSubspace C D,
        ∑ j, c j * Symp.localForm j u w = 0) ∧
      C.det ≠ 0 ∧ (C - 1).det ≠ 0 ∧ D.det ≠ 0 ∧ (D - 1).det ≠ 0 ∧ (C - D).det ≠ 0 := by
  obtain ⟨A, B, hAB, hdet⟩ := exists_reg_eq hV hr hd
  have hA : ∀ i, i ≠ 0 → i ≠ 1 → (A i)⁻¹ * A i = 1 := fun i h0 h1 =>
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (hdet i h0 h1).1)
  have hAinv : ∀ i, i ≠ 0 → i ≠ 1 → ((A i)⁻¹).det ≠ 0 := fun i h0 h1 =>
    (Matrix.isUnit_nonsing_inv_det _ (isUnit_iff_ne_zero.2 (hdet i h0 h1).1)).ne_zero
  obtain ⟨G, hG⟩ : ∃ G, G = (A 2)⁻¹ * B 2 := ⟨_, rfl⟩
  have hGdet : G.det ≠ 0 := by
    rw [hG, Matrix.det_mul]
    exact mul_ne_zero (hAinv 2 (by decide) (by decide)) (hdet 2 (by decide) (by decide)).2
  have hGG : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hGdet)
  let M : Fin 5 → Matrix (Fin 2) (Fin 2) K := ![1, G, (A 2)⁻¹, (A 3)⁻¹, (A 4)⁻¹]
  let C := (A 3)⁻¹ * B 3 * G⁻¹
  let D := (A 4)⁻¹ * B 4 * G⁻¹
  have hM : ∀ j, (M j).det ≠ 0 := by
    intro j
    fin_cases j
    · simp [M]
    · exact hGdet
    · exact hAinv 2 (by decide) (by decide)
    · exact hAinv 3 (by decide) (by decide)
    · exact hAinv 4 (by decide) (by decide)
  have hL : ∀ v ∈ V, Symp.localMap (Equiv.refl _) M v =
      normalMap C D (reg 0 v, G *ᵥ reg 1 v) := by
    intro v hv
    refine ext_reg fun j => ?_
    rw [reg_localMap, reg_normalMap]
    fin_cases j
    · simp [M, normalComponent]
    · simp [M, normalComponent]
    · change M 2 *ᵥ reg 2 v = normalComponent C D 2 (reg 0 v, G *ᵥ reg 1 v)
      rw [hAB v hv 2]
      simp [M, normalComponent, Matrix.mulVec_add, Matrix.mulVec_mulVec,
        hA 2 (by decide) (by decide), hG]
    · change M 3 *ᵥ reg 3 v = normalComponent C D 3 (reg 0 v, G *ᵥ reg 1 v)
      rw [hAB v hv 3]
      simp [M, C, normalComponent, Matrix.mulVec_add, Matrix.mulVec_mulVec,
        hA 3 (by decide) (by decide), Matrix.mul_assoc, hGG]
    · change M 4 *ᵥ reg 4 v = normalComponent C D 4 (reg 0 v, G *ᵥ reg 1 v)
      rw [hAB v hv 4]
      simp [M, D, normalComponent, Matrix.mulVec_add, Matrix.mulVec_mulVec,
        hA 4 (by decide) (by decide), Matrix.mul_assoc, hGG]
  have hle : V.map (Symp.localMap (Equiv.refl _) M) ≤ normalSubspace C D := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨(reg 0 v, G *ᵥ reg 1 v), (hL v hv).symm⟩
  have hmap : V.map (Symp.localMap (Equiv.refl _) M) = normalSubspace C D := by
    refine Submodule.eq_of_le_of_finrank_le hle ?_
    rw [Symp.finrank_map_localMap hM, hr]
    exact (LinearMap.finrank_range_le _).trans (by simp)
  have hN : ∀ w ∈ normalSubspace C D, ∀ i j : Fin 5, i ≠ j → reg i w = 0 → reg j w = 0 →
      w = 0 := by
    intro w hw i j hij hi hj
    rw [← hmap] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    have hw3 := weight_le_three_of_reg hij hi hj
    rw [Symp.weight_localMap hM] at hw3
    rw [eq_zero_of_mem_of_weight_le_three hV hr hd hv hw3, map_zero]
  refine ⟨M, C, D, fun j => ((M j).det)⁻¹, hM, hmap, fun j => inv_ne_zero (hM j), ?_,
    det_ne_zero_of_pure hN⟩
  rw [← hmap]
  rintro _ ⟨u, hu, rfl⟩ _ ⟨w, hw, rfl⟩
  simp only [Symp.localForm_localMap, Equiv.refl_apply, inv_mul_cancel_left₀ (hM _)]
  rw [← Symp.form_eq_sum_localForm]
  exact Symp.isIsotropic_iff.1 hV u hu w hw

end FiveRegister
