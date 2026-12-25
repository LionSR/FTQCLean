/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Symplectic.Weight
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.LinearCombination

/-!
# The symplectic space of the five-register code over a field

The four cyclic shifts of `X Z Z⁻¹ X⁻¹ I` span an isotropic subspace of dimension four over every
field, and its symplectic dual has no nonzero vector of weight less than three. This is the linear
algebra of the `[[5, 1, 3]]` codes on qudits of odd prime dimension (`FiveQudit513.code`) and over
every Galois field (`FieldStabCode.fiveRegister`, `EvenFieldStabCode.fiveRegister`).

Source: Gottesman, Section 8.2.3 and Table 8.1, pp. 134 to 135.

## Main statements

* `FiveRegister.isIsotropic_subspace`, `FiveRegister.finrank_subspace`.
* `FiveRegister.eq_zero_of_mem_dual_of_weight_lt_three`: the distance is at least three.
* `FiveRegister.logicalSymp_mem_dual`, `FiveRegister.logicalSymp_notMem`,
  `FiveRegister.weight_logicalSymp`: a logical operator of weight three.
-/

open Matrix Module

namespace FiveRegister

variable (K : Type*) [Field K]

/-- The `k`-th cyclic shift of the generator `X Z Z⁻¹ X⁻¹ I` of Table 8.1, over a field `K`
(Gottesman, Table 8.1, p. 134). -/
def genSymp (k : Fin 5) : Symp (Fin 5) K :=
  Symp.mk
    (fun i => if i = k then 1 else if i = k + 3 then -1 else 0)
    (fun i => if i = k + 1 then 1 else if i = k + 2 then -1 else 0)

/-- The first four cyclic generators. -/
def gen4 (k : Fin 4) : Symp (Fin 5) K :=
  genSymp K k.castSucc

theorem sum_genSymp : ∑ k : Fin 5, genSymp K k = 0 := by
  apply Symp.ext_xz <;> funext i <;> fin_cases i <;>
    simp [genSymp, Fin.sum_univ_five]

/-- The generators of Table 8.1 commute, over every field (Gottesman, p. 134: "you can check
directly that it is Abelian"). -/
theorem form_genSymp (k l : Fin 5) : Symp.form (genSymp K k) (genSymp K l) = 0 := by
  fin_cases k <;> fin_cases l <;>
    simp [genSymp, Symp.form_apply, dotProduct, Fin.sum_univ_five]

theorem linearIndependent_gen4 : LinearIndependent K (gen4 K) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h1 : -c 1 = 0 := by
    have h := congrFun hc (Sum.inl 4)
    simpa [gen4, genSymp, Fin.sum_univ_four] using h
  have hc1 : c 1 = 0 := neg_eq_zero.1 h1
  have h3 : -c 3 = 0 := by
    have h := congrFun hc (Sum.inr 0)
    simpa [gen4, genSymp, Fin.sum_univ_four] using h
  have hc3 : c 3 = 0 := neg_eq_zero.1 h3
  have hc0 : c 0 = 0 := by
    have h := congrFun hc (Sum.inr 1)
    simpa [gen4, genSymp, Fin.sum_univ_four] using h
  have h2 : -c 2 + c 3 = 0 := by
    have h := congrFun hc (Sum.inr 4)
    simpa [gen4, genSymp, Fin.sum_univ_four] using h
  have hc2 : c 2 = 0 := by
    rw [hc3, add_zero] at h2
    exact neg_eq_zero.1 h2
  intro i
  fin_cases i <;> assumption

/-- The `K`-span of the generators of Table 8.1: with the `±γ` exponents of Gottesman, p. 135,
this is the symplectic image of the `[[5, 1, 3]]_q` code over `K = GF(q)`. -/
def subspace : Submodule K (Symp (Fin 5) K) :=
  Submodule.span K (Set.range (gen4 K))

theorem genSymp_mem_subspace (k : Fin 5) : genSymp K k ∈ subspace K := by
  fin_cases k
  · exact Submodule.subset_span ⟨0, rfl⟩
  · exact Submodule.subset_span ⟨1, rfl⟩
  · exact Submodule.subset_span ⟨2, rfl⟩
  · exact Submodule.subset_span ⟨3, rfl⟩
  · have h4 : genSymp K 4 = -(gen4 K 0 + gen4 K 1 + gen4 K 2 + gen4 K 3) := by
      have hsum := sum_genSymp K
      rw [Fin.sum_univ_five] at hsum
      exact eq_neg_of_add_eq_zero_right hsum
    change genSymp K 4 ∈ subspace K
    rw [h4]
    exact neg_mem (add_mem (add_mem (add_mem (Submodule.subset_span ⟨0, rfl⟩)
      (Submodule.subset_span ⟨1, rfl⟩)) (Submodule.subset_span ⟨2, rfl⟩))
      (Submodule.subset_span ⟨3, rfl⟩))

theorem isIsotropic_subspace : Symp.IsIsotropic (subspace K) := by
  rw [subspace, Symp.IsIsotropic, LinearMap.BilinForm.isTotallyIsotropic_span_iff]
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  exact form_genSymp K i.castSucc j.castSucc

theorem finrank_subspace : finrank K (subspace K) = 4 := by
  rw [subspace, finrank_span_eq_card (linearIndependent_gen4 K), Fintype.card_fin]

private def rot (d : Fin 5) (v : Symp (Fin 5) K) : Symp (Fin 5) K :=
  Symp.mk (fun i => Symp.x v (i + d)) (fun i => Symp.z v (i + d))

private theorem rot_genSymp (d k : Fin 5) : rot K d (genSymp K k) = genSymp K (k - d) := by
  apply Symp.ext_xz <;> funext i
  · simp only [rot, genSymp, Symp.x_mk]
    have h1 : i + d = k ↔ i = k - d := eq_sub_iff_add_eq.symm
    have h2 : i + d = k + 3 ↔ i = k - d + 3 := by
      rw [sub_add_eq_add_sub, eq_sub_iff_add_eq]
    simp [h1, h2]
  · simp only [rot, genSymp, Symp.z_mk]
    have h1 : i + d = k + 1 ↔ i = k - d + 1 := by
      rw [sub_add_eq_add_sub, eq_sub_iff_add_eq]
    have h2 : i + d = k + 2 ↔ i = k - d + 2 := by
      rw [sub_add_eq_add_sub, eq_sub_iff_add_eq]
    simp [h1, h2]

private theorem form_rot (d : Fin 5) (u v : Symp (Fin 5) K) :
    Symp.form (rot K d u) (rot K d v) = Symp.form u v := by
  simp only [Symp.form_apply, rot, Symp.x_mk, Symp.z_mk, dotProduct]
  congr 1
  · exact Fintype.sum_equiv (Equiv.addRight d) _ _ fun _ => rfl
  · exact Fintype.sum_equiv (Equiv.addRight d) _ _ fun _ => rfl

private theorem rot_mem_dual_subspace (d : Fin 5) {v : Symp (Fin 5) K}
    (hv : v ∈ Symp.dual (subspace K)) : rot K d v ∈ Symp.dual (subspace K) := by
  rw [Symp.mem_dual]
  intro w hw
  induction hw using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨k, rfl⟩ := h
    have hrot : gen4 K k = rot K d (genSymp K (k.castSucc + d)) := by
      rw [rot_genSymp, add_sub_cancel_right]; rfl
    rw [hrot, form_rot]
    exact hv _ (genSymp_mem_subspace K _)
  | zero => simp
  | add _ _ _ _ h1 h2 => rw [map_add, LinearMap.add_apply, h1, h2, add_zero]
  | smul a _ _ h1 => rw [map_smul, LinearMap.smul_apply, h1, smul_zero]

private theorem eq_zero_of_support_01 {v : Symp (Fin 5) K}
    (hv : v ∈ Symp.dual (subspace K))
    (h2 : Symp.x v 2 = 0 ∧ Symp.z v 2 = 0)
    (h3 : Symp.x v 3 = 0 ∧ Symp.z v 3 = 0)
    (h4 : Symp.x v 4 = 0 ∧ Symp.z v 4 = 0) : v = 0 := by
  simp only [Symp.x_apply, Symp.z_apply] at h2 h3 h4
  have f0 : v (Sum.inl 1) - v (Sum.inr 0) = 0 := by
    simpa [gen4, genSymp, Symp.form_apply, dotProduct, Fin.sum_univ_five,
      h2.1, h2.2, h3.1, h3.2, h4.1, h4.2] using hv (gen4 K 0) (Submodule.subset_span ⟨0, rfl⟩)
  have hz1 : v (Sum.inr 1) = 0 := by
    simpa [gen4, genSymp, Symp.form_apply, dotProduct, Fin.sum_univ_five,
      h2.1, h2.2, h3.1, h3.2, h4.1, h4.2] using hv (gen4 K 1) (Submodule.subset_span ⟨1, rfl⟩)
  have hz0 : v (Sum.inr 0) = 0 := by
    simpa [gen4, genSymp, Symp.form_apply, dotProduct, Fin.sum_univ_five,
      h2.1, h2.2, h3.1, h3.2, h4.1, h4.2] using hv (gen4 K 2) (Submodule.subset_span ⟨2, rfl⟩)
  have f3 : -v (Sum.inl 0) + v (Sum.inr 1) = 0 := by
    simpa [gen4, genSymp, Symp.form_apply, dotProduct, Fin.sum_univ_five,
      h2.1, h2.2, h3.1, h3.2, h4.1, h4.2] using hv (gen4 K 3) (Submodule.subset_span ⟨3, rfl⟩)
  have hx1 : v (Sum.inl 1) = 0 := by linear_combination f0 + hz0
  have hx0 : v (Sum.inl 0) = 0 := by linear_combination -f3 + hz1
  apply Symp.ext_xz <;> funext i <;> fin_cases i
  exacts [hx0, hx1, h2.1, h3.1, h4.1, hz0, hz1, h2.2, h3.2, h4.2]

private theorem eq_zero_of_support_02 {v : Symp (Fin 5) K}
    (hv : v ∈ Symp.dual (subspace K))
    (h1 : Symp.x v 1 = 0 ∧ Symp.z v 1 = 0)
    (h3 : Symp.x v 3 = 0 ∧ Symp.z v 3 = 0)
    (h4 : Symp.x v 4 = 0 ∧ Symp.z v 4 = 0) : v = 0 := by
  simp only [Symp.x_apply, Symp.z_apply] at h1 h3 h4
  have f0 : -v (Sum.inl 2) - v (Sum.inr 0) = 0 := by
    simpa [gen4, genSymp, Symp.form_apply, dotProduct, Fin.sum_univ_five,
      h1.1, h1.2, h3.1, h3.2, h4.1, h4.2] using hv (gen4 K 0) (Submodule.subset_span ⟨0, rfl⟩)
  have hx2 : v (Sum.inl 2) = 0 := by
    simpa [gen4, genSymp, Symp.form_apply, dotProduct, Fin.sum_univ_five,
      h1.1, h1.2, h3.1, h3.2, h4.1, h4.2] using hv (gen4 K 1) (Submodule.subset_span ⟨1, rfl⟩)
  have f2 : -v (Sum.inr 2) + v (Sum.inr 0) = 0 := by
    simpa [gen4, genSymp, Symp.form_apply, dotProduct, Fin.sum_univ_five,
      h1.1, h1.2, h3.1, h3.2, h4.1, h4.2] using hv (gen4 K 2) (Submodule.subset_span ⟨2, rfl⟩)
  have hx0 : v (Sum.inl 0) = 0 := by
    simpa [gen4, genSymp, Symp.form_apply, dotProduct, Fin.sum_univ_five,
      h1.1, h1.2, h3.1, h3.2, h4.1, h4.2] using hv (gen4 K 3) (Submodule.subset_span ⟨3, rfl⟩)
  have hz0 : v (Sum.inr 0) = 0 := by linear_combination -f0 - hx2
  have hz2 : v (Sum.inr 2) = 0 := by linear_combination -f2 + hz0
  apply Symp.ext_xz <;> funext i <;> fin_cases i
  exacts [hx0, h1.1, hx2, h3.1, h4.1, hz0, h1.2, hz2, h3.2, h4.2]

variable [DecidableEq K]

/-- **Distance three over every field** (Gottesman, p. 134: "it has distance 3, but trust me,
it does"): every vector of the symplectic dual of weight less than three is zero. -/
theorem eq_zero_of_mem_dual_of_weight_lt_three {v : Symp (Fin 5) K}
    (hv : v ∈ Symp.dual (subspace K)) (hw : Symp.weight v < 3) : v = 0 := by
  obtain ⟨t, hvt, ht⟩ := Finset.exists_superset_card_eq (Nat.lt_succ_iff.1 hw)
    (by simp : 2 ≤ Fintype.card (Fin 5))
  obtain ⟨a, b, -, rfl⟩ := Finset.card_eq_two.1 ht
  -- After a cyclic shift, two sites are contained in `{0, 1}` or in `{0, 2}`.
  have key : ∀ a b : Fin 5, ∃ d : Fin 5, (∀ i, i + d = a ∨ i + d = b → i = 0 ∨ i = 1) ∨
      ∀ i, i + d = a ∨ i + d = b → i = 0 ∨ i = 2 := by decide
  obtain ⟨d, hd⟩ := key a b
  have hz : ∀ i, ¬(i + d = a ∨ i + d = b) →
      Symp.x (rot K d v) i = 0 ∧ Symp.z (rot K d v) i = 0 := fun i hi =>
    Symp.notMem_support.1 fun h => hi (by simpa using hvt h)
  have h0 : rot K d v = 0 := by
    have hv' := rot_mem_dual_subspace K d hv
    rcases hd with hd | hd
    · exact eq_zero_of_support_01 K hv' (hz 2 fun h => absurd (hd 2 h) (by decide))
        (hz 3 fun h => absurd (hd 3 h) (by decide)) (hz 4 fun h => absurd (hd 4 h) (by decide))
    · exact eq_zero_of_support_02 K hv' (hz 1 fun h => absurd (hd 1 h) (by decide))
        (hz 3 fun h => absurd (hd 3 h) (by decide)) (hz 4 fun h => absurd (hd 4 h) (by decide))
  apply Symp.ext_xz <;> funext i
  · simpa [rot] using congrFun (congrArg Symp.x h0) (i - d)
  · simpa [rot] using congrFun (congrArg Symp.z h0) (i - d)

/-- A weight-three logical vector `(1, 0, 1, 0, 0 | -1, 1, -1, 0, 0)`. -/
def logicalSymp : Symp (Fin 5) K :=
  Symp.mk ![1, 0, 1, 0, 0] ![-1, 1, -1, 0, 0]

omit [DecidableEq K] in
theorem logicalSymp_mem_dual : logicalSymp K ∈ Symp.dual (subspace K) := by
  rw [Symp.mem_dual]
  intro w hw
  induction hw using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨k, rfl⟩ := h
    fin_cases k <;>
      simp [gen4, genSymp, logicalSymp, Symp.form_apply, dotProduct, Fin.sum_univ_five]
  | zero => simp
  | add _ _ _ _ h1 h2 => rw [map_add, LinearMap.add_apply, h1, h2, add_zero]
  | smul a _ _ h1 => rw [map_smul, LinearMap.smul_apply, h1, smul_zero]

omit [DecidableEq K] in
theorem logicalSymp_notMem : logicalSymp K ∉ subspace K := by
  rw [subspace, Submodule.mem_span_range_iff_exists_fun]
  rintro ⟨c, hc⟩
  have h1 : -c 1 = 0 := by
    have h := congrFun hc (Sum.inl 4)
    simpa [gen4, genSymp, logicalSymp, Fin.sum_univ_four] using h
  have hc1 : c 1 = 0 := neg_eq_zero.1 h1
  have h3 : -c 3 = -1 := by
    have h := congrFun hc (Sum.inr 0)
    simpa [gen4, genSymp, logicalSymp, Fin.sum_univ_four] using h
  have hc3 : c 3 = 1 := neg_inj.1 h3
  have hx1 : c 1 - c 3 = 0 := by
    have h := congrFun hc (Sum.inl 1)
    simpa [gen4, genSymp, logicalSymp, Fin.sum_univ_four, sub_eq_add_neg] using h
  rw [hc1, hc3, zero_sub, neg_eq_zero] at hx1
  exact one_ne_zero hx1

theorem weight_logicalSymp : Symp.weight (logicalSymp K) = 3 := by
  have hsupp : Symp.support (logicalSymp K) = {0, 1, 2} := by
    ext i
    fin_cases i <;> simp [logicalSymp]
  rw [Symp.weight, hsupp]
  decide

end FiveRegister
