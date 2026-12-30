/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.GroupTheory.SLThreeGap
import FTQCLean.ForMathlib.GroupTheory.CayleySeparation

/-!
# Distinct generators at every sufficiently large prime

A nonidentity quotient of two members of the elementary generating
family has a nonzero off-diagonal entry. Changing two other rows yields
at least `p²` different conjugates, so the separation argument applies
as soon as the prime exceeds the intended degree. The resulting sets
need no change to the indexing convention for quantum Tanner codes.
-/

open Matrix CayleyFamily Finset

namespace SLThree

variable {p : ℕ} [Fact p.Prime] {i j k : Fin 3}

theorem gen_diag (l : Label) (i : Fin 3) : (gen p l).val i i = 1 := by
  rcases l with _ | ⟨⟨⟨r,s⟩,h⟩,b⟩
  · simp [gen]
  · change transvection r s (sign p b) i i = 1
    simp only [transvection,Matrix.add_apply,Matrix.one_apply_eq,single_apply]
    change r ≠ s at h
    split_ifs <;> grind

theorem quotient_off_diag (hp : p % 2 = 1) {l m : Label} (hl : l ≠ m) :
    ∃ i j : Fin 3, i ≠ j ∧ (gen p l * (gen p m)⁻¹).val i j ≠ 0 := by
  let A := gen p l * (gen p m)⁻¹
  by_contra! h
  have hd (i : Fin 3) : A.val i i = 1 := by
    have he : A.val * (gen p m).val = (gen p l).val :=
      congrArg Subtype.val (show A * gen p m = gen p l by unfold A; group)
    have hh := congrFun (congrFun he i) i
    rw [Matrix.mul_apply,sum_eq_single i,gen_diag,gen_diag,mul_one] at hh
    · exact hh
    · intro j _ hj
      rw [show A.val i j = 0 from h i j hj.symm,zero_mul]
    · simp
  have he : A = 1 := by
    apply Subtype.ext
    ext i j
    by_cases hij : i = j
    · subst j
      simp [hd]
    · exact (h i j hij).trans (one_apply_ne hij).symm
  exact hl (gen_injective p hp (mul_inv_eq_one.mp he))

theorem elem_inv (h : i ≠ j) {F : Type*} [Field F] (r : F) :
    (elem h r)⁻¹ = elem h (-r) := by
  rw [inv_eq_iff_mul_eq_one,elem_add,add_neg_cancel,elem_zero]

private theorem many_conjugates {F : Type*} [Field F] (A : Mat F)
    (hij : i ≠ j) (hij' : A.val i j ≠ 0) :
    ∃ f : F × F → Mat F, Function.Injective fun t => f t * A * (f t)⁻¹ := by
  have ht : ∀ i j : Fin 3, ∃ k, i ≠ k ∧ k ≠ j := by decide
  obtain ⟨k,hik,hkj⟩ := ht i j
  let f (t : F × F) := elem hij.symm t.1 * elem hik.symm t.2
  let C (t : F × F) := f t * A * (f t)⁻¹
  have hj (t : F × F) : (C t).val j j = A.val j j + t.1 * A.val i j := by
    unfold C f
    rw [_root_.mul_inv_rev,elem_inv,elem_inv,← mul_assoc,mul_assoc _ _ A]
    simp only [SpecialLinearGroup.coe_mul,elem_val,mul_transvection_apply_of_ne _ _ _ _ hij.symm,
      transvection_mul_apply_same,transvection_mul_apply_of_ne _ _ _ _ hkj.symm,
      transvection_mul_apply_of_ne _ _ _ _ hik]
  have hk (t : F × F) : (C t).val k j = A.val k j + t.2 * A.val i j := by
    unfold C f
    rw [_root_.mul_inv_rev,elem_inv,elem_inv,← mul_assoc,mul_assoc _ _ A]
    simp only [SpecialLinearGroup.coe_mul,elem_val,mul_transvection_apply_of_ne _ _ _ _ hij.symm,
      transvection_mul_apply_same,transvection_mul_apply_of_ne _ _ _ _ hkj]
  refine ⟨f,fun t u h => ?_⟩
  change C t = C u at h
  apply Prod.ext
  · exact mul_right_cancel₀ hij' (add_left_cancel (by rw [← hj,← hj,h]))
  · exact mul_right_cancel₀ hij' (add_left_cancel (by rw [← hk,← hk,h]))

theorem gen_separated (hp : p % 2 = 1) :
    Separated (gen p) (ZMod p × ZMod p) := by
  intro l m h
  obtain ⟨i,j,hij,hne⟩ := quotient_off_diag hp h
  exact many_conjugates _ hij hne

/-- **Unlabelled Cayley generators** of degree `13^k` and squared norm
at most `spectral^k` on the mean-zero subspace. A prime larger than
the degree suffices. The generators need not be inverse closed. -/
theorem distinct_set (hp : p % 2 = 1) {k : ℕ} (hk : 13 ^ k < p) :
    ∃ A : Finset (Mat (ZMod p)), A.card = 13 ^ k ∧
      SpectralBound (fun x : A => x.val) (spectral ^ k) := by
  classical
  have hq : (Fintype.card Label ^ k) ^ 2 < Fintype.card (ZMod p × ZMod p) := by
    rw [card_label,Fintype.card_prod,ZMod.card,← sq]
    exact Nat.pow_lt_pow_left hk (by decide)
  obtain ⟨a,ha,hs⟩ := (uniform_gap p).distinct spectral_nonneg ⟨none⟩ (gen_separated hp) k hq
  refine ⟨univ.image a,?_,?_⟩
  · rw [card_image_of_injective _ ha,card_univ,Fintype.card_fun,Fintype.card_fin,card_label]
  intro w hw
  have he (g : Mat (ZMod p)) :
      ∑ x : univ.image a, w (g*x.val) = ∑ i, w (g*a i) := by
    rw [sum_coe_sort _ (fun x => w (g*x)),sum_image ha.injOn]
  simpa only [he] using hs w hw

end SLThree
