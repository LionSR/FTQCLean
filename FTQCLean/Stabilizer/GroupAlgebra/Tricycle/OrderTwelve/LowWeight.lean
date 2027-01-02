/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.GroupAlgebra.Tricycle.OrderTwelve.Splitting

/-!
# Tricycle codes on `V₄ × ℤ₃`: logicals of weight at most four

`d_Z ≤ 4` if the `𝔽₄[V₄]` projection is non-principal, or if the `𝔽₂[V₄]` projection is
non-principal and two `𝔽₄[V₄]` components are non-units.
-/

open Finset Matrix

namespace Tricycle

/-! ### Part 4: Theorem A (`¬ IsPrincipalTriple (pi1 a) (pi1 b) (pi1 c) ⇒ d_Z ≤ 4`) -/

section TheoremA

private theorem unit_mul_s10_v4 {u : AddMonoidAlgebra F2 V4} (hu : augHom u ≠ 0) :
    u * (AddMonoidAlgebra.single (0, 0) 1 + AddMonoidAlgebra.single (1, 0) 1) =
      (AddMonoidAlgebra.single (0, 0) 1 + AddMonoidAlgebra.single (1, 0) 1) ∨
    u * (AddMonoidAlgebra.single (0, 0) 1 + AddMonoidAlgebra.single (1, 0) 1) =
      (AddMonoidAlgebra.single (0, 1) 1 + AddMonoidAlgebra.single (1, 1) 1) := by
  obtain ⟨x, rfl⟩ := exists_v4Alg_eq u
  have h : (AddMonoidAlgebra.single (0, 0) 1 + AddMonoidAlgebra.single (1, 0) (1 : F2) :
      AddMonoidAlgebra F2 V4) = v4Alg (1, 1, 0, 0) := by simp [v4Alg]
  have h' : (AddMonoidAlgebra.single (0, 1) 1 + AddMonoidAlgebra.single (1, 1) (1 : F2) :
      AddMonoidAlgebra F2 V4) = v4Alg (0, 0, 1, 1) := by simp [v4Alg]
  have key : ∀ x : F2 × F2 × F2 × F2, x.1 + x.2.1 + x.2.2.1 + x.2.2.2 ≠ 0 →
      v4Conv x (1, 1, 0, 0) = (1, 1, 0, 0) ∨ v4Conv x (1, 1, 0, 0) = (0, 0, 1, 1) := by decide
  rw [augHom_v4Alg] at hu
  rw [h, h', v4Alg_mul]
  exact (key x hu).imp (congrArg v4Alg) (congrArg v4Alg)

/-- The case in which the `a` component of the `𝔽₄` projection has vanishing determinant with the
direction of the witness. -/
private theorem zDistance_le_four_of_det_pi1_zero {a b c : V4Z3 → F2}
    (ha1 : augHom (pi1 (toAlg a)) = 0) (hb1 : augHom (pi1 (toAlg b)) = 0)
    (hc1 : augHom (pi1 (toAlg c)) = 0)
    (hdet : det2 (coordV4 (pi1 (toAlg a))) (coordV4 (pi1 (toAlg b))) ≠ 0)
    (hda : det2 (coordV4 (pi1 (toAlg a))) (1, 0) = 0) :
    (groupCode a b c).zDistance ≤ 4 := by
  have hca1 : coordV4 (pi1 (toAlg a)) ≠ (0, 0) := fun h => by
    rw [h, det2, zero_mul, zero_mul, add_zero] at hdet; exact hdet rfl
  let s0 : V4Z3 → F2 := ptVec (0, 0) 0 + ptVec (1, 0) 0
  have hs0_pi1 : pi1 (toAlg s0) =
      AddMonoidAlgebra.single (0, 0) 1 + AddMonoidAlgebra.single (1, 0) 1 := by
    simp [s0, map_add, pi1_ptVec, omegaPow]
  have hs0_aug1 : augHom (pi1 (toAlg s0)) = 0 := by
    rw [hs0_pi1, map_add, augHom_single, augHom_single]; decide
  have hs0_coord1 : coordV4 (pi1 (toAlg s0)) = (1, 0) := by
    rw [hs0_pi1, coordV4_add, coordV4_single_00, coordV4_single_10]; refine Prod.ext ?_ ?_ <;> simp
  let q : V4Z3 → F2 := pairVec (0, 0) 1 + pairVec (1, 0) 1
  have hq_pi0 : pi0 (toAlg q) = 0 := by simp [q, map_add, pi0_pairVec]
  have hq_pi1 : pi1 (toAlg q) = pi1 (toAlg s0) := by
    simp [q, map_add, pi1_pairVec, hs0_pi1]
  have hq_wt : hammingNorm q ≤ 4 := by
    have h := hammingNorm_add_le (pairVec (0, 0) 1) (pairVec (1, 0) 1)
    have n1 := hammingNorm_pairVec_le (0, 0) 1
    have n2 := hammingNorm_pairVec_le (1, 0) 1
    simp only [show (1 : GF4) ≠ 0 by decide, ↓reduceIte] at n1 n2
    dsimp only [q]; omega
  refine zDistance_le_of_witness_v4z3 (q0 := q) (q1 := 0) (q2 := 0)
    (by simp [hq_pi0]) ?_ (fun hmem => ?_) (by simpa [hammingNorm] using hq_wt)
  · simp only [map_zero, mul_zero, add_zero, hq_pi1]
    rw [mul_eq_det_smul_socleV4 (CharTwo.two_eq_zero : (2 : GF4) = 0) ha1 hs0_aug1, hs0_coord1,
      hda, zero_smul]
  · obtain ⟨u, v, w, h0, h1, h2⟩ := mem_im_hZ_pi1_of_mem_C_Z hmem
    simp only [map_zero] at h1 h2
    obtain ⟨l, hl0, hl1⟩ := coordV4_of_im_hZ_v4_zero_two (CharTwo.two_eq_zero : (2 : GF4) = 0)
      (fun _ _ => mul_eq_zero.1) ha1 hb1 hc1 hdet ⟨u, v, w, h0, h1, h2⟩
    rw [coordV4_zero] at hl1
    have hl : l = 0 := by
      by_contra hl0'
      apply hca1
      refine Prod.ext ?_ ?_
      · exact (mul_eq_zero.1 (congrArg Prod.fst hl1).symm).resolve_left hl0'
      · exact (mul_eq_zero.1 (congrArg Prod.snd hl1).symm).resolve_left hl0'
    rw [hl, zero_mul, zero_mul, hq_pi1, hs0_coord1] at hl0
    exact (by decide : (1 : GF4) ≠ 0) (congrArg Prod.fst hl0)

private theorem zDistance_le_four_of_det_pi1_ab_units_pi0 {a b c : V4Z3 → F2}
    (ha1 : augHom (pi1 (toAlg a)) = 0) (hb1 : augHom (pi1 (toAlg b)) = 0)
    (hc1 : augHom (pi1 (toAlg c)) = 0)
    (hdet : det2 (coordV4 (pi1 (toAlg a))) (coordV4 (pi1 (toAlg b))) ≠ 0)
    (ha0 : augHom (pi0 (toAlg a)) ≠ 0) (hb0 : augHom (pi0 (toAlg b)) ≠ 0) :
    (groupCode a b c).zDistance ≤ 4 := by
  let s0 : V4Z3 → F2 := ptVec (0, 0) 0 + ptVec (1, 0) 0
  have hs0_pi1 : pi1 (toAlg s0) =
      AddMonoidAlgebra.single (0, 0) 1 + AddMonoidAlgebra.single (1, 0) 1 := by
    simp [s0, map_add, pi1_ptVec, omegaPow]
  have hs0_aug1 : augHom (pi1 (toAlg s0)) = 0 := by
    rw [hs0_pi1, map_add, augHom_single, augHom_single]; decide
  have hs0_coord1 : coordV4 (pi1 (toAlg s0)) = (1, 0) := by
    rw [hs0_pi1, coordV4_add, coordV4_single_00, coordV4_single_10]; refine Prod.ext ?_ ?_ <;> simp
  by_cases hda : det2 (coordV4 (pi1 (toAlg a))) (1, 0) = 0
  · exact zDistance_le_four_of_det_pi1_zero ha1 hb1 hc1 hdet hda
  by_cases hdb : det2 (coordV4 (pi1 (toAlg b))) (1, 0) = 0
  · rw [← zDistance_groupCode_swap01]
    exact zDistance_le_four_of_det_pi1_zero hb1 ha1 hc1 ((det2_comm _ _).trans_ne hdet) hdb
  obtain ⟨k, hk⟩ := exists_omegaPow_mul_add_zero hda hdb
  have hshift : ∀ (u : AddMonoidAlgebra F2 V4) (sh : V4),
      u * (AddMonoidAlgebra.single sh 1 + AddMonoidAlgebra.single (sh + (1, 0)) 1) =
        AddMonoidAlgebra.single sh 1 *
          (u * (AddMonoidAlgebra.single (0, 0) 1 + AddMonoidAlgebra.single (1, 0) 1)) := by
    intro u sh
    rw [mul_left_comm]
    simp [mul_add, AddMonoidAlgebra.single_mul_single, show ((0 : ZMod 2), (0 : ZMod 2)) = 0 from
      rfl]
  have hunit : ∀ u : AddMonoidAlgebra F2 V4, augHom u ≠ 0 → ∃ α : V4, (α = (0, 0) ∨ α = (0, 1)) ∧
      u * (AddMonoidAlgebra.single (0, 0) 1 + AddMonoidAlgebra.single (1, 0) 1) =
        AddMonoidAlgebra.single α 1 *
          (AddMonoidAlgebra.single (0, 0) 1 + AddMonoidAlgebra.single (1, 0) 1) := by
    intro u hu
    rcases unit_mul_s10_v4 hu with h | h
    · refine ⟨(0, 0), Or.inl rfl, ?_⟩
      rw [h, show ((0 : ZMod 2), (0 : ZMod 2)) = 0 from rfl, ← AddMonoidAlgebra.one_def, one_mul]
    · refine ⟨(0, 1), Or.inr rfl, h.trans ?_⟩
      rw [mul_add, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single]
      simp [show ((0 : ZMod 2), (1 : ZMod 2)) + (1, 0) = (1, 1) by decide]
  have hex_sh : ∃ sh : V4, (sh = (0, 0) ∨ sh = (0, 1)) ∧
      pi0 (toAlg a) * (AddMonoidAlgebra.single (0, 0) 1 + AddMonoidAlgebra.single (1, 0) 1) +
        pi0 (toAlg b) * (AddMonoidAlgebra.single sh 1 +
          AddMonoidAlgebra.single (sh + (1, 0)) 1) = 0 := by
    obtain ⟨α, hα, ha⟩ := hunit _ ha0
    obtain ⟨β, hβ, hb⟩ := hunit _ hb0
    refine ⟨α + β, ?_, ?_⟩
    · rcases hα with rfl | rfl <;> rcases hβ with rfl | rfl <;> decide
    · rw [hshift, ha, hb, ← mul_assoc, AddMonoidAlgebra.single_mul_single, mul_one, add_assoc,
        v4_add_self, add_zero]
      exact add_self_addMonoidAlgebra _
  obtain ⟨sh, hsh, hpi0_sum⟩ := hex_sh
  let q1 : V4Z3 → F2 := ptVec sh k + ptVec (sh + (1, 0)) k
  have hs0_pi0 : pi0 (toAlg s0) =
      AddMonoidAlgebra.single (0, 0) 1 + AddMonoidAlgebra.single (1, 0) 1 := by
    simp [s0, map_add, pi0_ptVec]
  have hq1_pi0 : pi0 (toAlg q1) =
      AddMonoidAlgebra.single sh 1 + AddMonoidAlgebra.single (sh + (1, 0)) 1 := by
    simp [q1, map_add, pi0_ptVec]
  have hq1_pi1 : pi1 (toAlg q1) =
      AddMonoidAlgebra.single sh (omegaPow k) +
      AddMonoidAlgebra.single (sh + (1, 0)) (omegaPow k) := by
    simp [q1, map_add, pi1_ptVec]
  have hq1_aug1 : augHom (pi1 (toAlg q1)) = 0 := by
    rw [hq1_pi1, map_add, augHom_single, augHom_single,
      add_self_of_two_eq_zero (CharTwo.two_eq_zero : (2 : GF4) = 0)]
  have hq1_coord1 : coordV4 (pi1 (toAlg q1)) = (omegaPow k, 0) := by
    rw [hq1_pi1]
    rcases hsh with rfl | rfl
    · rw [show ((0 : ZMod 2), (0 : ZMod 2)) + (1, 0) = (1, 0) by decide,
        coordV4_add, coordV4_single_00, coordV4_single_10]; refine Prod.ext ?_ ?_ <;> simp
    · rw [show ((0 : ZMod 2), (1 : ZMod 2)) + (1, 0) = (1, 1) by decide,
        coordV4_add, coordV4_single_01, coordV4_single_11]
      refine Prod.ext ?_ ?_
      · simp
      · exact add_self_of_two_eq_zero (CharTwo.two_eq_zero : (2 : GF4) = 0) _
  have hwt : hammingNorm s0 + hammingNorm q1 + hammingNorm (0 : V4Z3 → F2) ≤ 4 := by
    have n0 := hammingNorm_add_le (ptVec (0, 0) 0) (ptVec (1, 0) 0)
    have n1 := hammingNorm_add_le (ptVec sh k) (ptVec (sh + (1, 0)) k)
    rw [hammingNorm_ptVec, hammingNorm_ptVec] at n0 n1
    have n2 : hammingNorm (0 : V4Z3 → F2) = 0 := by simp [hammingNorm]
    dsimp only [s0, q1]; omega
  refine zDistance_le_of_witness_v4z3 (q0 := s0) (q1 := q1) (q2 := 0)
    (by simp only [map_zero, mul_zero, add_zero, hs0_pi0, hq1_pi0]; exact hpi0_sum)
    ?_ (fun hmem => ?_) hwt
  · simp only [map_zero, mul_zero, add_zero]
    rw [mul_eq_det_smul_socleV4 (CharTwo.two_eq_zero : (2 : GF4) = 0) ha1 hs0_aug1,
      mul_eq_det_smul_socleV4 (CharTwo.two_eq_zero : (2 : GF4) = 0) hb1 hq1_aug1,
      hs0_coord1, hq1_coord1, ← add_smul]
    have hdet_q1 : det2 (coordV4 (pi1 (toAlg b))) (omegaPow k, 0) =
        det2 (coordV4 (pi1 (toAlg b))) (1, 0) * omegaPow k := by
      dsimp only [det2]; ring
    rw [hdet_q1, hk, zero_smul]
  · obtain ⟨u, v, w, h0, h1, h2⟩ := mem_im_hZ_pi1_of_mem_C_Z hmem
    simp only [map_zero] at h2
    obtain ⟨l, hl0, hl1⟩ := coordV4_of_im_hZ_v4_zero_two (CharTwo.two_eq_zero : (2 : GF4) = 0)
      (fun _ _ => mul_eq_zero.1) ha1 hb1 hc1 hdet ⟨u, v, w, h0, h1, h2⟩
    rw [hs0_coord1] at hl0
    rw [hq1_coord1] at hl1
    have hdet_eq : det2 (1, 0) (omegaPow k, 0) =
        l * l * det2 (coordV4 (pi1 (toAlg b))) (coordV4 (pi1 (toAlg a))) := by
      rw [hl0, hl1]; dsimp only [det2]; ring
    have hdet_lhs : det2 ((1 : GF4), 0) (omegaPow k, 0) = 0 := by dsimp only [det2]; ring
    rw [hdet_lhs, det2_comm] at hdet_eq
    have hl0' : l = 0 := by
      rcases mul_eq_zero.1 hdet_eq.symm with hll | hd
      · rcases mul_eq_zero.1 hll with rfl | rfl <;> rfl
      · exact absurd hd hdet
    rw [hl0', zero_mul, zero_mul] at hl0
    exact (by decide : (1 : GF4) ≠ 0) (congrArg Prod.fst hl0)

/-- The case in which the `a` component of the `𝔽₂` projection is not a unit. -/
private theorem zDistance_le_four_of_augHom_pi0_eq_zero {a b c : V4Z3 → F2}
    (ha1 : augHom (pi1 (toAlg a)) = 0) (hb1 : augHom (pi1 (toAlg b)) = 0)
    (hc1 : augHom (pi1 (toAlg c)) = 0)
    (hdet : det2 (coordV4 (pi1 (toAlg a))) (coordV4 (pi1 (toAlg b))) ≠ 0)
    (ha0 : augHom (pi0 (toAlg a)) = 0) :
    (groupCode a b c).zDistance ≤ 4 := by
  have hca1 : coordV4 (pi1 (toAlg a)) ≠ (0, 0) := fun h => by
    rw [h, det2, zero_mul, zero_mul, add_zero] at hdet; exact hdet rfl
  obtain ⟨q, hwt, hq0, hq1, hcq1⟩ := exists_lift_m1_ann ha0 ha1
  refine zDistance_le_of_witness_v4z3 (q0 := q) (q1 := 0) (q2 := 0)
    (by simp [hq0]) (by simp [hq1]) (fun hmem => ?_) (by simpa [hammingNorm] using hwt)
  obtain ⟨u, v, w, h0, h1, h2⟩ := mem_im_hZ_pi1_of_mem_C_Z hmem
  simp only [map_zero] at h1 h2
  obtain ⟨l, hl0, hl1⟩ := coordV4_of_im_hZ_v4_zero_two (CharTwo.two_eq_zero : (2 : GF4) = 0)
    (fun _ _ => mul_eq_zero.1)
    ha1 hb1 hc1 hdet ⟨u, v, w, h0, h1, h2⟩
  rw [coordV4_zero] at hl1
  have hl : l = 0 := by
    by_contra hl0'
    apply hca1
    refine Prod.ext ?_ ?_
    · exact (mul_eq_zero.1 (congrArg Prod.fst hl1).symm).resolve_left hl0'
    · exact (mul_eq_zero.1 (congrArg Prod.snd hl1).symm).resolve_left hl0'
  rw [hl, zero_mul, zero_mul] at hl0
  rw [hcq1] at hl0
  exact hca1 hl0

private theorem zDistance_le_four_of_det_pi1_ab {a b c : V4Z3 → F2}
    (ha1 : augHom (pi1 (toAlg a)) = 0) (hb1 : augHom (pi1 (toAlg b)) = 0)
    (hc1 : augHom (pi1 (toAlg c)) = 0)
    (hdet : det2 (coordV4 (pi1 (toAlg a))) (coordV4 (pi1 (toAlg b))) ≠ 0) :
    (groupCode a b c).zDistance ≤ 4 := by
  by_cases ha0 : augHom (pi0 (toAlg a)) = 0
  · exact zDistance_le_four_of_augHom_pi0_eq_zero ha1 hb1 hc1 hdet ha0
  by_cases hb0 : augHom (pi0 (toAlg b)) = 0
  · rw [← zDistance_groupCode_swap01]
    exact zDistance_le_four_of_augHom_pi0_eq_zero hb1 ha1 hc1 ((det2_comm _ _).trans_ne hdet) hb0
  exact zDistance_le_four_of_det_pi1_ab_units_pi0 ha1 hb1 hc1 hdet ha0 hb0

/-- Theorem A (`e₁`-non-principal ⇒ `d_Z ≤ 4`): on `V₄ × ℤ₃`, whenever the `𝔽₄[V₄]`
projection of `(a, b, c)` is non-principal, `(groupCode a b c).zDistance ≤ 4`. -/
theorem zDistance_le_four_of_not_isPrincipalTriple_pi1 {a b c : V4Z3 → F2}
    (hnotP1 : ¬ IsPrincipalTriple (pi1 (toAlg a)) (pi1 (toAlg b)) (pi1 (toAlg c))) :
    (groupCode a b c).zDistance ≤ 4 := by
  have hunit4 : ∀ r : AddMonoidAlgebra GF4 V4, augHom r ≠ 0 → ∃ ri, r * ri = 1 :=
    fun r hr => ⟨augHom r • r, mul_inv_v4_f4 hr⟩
  have hinv4 : ∀ c : GF4, c ≠ 0 → ∃ d : GF4, c * d = 1 :=
    fun c hc => ⟨c⁻¹, mul_inv_cancel₀ hc⟩
  obtain ⟨ha1, hb1, hc1, hdet⟩ :=
    augV4_zero_and_exists_det_ne_zero_of_not_isPrincipalTriple_v4
      (CharTwo.two_eq_zero : (2 : GF4) = 0) (fun _ _ => mul_eq_zero.1) hinv4 hunit4 hnotP1
  rcases hdet with hab | hac | hbc
  · exact zDistance_le_four_of_det_pi1_ab ha1 hb1 hc1 hab
  · rw [← zDistance_groupCode_swap12]
    exact zDistance_le_four_of_det_pi1_ab ha1 hc1 hb1 hac
  · rw [← zDistance_groupCode_swap01, ← zDistance_groupCode_swap12]
    exact zDistance_le_four_of_det_pi1_ab hb1 hc1 ha1 hbc

end TheoremA

/-! ### Part 5: Theorem B1 (`e₀`-non-principal and two `e₁`-components in `m₁` ⇒ `d_Z ≤ 4`) -/

section TheoremB1

private def e0Vec : V4Z3 → F2 :=
  ptVec (0, 0) 0 + ptVec (0, 0) 1 + ptVec (0, 0) 2

private theorem hammingNorm_e0Vec_le : hammingNorm e0Vec ≤ 3 := by
  have h1 := hammingNorm_add_le (ptVec (0, 0) 0 + ptVec (0, 0) 1) (ptVec (0, 0) 2)
  have h2 := hammingNorm_add_le (ptVec (0, 0) 0) (ptVec (0, 0) 1)
  simp only [hammingNorm_ptVec] at h1 h2
  dsimp only [e0Vec]; omega

private theorem pi0_e0Vec : pi0 (toAlg e0Vec) = 1 := by
  have heq : toAlg e0Vec = e0Alg := by
    simp only [e0Vec, e0Alg, map_add, toAlg_ptVec]
  rw [heq, pi0_e0Alg]

private theorem pi1_e0Vec : pi1 (toAlg e0Vec) = 0 := by
  have heq : toAlg e0Vec = e0Alg := by
    simp only [e0Vec, e0Alg, map_add, toAlg_ptVec]
  rw [heq, pi1_e0Alg]

def sVec (d : V4) (t : ZMod 3) : V4Z3 → F2 :=
  ptVec (0, 0) t + ptVec d t

theorem hammingNorm_sVec_le (d : V4) (t : ZMod 3) : hammingNorm (sVec d t) ≤ 2 := by
  have h := hammingNorm_add_le (ptVec (0, 0) t) (ptVec d t)
  rw [hammingNorm_ptVec, hammingNorm_ptVec] at h
  exact h

private theorem pi0_sVec (d : V4) (t : ZMod 3) :
    pi0 (toAlg (sVec d t)) = AddMonoidAlgebra.single (0, 0) 1 + AddMonoidAlgebra.single d 1 := by
  simp only [sVec, map_add, pi0_ptVec]

private theorem pi1_sVec (d : V4) (t : ZMod 3) :
    pi1 (toAlg (sVec d t)) =
      AddMonoidAlgebra.single (0, 0) (omegaPow t) + AddMonoidAlgebra.single d (omegaPow t) := by
  simp only [sVec, map_add, pi1_ptVec]

theorem augV4_pi0_sVec (d : V4) (t : ZMod 3) : augHom (pi0 (toAlg (sVec d t))) = 0 := by
  rw [pi0_sVec, map_add, augHom_single, augHom_single]; decide

private theorem augV4_pi1_sVec (d : V4) (t : ZMod 3) : augHom (pi1 (toAlg (sVec d t))) = 0 := by
  rw [pi1_sVec, map_add, augHom_single, augHom_single,
    add_self_of_two_eq_zero (CharTwo.two_eq_zero : (2 : GF4) = 0)]

theorem coordV4_pi0_sVec (d : V4) (t : ZMod 3) :
    coordV4 (pi0 (toAlg (sVec d t))) = d := by
  rw [pi0_sVec, coordV4_add, coordV4_single_00]
  rcases v4_cases d with rfl | rfl | rfl | rfl
  · rw [coordV4_single_00]; refine Prod.ext ?_ ?_ <;> decide
  · rw [coordV4_single_10]; refine Prod.ext ?_ ?_ <;> decide
  · rw [coordV4_single_01]; refine Prod.ext ?_ ?_ <;> decide
  · rw [coordV4_single_11]; refine Prod.ext ?_ ?_ <;> decide

private theorem coordV4_pi1_sVec (d : V4) (t : ZMod 3) :
    coordV4 (pi1 (toAlg (sVec d t))) = (f2ToF4 d.1 * omegaPow t, f2ToF4 d.2 * omegaPow t) := by
  rw [pi1_sVec, coordV4_add, coordV4_single_00]
  rcases v4_cases d with rfl | rfl | rfl | rfl
  · rw [coordV4_single_00]; refine Prod.ext ?_ ?_ <;> simp [show f2ToF4 0 = 0 from rfl]
  · rw [coordV4_single_10]; refine Prod.ext ?_ ?_ <;> simp [show f2ToF4 1 = 1 from rfl,
      show f2ToF4 0 = 0 from rfl]
  · rw [coordV4_single_01]; refine Prod.ext ?_ ?_ <;> simp [show f2ToF4 1 = 1 from rfl,
      show f2ToF4 0 = 0 from rfl]
  · rw [coordV4_single_11]; refine Prod.ext ?_ ?_ <;> simp [show f2ToF4 1 = 1 from rfl]

theorem det2_f2_ne_zero_iff {p q : V4} (hp : p ≠ (0, 0)) (hq : q ≠ (0, 0)) :
    det2 p q ≠ 0 ↔ p ≠ q := by
  rcases v4_cases p with rfl | rfl | rfl | rfl <;>
  rcases v4_cases q with rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl hp | exact absurd rfl hq | decide

theorem det2_f4_of_v4 {p q : V4} (hp : p ≠ (0, 0)) (hq : q ≠ (0, 0)) (hne : p ≠ q) :
    det2 (f2ToF4 p.1, f2ToF4 p.2) (f2ToF4 q.1, f2ToF4 q.2) = 1 := by
  rcases v4_cases p with rfl | rfl | rfl | rfl <;>
  rcases v4_cases q with rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl hp | exact absurd rfl hq | exact absurd rfl hne | decide

/-- Structural trichotomy for any `r1 ∈ m₁` (`augHom r1 = 0`): either `r1` admits a weight-`≤ 4`
annihilator hitting EVERY nonzero `d : V4` in `coordV4 ∘ pi0`, OR `r1` is supported on a single
`V4`-direction `vr ≠ (0, 0)` modulo `socleV4 GF4`. -/
private theorem m1_ann_or_single_dir {r1 : AddMonoidAlgebra GF4 V4} (hr1 : augHom r1 = 0) :
    (∀ d : V4, d ≠ (0, 0) → ∃ q : V4Z3 → F2, hammingNorm q ≤ 4 ∧
      augHom (pi0 (toAlg q)) = 0 ∧ coordV4 (pi0 (toAlg q)) = d ∧ r1 * pi1 (toAlg q) = 0) ∨
    (∃ (vr : V4) (α β : GF4), vr ≠ (0, 0) ∧ α ≠ 0 ∧
      r1 = α • (AddMonoidAlgebra.single (0, 0) 1 + AddMonoidAlgebra.single vr 1) +
        β • socleV4 GF4) := by
  by_cases hcr : coordV4 r1 = (0, 0)
  · left
    intro d _
    refine ⟨sVec d 0, (hammingNorm_sVec_le d 0).trans (by omega), augV4_pi0_sVec d 0,
      coordV4_pi0_sVec d 0, ?_⟩
    rw [mul_eq_det_smul_socleV4 (CharTwo.two_eq_zero : (2 : GF4) = 0) hr1 (augV4_pi1_sVec d 0),
      hcr, det2,
      zero_mul, zero_mul, add_zero, zero_smul]
  · obtain ⟨r1', hr1'_aug, hr1'_coord, hc00, hshift⟩ := exists_shift_coeff_zero hr1
    have hsum3 : r1'.coeff (1, 0) + r1'.coeff (0, 1) + r1'.coeff (1, 1) = 0 := by
      have h := hr1'_aug; rw [augHom_v4] at h; rw [hc00, zero_add] at h; exact h
    by_cases hnz : r1'.coeff (1, 0) ≠ 0 ∧ r1'.coeff (0, 1) ≠ 0 ∧ r1'.coeff (1, 1) ≠ 0
    · left
      intro d hd
      obtain ⟨q, hwt, haug, hdir, hpi1⟩ := exists_lift_three hc00 hnz d hd
      refine ⟨q, hwt, haug, hdir, ?_⟩
      rw [hpi1, mul_eq_det_smul_socleV4 (CharTwo.two_eq_zero : (2 : GF4) = 0) hr1 hr1'_aug,
        hr1'_coord,
        det2_self (CharTwo.two_eq_zero : (2 : GF4) = 0), zero_smul]
    · right
      have hzero : r1'.coeff (1, 0) = 0 ∨ r1'.coeff (0, 1) = 0 ∨ r1'.coeff (1, 1) = 0 := by
        by_contra hall; push Not at hall; exact hnz hall
      obtain ⟨x, rfl⟩ := exists_v4Alg_eq r1
      have hr' : ∀ g : V4, r1'.coeff g = (v4Alg x).coeff g + x.1 := fun g => by
        have := congrArg (fun t : AddMonoidAlgebra GF4 V4 => t.coeff g) hshift
        simp only [coeff_v4Alg_00, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
          AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, coeff_socleV4,
          mul_one] at this
        rw [this, add_assoc, add_self_of_two_eq_zero (CharTwo.two_eq_zero : (2 : GF4) = 0),
          add_zero]
      simp only [hr', coeff_v4Alg_10, coeff_v4Alg_01, coeff_v4Alg_11] at hzero
      rw [augHom_v4Alg] at hr1
      simp only [coordV4, coeff_v4Alg_10, coeff_v4Alg_01, coeff_v4Alg_11, Prod.mk.injEq] at hcr
      have h2 : (2 : GF4) = 0 := (CharTwo.two_eq_zero : (2 : GF4) = 0)
      have hdir : ∀ (vr : V4) (y : GF4 × GF4 × GF4 × GF4) (α β : GF4), vr ≠ (0, 0) → α ≠ 0 →
          AddMonoidAlgebra.single (0, 0) (1 : GF4) + AddMonoidAlgebra.single vr 1 = v4Alg y →
          x = α • y + β • (1, 1, 1, 1) →
          ∃ (vr : V4) (α β : GF4), vr ≠ (0, 0) ∧ α ≠ 0 ∧
            v4Alg x = α • (AddMonoidAlgebra.single (0, 0) 1 + AddMonoidAlgebra.single vr 1) +
              β • socleV4 GF4 := fun vr y α β hvr hα hy hx =>
        ⟨vr, α, β, hvr, hα, by rw [hy, socleV4, smul_v4Alg, smul_v4Alg, ← v4Alg_add, ← hx]⟩
      obtain ⟨x1, x2, x3, x4⟩ := x
      simp only at hzero hr1 hcr
      rcases hzero with h | h | h
      · refine hdir (1, 0) (1, 1, 0, 0) (x1 + x3) x3 (by decide) (fun h0 => hcr (by grind))
          (by simp [v4Alg]) ?_
        simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk.injEq]
        grind
      · refine hdir (0, 1) (1, 0, 1, 0) (x1 + x2) x2 (by decide) (fun h0 => hcr (by grind))
          (by simp [v4Alg]) ?_
        simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk.injEq]
        grind
      · refine hdir (1, 1) (1, 0, 0, 1) (x1 + x2) x2 (by decide) (fun h0 => hcr (by grind))
          (by simp [v4Alg]) ?_
        simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk.injEq]
        grind

private theorem coordV4_single_dir_f4 (vr : V4) (α β : GF4) :
    coordV4 (α • (AddMonoidAlgebra.single (0, 0) 1 + AddMonoidAlgebra.single vr 1) +
      β • socleV4 GF4) = (α * f2ToF4 vr.1, α * f2ToF4 vr.2) := by
  rw [coordV4_add, coordV4_smul, coordV4_smul, coordV4_socleV4 (CharTwo.two_eq_zero : (2 : GF4) =
    0), coordV4_add,
    coordV4_single_00]
  rcases v4_cases vr with rfl | rfl | rfl | rfl
  · rw [coordV4_single_00]; refine Prod.ext ?_ ?_ <;> simp [show f2ToF4 0 = 0 from rfl]
  · rw [coordV4_single_10]; refine Prod.ext ?_ ?_ <;> simp [show f2ToF4 1 = 1 from rfl,
      show f2ToF4 0 = 0 from rfl]
  · rw [coordV4_single_01]; refine Prod.ext ?_ ?_ <;> simp [show f2ToF4 1 = 1 from rfl,
      show f2ToF4 0 = 0 from rfl]
  · rw [coordV4_single_11]; refine Prod.ext ?_ ?_ <;> simp [show f2ToF4 1 = 1 from rfl]

private theorem mul_single_dir_f4 {vs : V4} (hvs : vs ≠ (0, 0)) (v : V4) :
    (AddMonoidAlgebra.single (0, 0) (1 : GF4) + AddMonoidAlgebra.single vs 1) *
      AddMonoidAlgebra.single v 1 =
    if v = (0, 0) ∨ v = vs then
      AddMonoidAlgebra.single (0, 0) 1 + AddMonoidAlgebra.single vs 1
    else
      (AddMonoidAlgebra.single (0, 0) 1 + AddMonoidAlgebra.single vs 1) + socleV4 GF4 := by
  have key : ∀ vs v u : V4, vs ≠ (0, 0) →
      (if (0, 0) = u - v then (1 : GF4) else 0) + (if vs = u - v then 1 else 0) =
        (if (0, 0) = u then 1 else 0) + (if vs = u then 1 else 0) +
          if v = (0, 0) ∨ v = vs then 0 else 1 := by decide
  have hsoc : ∀ u : V4, (if v = (0, 0) ∨ v = vs then 0 else socleV4 GF4).coeff u =
      if v = (0, 0) ∨ v = vs then 0 else 1 := fun u => by
    split_ifs <;> simp [coeff_socleV4]
  rw [show ∀ x : AddMonoidAlgebra GF4 V4, (if v = (0, 0) ∨ v = vs then x else x + socleV4 GF4) =
    x + if v = (0, 0) ∨ v = vs then 0 else socleV4 GF4 from fun x => by split_ifs <;> simp]
  ext1
  refine Finsupp.ext fun u => ?_
  rw [AddMonoidAlgebra.coeff_mul_single_apply, mul_one, ← sub_eq_add_neg]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply, hsoc]
  exact key vs v u hvs

private theorem exists_shift_family_F1 {b c : V4Z3 → F2}
    (hb0 : augHom (pi0 (toAlg b)) = 0) (hc0 : augHom (pi0 (toAlg c)) = 0)
    {vs : V4} (hvs : vs ≠ (0, 0))
    (hcb : coordV4 (pi0 (toAlg b)) ≠ (0, 0))
    (hbc_coord : coordV4 (pi0 (toAlg b)) = coordV4 (pi0 (toAlg c)))
    (hvs_ne : vs ≠ coordV4 (pi0 (toAlg b))) :
    ∃ sh : V4, (sh = (0, 0) ∨ sh = vs) ∧
      pi0 (toAlg b) + pi0 (toAlg c) * AddMonoidAlgebra.single sh 1 = 0 ∧
      pi0 (toAlg b) + pi0 (toAlg c) *
        AddMonoidAlgebra.single (sh + coordV4 (pi0 (toAlg b))) 1 = 0 := by
  let hs : V4 := coordV4 (pi0 (toAlg b))
  have hinv_hs : pi0 (toAlg c) * AddMonoidAlgebra.single hs 1 = pi0 (toAlg c) := by
    have hdiff : pi0 (toAlg c) * (AddMonoidAlgebra.single (0, 0) 1 +
        AddMonoidAlgebra.single hs 1) = 0 := by
      have haug : augHom (AddMonoidAlgebra.single ((0 : ZMod 2), (0 : ZMod 2)) (1 : F2) +
          AddMonoidAlgebra.single hs 1) = 0 := by
        rw [map_add, augHom_single, augHom_single]; decide
      have hcs : coordV4 (AddMonoidAlgebra.single ((0 : ZMod 2), (0 : ZMod 2)) (1 : F2) +
          AddMonoidAlgebra.single hs 1) = hs := by
        rw [← pi0_sVec hs 0]; exact coordV4_pi0_sVec hs 0
      rw [mul_eq_det_smul_socleV4 (CharTwo.two_eq_zero : (2 : F2) = 0) hc0 haug, hcs, ← hbc_coord]
      dsimp only [hs]; rw [det2_self (CharTwo.two_eq_zero : (2 : F2) = 0), zero_smul]
    rw [mul_add, mul_single_zero_v4, one_smul] at hdiff
    calc pi0 (toAlg c) * AddMonoidAlgebra.single hs 1
        = (pi0 (toAlg c) + pi0 (toAlg c)) + pi0 (toAlg c) * AddMonoidAlgebra.single hs 1 := by
            rw [add_self_addMonoidAlgebra, zero_add]
      _ = pi0 (toAlg c) + (pi0 (toAlg c) + pi0 (toAlg c) * AddMonoidAlgebra.single hs 1) := by
            abel
      _ = pi0 (toAlg c) := by rw [hdiff, add_zero]
  have hflip_vs : pi0 (toAlg c) * AddMonoidAlgebra.single vs 1 = pi0 (toAlg c) + socleV4 F2 := by
    have hdiff : pi0 (toAlg c) * (AddMonoidAlgebra.single (0, 0) 1 +
        AddMonoidAlgebra.single vs 1) = socleV4 F2 := by
      have haug : augHom (AddMonoidAlgebra.single ((0 : ZMod 2), (0 : ZMod 2)) (1 : F2) +
          AddMonoidAlgebra.single vs 1) = 0 := by
        rw [map_add, augHom_single, augHom_single]; decide
      have hcs : coordV4 (AddMonoidAlgebra.single ((0 : ZMod 2), (0 : ZMod 2)) (1 : F2) +
          AddMonoidAlgebra.single vs 1) = vs := by
        rw [← pi0_sVec vs 0]; exact coordV4_pi0_sVec vs 0
      rw [mul_eq_det_smul_socleV4 (CharTwo.two_eq_zero : (2 : F2) = 0) hc0 haug, hcs, ← hbc_coord]
      have hdet1 : det2 hs vs = 1 := by
        have hne : det2 hs vs ≠ 0 := (det2_f2_ne_zero_iff hcb hvs).2 hvs_ne.symm
        exact (F2.eq_zero_or_eq_one _).resolve_left hne
      dsimp only [hs] at hdet1 ⊢
      rw [hdet1, one_smul]
    rw [mul_add, mul_single_zero_v4, one_smul] at hdiff
    calc pi0 (toAlg c) * AddMonoidAlgebra.single vs 1
        = (pi0 (toAlg c) + pi0 (toAlg c)) + pi0 (toAlg c) * AddMonoidAlgebra.single vs 1 := by
            rw [add_self_addMonoidAlgebra, zero_add]
      _ = pi0 (toAlg c) + (pi0 (toAlg c) + pi0 (toAlg c) * AddMonoidAlgebra.single vs 1) := by
            abel
      _ = pi0 (toAlg c) + socleV4 F2 := by rw [hdiff]
  have hbc_diff_aug : augHom (pi0 (toAlg b) + pi0 (toAlg c)) = 0 := by
    rw [map_add, hb0, hc0, add_zero]
  have hbc_diff_coord : coordV4 (pi0 (toAlg b) + pi0 (toAlg c)) = (0, 0) := by
    rw [coordV4_add, ← hbc_coord]; refine Prod.ext ?_ ?_ <;> exact F2.add_self _
  have hbc_soc := eq_smul_socleV4_of_augV4_zero_of_coordV4_zero (CharTwo.two_eq_zero : (2 : F2) = 0)
    hbc_diff_aug hbc_diff_coord
  have hbc_eq : pi0 (toAlg b) = pi0 (toAlg c) +
      (pi0 (toAlg b) + pi0 (toAlg c)).coeff (1, 1) • socleV4 F2 := by
    rw [← hbc_soc]
    calc pi0 (toAlg b) = pi0 (toAlg b) + (pi0 (toAlg c) + pi0 (toAlg c)) := by
          rw [add_self_addMonoidAlgebra, add_zero]
      _ = pi0 (toAlg c) + (pi0 (toAlg b) + pi0 (toAlg c)) := by abel
  rcases F2.eq_zero_or_eq_one ((pi0 (toAlg b) + pi0 (toAlg c)).coeff (1, 1)) with hε | hε
  · rw [hε, zero_smul, add_zero] at hbc_eq
    refine ⟨(0, 0), Or.inl rfl, ?_, ?_⟩
    · rw [mul_single_zero_v4, one_smul, hbc_eq, add_self_addMonoidAlgebra]
    · rw [Prod.mk_zero_zero, zero_add, hinv_hs, hbc_eq, add_self_addMonoidAlgebra]
  · rw [hε, one_smul] at hbc_eq
    refine ⟨vs, Or.inr rfl, ?_, ?_⟩
    · rw [hflip_vs, hbc_eq, add_self_addMonoidAlgebra]
    · have hmul_sum : pi0 (toAlg c) * AddMonoidAlgebra.single (vs + hs) 1 =
          (pi0 (toAlg c) * AddMonoidAlgebra.single hs 1) * AddMonoidAlgebra.single vs 1 := by
        rw [mul_assoc, AddMonoidAlgebra.single_mul_single, one_mul, add_comm]
      rw [hmul_sum, hinv_hs, hflip_vs, hbc_eq, add_self_addMonoidAlgebra]

/-- Helper for Family F1 in Theorem B1: when `b0, c0` share the same nonzero coordinate `hs` in
`m₀ / (J₀)`, and `b1, c1` share the same nonzero direction `vs ≠ hs` in `m₁ / (J₁)`, there is a
weight-`≤ 4` `Z`-logical `(0, ptVec (0, 0) 0, q2)` (with `augHom (pi0 q1) = 1` ⇒ Rule 1). -/
private theorem zDistance_le_four_family_F1 {a b c : V4Z3 → F2}
    (ha0 : augHom (pi0 (toAlg a)) = 0) (hb0 : augHom (pi0 (toAlg b)) = 0)
    (hc0 : augHom (pi0 (toAlg c)) = 0)
    {vs : V4} {α β α' β' : GF4} (hvs : vs ≠ (0, 0)) (hα : α ≠ 0) (hα' : α' ≠ 0)
    (hcb : coordV4 (pi0 (toAlg b)) ≠ (0, 0))
    (hbc_coord : coordV4 (pi0 (toAlg b)) = coordV4 (pi0 (toAlg c)))
    (hvs_ne : vs ≠ coordV4 (pi0 (toAlg b)))
    (hb1_eq : pi1 (toAlg b) = α • (AddMonoidAlgebra.single (0, 0) 1 +
      AddMonoidAlgebra.single vs 1) + β • socleV4 GF4)
    (hc1_eq : pi1 (toAlg c) = α' • (AddMonoidAlgebra.single (0, 0) 1 +
      AddMonoidAlgebra.single vs 1) + β' • socleV4 GF4) :
    (groupCode a b c).zDistance ≤ 4 := by
  let hs : V4 := coordV4 (pi0 (toAlg b))
  obtain ⟨sh, hsh, hpi0_sh, hpi0_shhs⟩ :=
    exists_shift_family_F1 hb0 hc0 hvs hcb hbc_coord hvs_ne
  -- Now solve for x0, x1 : GF4!
  let r : GF4 := α * α'⁻¹
  have hr_ne : r ≠ 0 := fun h => by
    rcases mul_eq_zero.1 h with h0 | hinv
    · exact hα h0
    · have := mul_inv_cancel₀ hα'; rw [hinv,
        mul_zero] at this; exact (by decide : (0 : GF4) ≠ 1) this
  let x1 : GF4 := (β + β' * r) * α'⁻¹
  let x0 : GF4 := r + x1
  have hsh_in : sh = (0, 0) ∨ sh = vs := hsh
  have hshhs_not : ¬(sh + hs = (0, 0) ∨ sh + hs = vs) := by
    rintro (h0 | hv)
    · rcases hsh with hsh0 | hshv
      · rw [hsh0, Prod.mk_zero_zero, zero_add] at h0; exact hcb h0
      · rw [hshv] at h0
        have : vs = hs := by
          calc vs = vs + (hs + hs) := by rw [v4_add_self, add_zero]
            _ = (vs + hs) + hs := by abel
            _ = hs := by rw [h0, Prod.mk_zero_zero, zero_add]
        exact hvs_ne this
    · rcases hsh with hsh0 | hshv
      · rw [hsh0, Prod.mk_zero_zero, zero_add] at hv; exact hvs_ne hv.symm
      · rw [hshv] at hv
        have : hs = (0, 0) := by
          calc hs = (vs + vs) + hs := by rw [v4_add_self, zero_add]
            _ = vs + (vs + hs) := by abel
            _ = vs + vs := by rw [hv]
            _ = (0, 0) := v4_add_self vs
        exact hcb this
  have hpi1_sol : pi1 (toAlg b) + pi1 (toAlg c) *
      (AddMonoidAlgebra.single sh x0 + AddMonoidAlgebra.single (sh + hs) x1) = 0 := by
    have hsm : ∀ (v : V4) (c : GF4),
        AddMonoidAlgebra.single v c = c • AddMonoidAlgebra.single v (1 : GF4) := fun v c => by
      ext1; refine Finsupp.ext fun u => ?_; rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
        smul_eq_mul,
        AddMonoidAlgebra.coeff_single, Finsupp.single_apply, AddMonoidAlgebra.coeff_single,
          Finsupp.single_apply]; split_ifs <;> simp
    rw [hsm sh x0, hsm (sh + hs) x1, mul_add, mul_smul_comm, mul_smul_comm, hb1_eq, hc1_eq]
    rw [add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc]
    rw [mul_single_dir_f4 hvs sh, mul_single_dir_f4 hvs (sh + hs)]
    simp only [hsh_in, hshhs_not, ↓reduceIte]
    have hsoc_s : ∀ v : V4, socleV4 GF4 * AddMonoidAlgebra.single v (1 : GF4) = socleV4 GF4 :=
      fun v => by rw [mul_comm, mul_socleV4, augHom_single, one_smul]
    rw [hsoc_s sh, hsoc_s (sh + hs)]
    let S := AddMonoidAlgebra.single ((0 : ZMod 2), (0 : ZMod 2)) (1 : GF4) +
      AddMonoidAlgebra.single vs 1
    change (α • S + β • socleV4 GF4) +
      (x0 • (α' • S + β' • socleV4 GF4) +
       x1 • (α' • (S + socleV4 GF4) + β' • socleV4 GF4)) = 0
    have hcomb : (α • S + β • socleV4 GF4) +
        (x0 • (α' • S + β' • socleV4 GF4) + x1 • (α' • (S + socleV4 GF4) + β' • socleV4 GF4)) =
        (α + α' * (x0 + x1)) • S + (β + β' * (x0 + x1) + α' * x1) • socleV4 GF4 := by
      simp only [smul_add, smul_smul, add_smul, mul_add]
      have hcomm1 : x0 * α' = α' * x0 := mul_comm _ _
      have hcomm2 : x1 * α' = α' * x1 := mul_comm _ _
      have hcomm3 : x0 * β' = β' * x0 := mul_comm _ _
      have hcomm4 : x1 * β' = β' * x1 := mul_comm _ _
      rw [hcomm1, hcomm2, hcomm3, hcomm4]
      abel
    rw [hcomb]
    have hx01 : x0 + x1 = r := by
      dsimp only [x0]; rw [add_assoc, add_self_of_two_eq_zero (CharTwo.two_eq_zero : (2 : GF4) =
        0), add_zero]
    have hcoeff1 : α + α' * (x0 + x1) = 0 := by
      rw [hx01]; dsimp only [r]
      calc α + α' * (α * α'⁻¹) = α + α * (α' * α'⁻¹) := by ring
        _ = α + α * 1 := by rw [mul_inv_cancel₀ hα']
        _ = α + α := by rw [mul_one]
        _ = 0 := add_self_of_two_eq_zero (CharTwo.two_eq_zero : (2 : GF4) = 0) _
    have hcoeff2 : β + β' * (x0 + x1) + α' * x1 = 0 := by
      rw [hx01]; dsimp only [x1]
      calc β + β' * r + α' * ((β + β' * r) * α'⁻¹)
          = (β + β' * r) + (β + β' * r) * (α' * α'⁻¹) := by ring
        _ = (β + β' * r) + (β + β' * r) * 1 := by rw [mul_inv_cancel₀ hα']
        _ = (β + β' * r) + (β + β' * r) := by rw [mul_one]
        _ = 0 := add_self_of_two_eq_zero (CharTwo.two_eq_zero : (2 : GF4) = 0) _
    rw [hcoeff1, hcoeff2, zero_smul, zero_smul, add_zero]
  -- Build q2 of weight ≤ 3 matching pi0 and pi1!
  have hex_q2 : ∃ q2 : V4Z3 → F2, hammingNorm q2 ≤ 3 ∧
      pi0 (toAlg b) + pi0 (toAlg c) * pi0 (toAlg q2) = 0 ∧
      pi1 (toAlg b) + pi1 (toAlg c) * pi1 (toAlg q2) = 0 := by
    by_cases hx0 : x0 = 0
    · refine ⟨unitLiftVec (sh + hs) x1,
        (hammingNorm_unitLiftVec_le _ _).trans (by split_ifs <;> omega), ?_, ?_⟩
      · have hx1ne : x1 ≠ 0 := fun h => hr_ne (by
          have : x0 + x1 = r := by
            dsimp only [x0]; rw [add_assoc,
              add_self_of_two_eq_zero (CharTwo.two_eq_zero : (2 : GF4) = 0), add_zero]
          rw [hx0, h, add_zero] at this; exact this.symm)
        simp only [pi0_unitLiftVec, hx1ne, ↓reduceIte]; exact hpi0_shhs
      · rw [pi1_unitLiftVec]
        simpa [hx0] using hpi1_sol
    · refine ⟨unitLiftVec sh x0 + pairVec (sh + hs) x1, ?_, ?_, ?_⟩
      · have h := hammingNorm_add_le (unitLiftVec sh x0) (pairVec (sh + hs) x1)
        have n1 := hammingNorm_unitLiftVec_le sh x0
        have n2 := hammingNorm_pairVec_le (sh + hs) x1
        split_ifs at n1 n2 <;> omega
      · rw [map_add, map_add, pi0_unitLiftVec, pi0_pairVec, add_zero]
        simp only [hx0, ↓reduceIte]; exact hpi0_sh
      · rw [map_add, map_add, pi1_unitLiftVec, pi1_pairVec]; exact hpi1_sol
  obtain ⟨q2, hwt2, hq2_0, hq2_1⟩ := hex_q2
  refine zDistance_le_of_witness_v4z3 (m := 4) (q0 := 0) (q1 := ptVec (0, 0) 0) (q2 := q2)
    ?_ ?_ (fun hmem => ?_) ?_
  · simp only [map_zero, mul_zero, zero_add, pi0_ptVec, mul_single_zero_v4, one_smul]
    exact hq2_0
  · simp only [map_zero, mul_zero, zero_add, pi1_ptVec, omegaPow_zero, mul_single_zero_v4, one_smul]
    exact hq2_1
  · obtain ⟨u, v, w, h0, h1, h2⟩ := mem_im_hZ_pi0_of_mem_C_Z hmem
    have haug := augV4_eq_zero_of_im_hZ_v4 ha0 hb0 hc0 ⟨u, v, w, h0, h1, h2⟩
    rw [pi0_ptVec, augHom_single] at haug
    exact one_ne_zero haug.2.1
  · have h0 : hammingNorm (0 : V4Z3 → F2) = 0 := by simp [hammingNorm]
    rw [h0, hammingNorm_ptVec]; omega

/-- Helper for Theorem B1 when `coordV4 (pi0 c) = (0, 0)` (so `pi0 c = socleV4 F2`) and
`coordV4 (pi0 b) ≠ (0, 0)` while `pi1 b` has a single direction `vb ≠ coordV4 (pi0 b)`. -/
private theorem zDistance_le_four_c0_socle {a b c : V4Z3 → F2}
    (ha0 : augHom (pi0 (toAlg a)) = 0) (hb0 : augHom (pi0 (toAlg b)) = 0)
    (hc0 : augHom (pi0 (toAlg c)) = 0) (hc0_ne : pi0 (toAlg c) ≠ 0)
    (hcc0 : coordV4 (pi0 (toAlg c)) = (0, 0))
    (hdet_ab : det2 (coordV4 (pi0 (toAlg a))) (coordV4 (pi0 (toAlg b))) ≠ 0)
    (hc1 : augHom (pi1 (toAlg c)) = 0)
    {vb : V4} {α β : GF4} (hvb : vb ≠ (0, 0)) (hα : α ≠ 0)
    (hvb_ne : vb ≠ coordV4 (pi0 (toAlg b)))
    (hb1_eq : pi1 (toAlg b) = α • (AddMonoidAlgebra.single (0, 0) 1 +
      AddMonoidAlgebra.single vb 1) + β • socleV4 GF4) :
    (groupCode a b c).zDistance ≤ 4 := by
  have hcb0 : coordV4 (pi0 (toAlg b)) ≠ (0, 0) := fun h => by
    rw [h, det2, mul_zero, mul_zero, add_zero] at hdet_ab; exact hdet_ab rfl
  have hc0_soc : pi0 (toAlg c) = socleV4 F2 := by
    have hs := eq_smul_socleV4_of_augV4_zero_of_coordV4_zero (CharTwo.two_eq_zero : (2 : F2) =
      0) hc0 hcc0
    rcases F2.eq_zero_or_eq_one ((pi0 (toAlg c)).coeff (1, 1)) with h0 | h1
    · rw [h0, zero_smul] at hs; exact absurd hs hc0_ne
    · rw [h1, one_smul] at hs; exact hs
  have hb1_aug : augHom (pi1 (toAlg b)) = 0 := by
    rw [hb1_eq, map_add]
    have h1 : augHom (α • (AddMonoidAlgebra.single ((0 : ZMod 2), (0 : ZMod 2)) (1 : GF4) +
        AddMonoidAlgebra.single vb 1)) = 0 := by
      rw [map_smul, map_add, augHom_single, augHom_single,
        add_self_of_two_eq_zero (CharTwo.two_eq_zero : (2 : GF4) = 0), smul_zero]
    have h2 : augHom (β • socleV4 GF4) = 0 := by
      rw [map_smul, augHom_socleV4 (CharTwo.two_eq_zero : (2 : GF4) = 0), smul_zero]
    rw [h1, h2, add_zero]
  by_cases hcc1 : coordV4 (pi1 (toAlg c)) = (0, 0)
  · -- Family F2 (wt = 2 + 1 = 3, augHom (pi0 q2) = 1 ⇒ Rule 1!).
    have hc1_soc := eq_smul_socleV4_of_augV4_zero_of_coordV4_zero (CharTwo.two_eq_zero : (2 : GF4)
      = 0) hc1 hcc1
    let γ := (pi1 (toAlg c)).coeff (1, 1)
    by_cases hγ : γ = 0
    · rw [show (pi1 (toAlg c)).coeff (1, 1) = γ from rfl, hγ, zero_smul] at hc1_soc
      refine zDistance_le_of_witness_v4z3 (m := 4) (q0 := 0) (q1 := sVec vb 0)
        (q2 := ptVec (0, 0) 0) ?_ ?_ (fun hmem => ?_) ?_
      · simp only [map_zero, mul_zero, zero_add, pi0_ptVec, hc0_soc]
        rw [mul_single_zero_v4, one_smul]
        rw [mul_eq_det_smul_socleV4 (CharTwo.two_eq_zero : (2 : F2) =
          0) hb0 (augV4_pi0_sVec vb 0), coordV4_pi0_sVec]
        have hd1 : det2 (coordV4 (pi0 (toAlg b))) vb = 1 :=
          (F2.eq_zero_or_eq_one _).resolve_left ((det2_f2_ne_zero_iff hcb0 hvb).2 hvb_ne.symm)
        rw [hd1, one_smul]; exact add_self_addMonoidAlgebra _
      · simp only [map_zero, mul_zero, zero_add, hc1_soc, zero_mul, add_zero]
        rw [mul_eq_det_smul_socleV4 (CharTwo.two_eq_zero : (2 : GF4) =
          0) hb1_aug (augV4_pi1_sVec vb 0), hb1_eq,
          coordV4_single_dir_f4, coordV4_pi1_sVec, omegaPow_zero]
        have hd0 : det2 (α * f2ToF4 vb.1, α * f2ToF4 vb.2)
            (f2ToF4 vb.1 * 1, f2ToF4 vb.2 * 1) = 0 := by
          dsimp only [det2]; rw [mul_one, mul_one]
          calc α * f2ToF4 vb.1 * f2ToF4 vb.2 + α * f2ToF4 vb.2 * f2ToF4 vb.1
              = α * f2ToF4 vb.1 * f2ToF4 vb.2 + α * f2ToF4 vb.1 * f2ToF4 vb.2 := by ring
            _ = 0 := add_self_of_two_eq_zero (CharTwo.two_eq_zero : (2 : GF4) = 0) _
        rw [hd0, zero_smul]
      · obtain ⟨u, v, w, h0, h1, h2⟩ := mem_im_hZ_pi0_of_mem_C_Z hmem
        have haug := augV4_eq_zero_of_im_hZ_v4 ha0 hb0 hc0 ⟨u, v, w, h0, h1, h2⟩
        rw [pi0_ptVec, augHom_single] at haug
        exact one_ne_zero haug.2.2
      · have h0 : hammingNorm (0 : V4Z3 → F2) = 0 := by simp [hammingNorm]
        have h1 := hammingNorm_sVec_le vb 0
        rw [h0, hammingNorm_ptVec]; omega
    · -- γ ≠ 0: pick v3 = coordV4 b0 + vb (distinct from 0, coordV4 b0, vb)!
      let v3 : V4 := coordV4 (pi0 (toAlg b)) + vb
      have hv3_ne0 : v3 ≠ (0, 0) := fun h => hvb_ne (by
        dsimp only [v3] at h
        calc vb = (coordV4 (pi0 (toAlg b)) + coordV4 (pi0 (toAlg b))) + vb := by
              rw [v4_add_self, zero_add]
          _ = coordV4 (pi0 (toAlg b)) + (coordV4 (pi0 (toAlg b)) + vb) := by abel
          _ = coordV4 (pi0 (toAlg b)) := by rw [h, Prod.mk_zero_zero, add_zero])
      have hv3_neb : v3 ≠ coordV4 (pi0 (toAlg b)) := fun h => hvb (by
        dsimp only [v3] at h
        have := congrArg (coordV4 (pi0 (toAlg b)) + ·) h
        rw [← add_assoc, v4_add_self, zero_add] at this
        exact this)
      have hv3_nevb : v3 ≠ vb := fun h => hcb0 (by
        dsimp only [v3] at h
        have := congrArg (· + vb) h
        rw [add_assoc, v4_add_self, add_zero] at this
        exact this)
      obtain ⟨k, hk⟩ := exists_omegaPow_mul_add_zero hα hγ
      refine zDistance_le_of_witness_v4z3 (m := 4) (q0 := 0) (q1 := sVec v3 0)
        (q2 := ptVec (0, 0) k) ?_ ?_ (fun hmem => ?_) ?_
      · simp only [map_zero, mul_zero, zero_add, pi0_ptVec, hc0_soc]
        rw [mul_single_zero_v4, one_smul]
        rw [mul_eq_det_smul_socleV4 (CharTwo.two_eq_zero : (2 : F2) =
          0) hb0 (augV4_pi0_sVec v3 0), coordV4_pi0_sVec]
        have hd1 : det2 (coordV4 (pi0 (toAlg b))) v3 = 1 :=
          (F2.eq_zero_or_eq_one _).resolve_left ((det2_f2_ne_zero_iff hcb0 hv3_ne0).2 hv3_neb.symm)
        rw [hd1, one_smul]; exact add_self_addMonoidAlgebra _
      · simp only [map_zero, mul_zero, zero_add, pi1_ptVec]
        rw [mul_eq_det_smul_socleV4 (CharTwo.two_eq_zero : (2 : GF4) =
          0) hb1_aug (augV4_pi1_sVec v3 0), hb1_eq,
          coordV4_single_dir_f4, coordV4_pi1_sVec, omegaPow_zero]
        have hd1 : det2 (α * f2ToF4 vb.1, α * f2ToF4 vb.2)
            (f2ToF4 v3.1 * 1, f2ToF4 v3.2 * 1) = α := by
          have h1 := det2_f4_of_v4 hvb hv3_ne0 hv3_nevb.symm
          dsimp only [det2] at h1 ⊢
          grind
        rw [hd1, hc1_soc, mul_comm (γ • socleV4 GF4), mul_smul_comm, mul_socleV4, augHom_single,
          smul_smul, ← add_smul, hk, zero_smul]
      · obtain ⟨u, v, w, h0, h1, h2⟩ := mem_im_hZ_pi0_of_mem_C_Z hmem
        have haug := augV4_eq_zero_of_im_hZ_v4 ha0 hb0 hc0 ⟨u, v, w, h0, h1, h2⟩
        rw [pi0_ptVec, augHom_single] at haug
        exact one_ne_zero haug.2.2
      · have h0 : hammingNorm (0 : V4Z3 → F2) = 0 := by simp [hammingNorm]
        have h1 := hammingNorm_sVec_le v3 0
        rw [h0, hammingNorm_ptVec]; omega
  · -- coordV4 c1 ≠ (0, 0): pick s' ∈ {(1,0), (0,1)} with det2(coord c1, s') ≠ 0!
    have hex_s' : ∃ s' : V4, s' ≠ (0, 0) ∧
        det2 (coordV4 (pi1 (toAlg c))) (f2ToF4 s'.1, f2ToF4 s'.2) ≠ 0 := by
      by_cases h1 : (coordV4 (pi1 (toAlg c))).1 ≠ 0
      · refine ⟨(0, 1), by decide, ?_⟩
        simpa [det2, show f2ToF4 0 = 0 from rfl, show f2ToF4 1 = 1 from rfl] using h1
      · push Not at h1
        have h2 : (coordV4 (pi1 (toAlg c))).2 ≠ 0 := fun h => hcc1 (Prod.ext h1 h)
        refine ⟨(1, 0), by decide, ?_⟩
        simpa [det2, show f2ToF4 0 = 0 from rfl, show f2ToF4 1 = 1 from rfl] using h2
    obtain ⟨s', hs'_ne, hdet_c1⟩ := hex_s'
    obtain ⟨k, hk⟩ := exists_omegaPow_mul_add_zero hα hdet_c1
    refine zDistance_le_of_witness_v4z3 (m := 4) (q0 := 0) (q1 := sVec (coordV4 (pi0 (toAlg b))) 0)
      (q2 := sVec s' k) ?_ ?_ (fun hmem => ?_) ?_
    · simp only [map_zero, mul_zero, zero_add]
      rw [mul_eq_det_smul_socleV4 (CharTwo.two_eq_zero : (2 : F2) = 0) hb0 (augV4_pi0_sVec _ 0),
        coordV4_pi0_sVec,
        det2_self (CharTwo.two_eq_zero : (2 : F2) = 0), zero_smul, zero_add]
      rw [mul_eq_det_smul_socleV4 (CharTwo.two_eq_zero : (2 : F2) = 0) hc0 (augV4_pi0_sVec _ k),
        hcc0, det2,
        zero_mul, zero_mul, add_zero, zero_smul]
    · simp only [map_zero, mul_zero, zero_add]
      rw [mul_eq_det_smul_socleV4 (CharTwo.two_eq_zero : (2 : GF4) =
        0) hb1_aug (augV4_pi1_sVec _ 0), hb1_eq,
        coordV4_single_dir_f4, coordV4_pi1_sVec, omegaPow_zero]
      have hd1 : det2 (α * f2ToF4 vb.1, α * f2ToF4 vb.2)
          (f2ToF4 (coordV4 (pi0 (toAlg b))).1 * 1, f2ToF4 (coordV4 (pi0 (toAlg b))).2 * 1) = α := by
        have h1 := det2_f4_of_v4 hvb hcb0 hvb_ne
        dsimp only [det2] at h1 ⊢
        grind
      rw [hd1, mul_eq_det_smul_socleV4 (CharTwo.two_eq_zero : (2 : GF4) =
        0) hc1 (augV4_pi1_sVec s' k),
        coordV4_pi1_sVec, ← add_smul]
      have hd2 : det2 (coordV4 (pi1 (toAlg c)))
          (f2ToF4 s'.1 * omegaPow k, f2ToF4 s'.2 * omegaPow k) =
          det2 (coordV4 (pi1 (toAlg c))) (f2ToF4 s'.1, f2ToF4 s'.2) * omegaPow k := by
        dsimp only [det2]; ring
      rw [hd2, hk, zero_smul]
    · -- (0, pi0 q1, pi0 q2) ∉ im H_Z^T(F2[V4]) because c0 = J0 forces aug w = 0 ⇒ coord z1 = 0!
      obtain ⟨u, v, w, h0, h1, _⟩ := mem_im_hZ_pi0_of_mem_C_Z hmem
      simp only [map_zero] at h0
      have hc0' := congrArg coordV4 h0
      rw [coordV4_zero, coordV4_add, coordV4_mul (CharTwo.two_eq_zero : (2 : F2) = 0) hc0,
        coordV4_mul (CharTwo.two_eq_zero : (2 : F2) = 0) hb0, hcc0] at hc0'
      simp only [mul_zero, zero_add] at hc0'
      have hw : augHom w = 0 := by
        by_contra hw0
        have hw1 : augHom w = 1 := (F2.eq_zero_or_eq_one _).resolve_left hw0
        rw [hw1, one_mul, one_mul] at hc0'
        exact hcb0 (Prod.ext (congrArg Prod.fst hc0').symm (congrArg Prod.snd hc0').symm)
      have hc1' := congrArg coordV4 h1
      rw [coordV4_pi0_sVec, coordV4_add, coordV4_mul (CharTwo.two_eq_zero : (2 : F2) = 0) hc0,
        coordV4_mul (CharTwo.two_eq_zero : (2 : F2) = 0) ha0, hcc0, hw] at hc1'
      simp only [mul_zero, zero_mul, add_zero] at hc1'
      exact hcb0 hc1'
    · have h0 : hammingNorm (0 : V4Z3 → F2) = 0 := by simp [hammingNorm]
      have h1 := hammingNorm_sVec_le (coordV4 (pi0 (toAlg b))) 0
      have h2 := hammingNorm_sVec_le s' k
      omega

/-- Subcase 5c of Theorem B1: both `pi0 b, pi0 c` have nonzero coordinates in `m₀ / (J₀)`, and
both `pi1 b, pi1 c` have single nonzero directions `vb ≠ coordV4 (pi0 b)`,
`vc ≠ coordV4 (pi0 c)`. -/
private theorem zDistance_le_four_of_both_single_dir {a b c : V4Z3 → F2}
    (hmul2 : ∀ x y : F2, x * y = 0 → x = 0 ∨ y = 0)
    (ha0 : augHom (pi0 (toAlg a)) = 0) (hb0 : augHom (pi0 (toAlg b)) = 0)
    (hc0 : augHom (pi0 (toAlg c)) = 0)
    (hb1 : augHom (pi1 (toAlg b)) = 0) (hc1 : augHom (pi1 (toAlg c)) = 0)
    (hcb0 : coordV4 (pi0 (toAlg b)) ≠ (0, 0)) (hcc0 : coordV4 (pi0 (toAlg c)) ≠ (0, 0))
    {vb vc : V4} {α β α' β' : GF4}
    (hvb : vb ≠ (0, 0)) (hvc : vc ≠ (0, 0)) (hα : α ≠ 0) (hα' : α' ≠ 0)
    (hvbeq : vb ≠ coordV4 (pi0 (toAlg b))) (hvceq : vc ≠ coordV4 (pi0 (toAlg c)))
    (hb1_eq : pi1 (toAlg b) = α • (AddMonoidAlgebra.single (0, 0) 1 +
      AddMonoidAlgebra.single vb 1) + β • socleV4 GF4)
    (hc1_eq : pi1 (toAlg c) = α' • (AddMonoidAlgebra.single (0, 0) 1 +
      AddMonoidAlgebra.single vc 1) + β' • socleV4 GF4) :
    (groupCode a b c).zDistance ≤ 4 := by
  by_cases hbc_eq : coordV4 (pi0 (toAlg b)) = coordV4 (pi0 (toAlg c))
  · by_cases hvbc : vb = vc
    · subst hvbc
      exact zDistance_le_four_family_F1 ha0 hb0 hc0 hvb hα hα' hcb0 hbc_eq hvbeq hb1_eq hc1_eq
    · -- Subcase 5c.ii (vb ≠ vc): q1 = sVec vb 0, q2 = sVec vc 0!
      refine zDistance_le_of_witness_v4z3 (m := 4) (q0 := 0) (q1 := sVec vb 0) (q2 := sVec vc 0)
        ?_ ?_ (fun hmem => ?_) ?_
      · simp only [map_zero, mul_zero, zero_add]
        rw [mul_eq_det_smul_socleV4 (CharTwo.two_eq_zero : (2 : F2) = 0) hb0 (augV4_pi0_sVec vb 0),
          mul_eq_det_smul_socleV4 (CharTwo.two_eq_zero : (2 : F2) = 0) hc0 (augV4_pi0_sVec vc 0),
          coordV4_pi0_sVec, coordV4_pi0_sVec]
        have hd1 : det2 (coordV4 (pi0 (toAlg b))) vb = 1 :=
          (F2.eq_zero_or_eq_one _).resolve_left ((det2_f2_ne_zero_iff hcb0 hvb).2 (Ne.symm hvbeq))
        have hd2 : det2 (coordV4 (pi0 (toAlg c))) vc = 1 :=
          (F2.eq_zero_or_eq_one _).resolve_left ((det2_f2_ne_zero_iff hcc0 hvc).2 (Ne.symm hvceq))
        rw [hd1, hd2, one_smul]; exact add_self_addMonoidAlgebra _
      · simp only [map_zero, mul_zero, zero_add]
        rw [mul_eq_det_smul_socleV4 (CharTwo.two_eq_zero : (2 : GF4) = 0) hb1 (augV4_pi1_sVec vb 0),
          mul_eq_det_smul_socleV4 (CharTwo.two_eq_zero : (2 : GF4) = 0) hc1 (augV4_pi1_sVec vc 0),
          hb1_eq, hc1_eq, coordV4_single_dir_f4, coordV4_single_dir_f4,
          coordV4_pi1_sVec, coordV4_pi1_sVec, omegaPow_zero]
        have hd0 : ∀ (v : V4) (c : GF4), det2 (c * f2ToF4 v.1, c * f2ToF4 v.2)
            (f2ToF4 v.1 * 1, f2ToF4 v.2 * 1) = 0 := fun v c => by
          dsimp only [det2]; rw [mul_one, mul_one]
          grind [(CharTwo.two_eq_zero : (2 : GF4) = 0)]
        rw [hd0, hd0, zero_smul, add_zero]
      · -- On `im H_Z^T`, `coord b0 = coord c0 ≠ 0` and `z0 = 0` force `coord z1 = coord z2`.
        obtain ⟨u, v, w, h0, h1, h2⟩ := mem_im_hZ_pi0_of_mem_C_Z hmem
        simp only [map_zero] at h0
        have hc0' := congrArg coordV4 h0
        rw [coordV4_zero, coordV4_add, coordV4_mul (CharTwo.two_eq_zero : (2 : F2) = 0) hc0,
          coordV4_mul (CharTwo.two_eq_zero : (2 : F2) = 0) hb0, ← hbc_eq] at hc0'
        have huw : augHom u = augHom w := by
          rcases F2.eq_zero_or_eq_one (augHom u) with hu | hu <;>
          rcases F2.eq_zero_or_eq_one (augHom w) with hw | hw
          · rw [hu, hw]
          · rw [hu, hw] at hc0'; simp only [zero_mul, one_mul, zero_add] at hc0'
            exact absurd (Prod.ext (congrArg Prod.fst hc0').symm (congrArg Prod.snd hc0').symm) hcb0
          · rw [hu, hw] at hc0'; simp only [zero_mul, one_mul, add_zero] at hc0'
            exact absurd (Prod.ext (congrArg Prod.fst hc0').symm (congrArg Prod.snd hc0').symm) hcb0
          · rw [hu, hw]
        have hc1' := congrArg coordV4 h1
        have hc2' := congrArg coordV4 h2
        rw [coordV4_pi0_sVec, coordV4_add, coordV4_mul (CharTwo.two_eq_zero : (2 : F2) = 0) hc0,
          coordV4_mul (CharTwo.two_eq_zero : (2 : F2) = 0) ha0, ← hbc_eq] at hc1'
        rw [coordV4_pi0_sVec, coordV4_add, coordV4_mul (CharTwo.two_eq_zero : (2 : F2) = 0) ha0,
          coordV4_mul (CharTwo.two_eq_zero : (2 : F2) = 0) hb0, huw] at hc2'
        apply hvbc
        rw [hc1', hc2']
        refine Prod.ext ?_ ?_ <;> exact add_comm _ _
      · have h0 : hammingNorm (0 : V4Z3 → F2) = 0 := by simp [hammingNorm]
        have h1 := hammingNorm_sVec_le vb 0
        have h2 := hammingNorm_sVec_le vc 0
        omega
  · -- Subcase 5c.i: `coordV4 (pi0 b) ≠ coordV4 (pi0 c)`.
    obtain ⟨k, hk⟩ := exists_omegaPow_mul_add_zero hα hα'
    refine zDistance_le_of_witness_v4z3 (m := 4) (q0 := 0) (q1 := sVec (coordV4 (pi0 (toAlg b))) 0)
      (q2 := sVec (coordV4 (pi0 (toAlg c))) k) ?_ ?_ (fun hmem => ?_) ?_
    · simp only [map_zero, mul_zero, zero_add]
      rw [mul_eq_det_smul_socleV4 (CharTwo.two_eq_zero : (2 : F2) = 0) hb0 (augV4_pi0_sVec _ 0),
        mul_eq_det_smul_socleV4 (CharTwo.two_eq_zero : (2 : F2) = 0) hc0 (augV4_pi0_sVec _ k),
        coordV4_pi0_sVec, coordV4_pi0_sVec, det2_self (CharTwo.two_eq_zero : (2 : F2) = 0),
        det2_self (CharTwo.two_eq_zero : (2 : F2) = 0), zero_smul, add_zero]
    · simp only [map_zero, mul_zero, zero_add]
      rw [mul_eq_det_smul_socleV4 (CharTwo.two_eq_zero : (2 : GF4) = 0) hb1 (augV4_pi1_sVec _ 0),
        mul_eq_det_smul_socleV4 (CharTwo.two_eq_zero : (2 : GF4) = 0) hc1 (augV4_pi1_sVec _ k),
        hb1_eq, hc1_eq, coordV4_single_dir_f4, coordV4_single_dir_f4,
        coordV4_pi1_sVec, coordV4_pi1_sVec, omegaPow_zero, ← add_smul]
      have hd1 : det2 (α * f2ToF4 vb.1, α * f2ToF4 vb.2)
          (f2ToF4 (coordV4 (pi0 (toAlg b))).1 * 1, f2ToF4 (coordV4 (pi0 (toAlg b))).2 * 1) = α := by
        have h1 := det2_f4_of_v4 hvb hcb0 hvbeq
        dsimp only [det2] at h1 ⊢
        grind
      have hd2 : det2 (α' * f2ToF4 vc.1, α' * f2ToF4 vc.2)
          (f2ToF4 (coordV4 (pi0 (toAlg c))).1 * omegaPow k,
           f2ToF4 (coordV4 (pi0 (toAlg c))).2 * omegaPow k) = α' * omegaPow k := by
        have h1 := det2_f4_of_v4 hvc hcc0 hvceq
        dsimp only [det2] at h1 ⊢
        grind
      rw [hd1, hd2, hk, zero_smul]
    · -- On im H_Z^T(F2[V4]), det2(coord b0, coord c0) ≠ 0 and z0 = 0 forces aug u = aug w = 0!
      obtain ⟨u, v, w, h0, h1, h2⟩ := mem_im_hZ_pi0_of_mem_C_Z hmem
      simp only [map_zero] at h0
      have hdet_bc : det2 (coordV4 (pi0 (toAlg c))) (coordV4 (pi0 (toAlg b))) ≠ 0 :=
        (det2_f2_ne_zero_iff hcc0 hcb0).2 (Ne.symm hbc_eq)
      obtain ⟨l, hl1, _⟩ := coordV4_of_im_hZ_v4_zero_two (CharTwo.two_eq_zero : (2 : F2) = 0) hmul2
        hc0 hb0 ha0 hdet_bc ⟨u, w, v, h2, h1.trans (add_comm _ _), h0⟩
      rw [coordV4_pi0_sVec] at hl1
      rcases F2.eq_zero_or_eq_one l with rfl | rfl
      · simp only [zero_mul] at hl1; exact hcc0 hl1
      · simp only [one_mul] at hl1; exact hbc_eq hl1.symm
    · have h0 : hammingNorm (0 : V4Z3 → F2) = 0 := by simp [hammingNorm]
      have h1 := hammingNorm_sVec_le (coordV4 (pi0 (toAlg b))) 0
      have h2 := hammingNorm_sVec_le (coordV4 (pi0 (toAlg c))) k
      omega

/-- Theorem B1 (`e₀`-non-principal and `b₁, c₁ ∈ m₁` ⇒ `d_Z ≤ 4`): on `V₄ × ℤ₃`, whenever the
`𝔽₂[V₄]` projection is non-principal and `augHom (pi1 b) = augHom (pi1 c) = 0` (with `pi1 a`
arbitrary), `(groupCode a b c).zDistance ≤ 4`. -/
theorem zDistance_le_four_of_not_isPrincipalTriple_pi0_of_aug_pi1_bc {a b c : V4Z3 → F2}
    (hnotP0 : ¬ IsPrincipalTriple (pi0 (toAlg a)) (pi0 (toAlg b)) (pi0 (toAlg c)))
    (hb1 : augHom (pi1 (toAlg b)) = 0) (hc1 : augHom (pi1 (toAlg c)) = 0) :
    (groupCode a b c).zDistance ≤ 4 := by
  have hunit2 : ∀ r : AddMonoidAlgebra F2 V4, augHom r ≠ 0 → ∃ ri, r * ri = 1 :=
    fun r hr => ⟨r, mul_inv_v4_f2 hr⟩
  have hinv2 : ∀ c : F2, c ≠ 0 → ∃ d : F2, c * d = 1 := fun c hc =>
    ⟨1, by rw [(F2.eq_zero_or_eq_one c).resolve_left hc, mul_one]⟩
  have hmul2 : ∀ x y : F2, x * y = 0 → x = 0 ∨ y = 0 := fun x y h => by
    rcases F2.eq_zero_or_eq_one x with rfl | rfl
    · exact Or.inl rfl
    · rw [one_mul] at h; exact Or.inr h
  obtain ⟨ha0, hb0, hc0, hdet0⟩ :=
    augV4_zero_and_exists_det_ne_zero_of_not_isPrincipalTriple_v4
      (CharTwo.two_eq_zero : (2 : F2) = 0) hmul2 hinv2 hunit2 hnotP0
  -- Case 1: pi0 b = 0 or pi0 c = 0 ⇒ e0Vec (wt ≤ 3, augHom = 1 ⇒ Rule 1!).
  by_cases hb0z : pi0 (toAlg b) = 0
  · refine zDistance_le_of_witness_v4z3 (m := 4) (q0 := 0) (q1 := e0Vec) (q2 := 0)
      (by simp [hb0z]) (by simp [pi1_e0Vec]) (fun hmem => ?_) ?_
    · obtain ⟨u, v, w, h0, h1, h2⟩ := mem_im_hZ_pi0_of_mem_C_Z hmem
      have haug := augV4_eq_zero_of_im_hZ_v4 ha0 hb0 hc0 ⟨u, v, w, h0, h1, h2⟩
      rw [pi0_e0Vec, AddMonoidAlgebra.one_def, augHom_single] at haug
      exact one_ne_zero haug.2.1
    · have h0 : hammingNorm (0 : V4Z3 → F2) = 0 := by simp [hammingNorm]
      have he := hammingNorm_e0Vec_le; omega
  by_cases hc0z : pi0 (toAlg c) = 0
  · refine zDistance_le_of_witness_v4z3 (m := 4) (q0 := 0) (q1 := 0) (q2 := e0Vec)
      (by simp [hc0z]) (by simp [pi1_e0Vec]) (fun hmem => ?_) ?_
    · obtain ⟨u, v, w, h0, h1, h2⟩ := mem_im_hZ_pi0_of_mem_C_Z hmem
      have haug := augV4_eq_zero_of_im_hZ_v4 ha0 hb0 hc0 ⟨u, v, w, h0, h1, h2⟩
      rw [pi0_e0Vec, AddMonoidAlgebra.one_def, augHom_single] at haug
      exact one_ne_zero haug.2.2
    · have h0 : hammingNorm (0 : V4Z3 → F2) = 0 := by simp [hammingNorm]
      have he := hammingNorm_e0Vec_le; omega
  -- Helper: single-block witness on block 2 via Rule 3.
  have hsingle2 : coordV4 (pi0 (toAlg c)) ≠ (0, 0) →
      (∃ q : V4Z3 → F2, hammingNorm q ≤ 4 ∧ augHom (pi0 (toAlg q)) = 0 ∧
        coordV4 (pi0 (toAlg q)) = coordV4 (pi0 (toAlg c)) ∧
        pi1 (toAlg c) * pi1 (toAlg q) = 0) →
      (groupCode a b c).zDistance ≤ 4 := by
    intro hcc ⟨q, hwt, hq0a, hq0c, hq1⟩
    refine zDistance_le_of_witness_v4z3 (q0 := 0) (q1 := 0) (q2 := q) ?_ (by simp [hq1])
      (fun hmem => ?_) (by simpa [hammingNorm] using hwt)
    · simp only [map_zero, mul_zero, zero_add]
      rw [mul_eq_det_smul_socleV4 (CharTwo.two_eq_zero : (2 : F2) = 0) hc0 hq0a, hq0c,
        det2_self (CharTwo.two_eq_zero : (2 : F2) = 0),
        zero_smul]
    · obtain ⟨u, v, w, h0, h1, h2⟩ := mem_im_hZ_pi0_of_mem_C_Z hmem
      simp only [map_zero] at h0 h1
      exact not_im_hZ_v4_block_two_of_coord_eq (CharTwo.two_eq_zero : (2 : F2) =
        0) hmul2 ha0 hb0 hc0 hdet0
        hcc hq0c ⟨u, v, w, h0, h1, h2⟩
  -- Helper: single-block witness on block 1 via swap12 + Rule 3.
  have hsingle1 : coordV4 (pi0 (toAlg b)) ≠ (0, 0) →
      (∃ q : V4Z3 → F2, hammingNorm q ≤ 4 ∧ augHom (pi0 (toAlg q)) = 0 ∧
        coordV4 (pi0 (toAlg q)) = coordV4 (pi0 (toAlg b)) ∧
        pi1 (toAlg b) * pi1 (toAlg q) = 0) →
      (groupCode a b c).zDistance ≤ 4 := by
    intro hcb ⟨q, hwt, hq0a, hq0c, hq1⟩
    rw [← zDistance_groupCode_swap12]
    refine zDistance_le_of_witness_v4z3 (q0 := 0) (q1 := 0) (q2 := q) ?_ (by simp [hq1])
      (fun hmem => ?_) (by simpa [hammingNorm] using hwt)
    · simp only [map_zero, mul_zero, zero_add]
      rw [mul_eq_det_smul_socleV4 (CharTwo.two_eq_zero : (2 : F2) = 0) hb0 hq0a, hq0c,
        det2_self (CharTwo.two_eq_zero : (2 : F2) = 0),
        zero_smul]
    · obtain ⟨u, v, w, h0, h1, h2⟩ := mem_im_hZ_pi0_of_mem_C_Z hmem
      simp only [map_zero] at h0 h1
      have hdet0' : det2 (coordV4 (pi0 (toAlg a))) (coordV4 (pi0 (toAlg c))) ≠ 0 ∨
          det2 (coordV4 (pi0 (toAlg a))) (coordV4 (pi0 (toAlg b))) ≠ 0 ∨
          det2 (coordV4 (pi0 (toAlg c))) (coordV4 (pi0 (toAlg b))) ≠ 0 := by
        rcases hdet0 with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr (by rw [det2_comm]; exact h))
      exact not_im_hZ_v4_block_two_of_coord_eq (CharTwo.two_eq_zero : (2 : F2) =
        0) hmul2 ha0 hc0 hb0 hdet0'
        hcb hq0c ⟨u, v, w, h0, h1, h2⟩
  -- Case split on coordV4 (pi0 c) = 0 and coordV4 (pi0 b) = 0!
  by_cases hcc0 : coordV4 (pi0 (toAlg c)) = (0, 0)
  · have hdet_ab : det2 (coordV4 (pi0 (toAlg a))) (coordV4 (pi0 (toAlg b))) ≠ 0 := by
      rcases hdet0 with h | h | h
      · exact h
      · rw [hcc0, det2, mul_zero, mul_zero, add_zero] at h; exact absurd rfl h
      · rw [hcc0, det2, mul_zero, mul_zero, add_zero] at h; exact absurd rfl h
    have hcb0 : coordV4 (pi0 (toAlg b)) ≠ (0, 0) := fun h => by
      rw [h, det2, mul_zero, mul_zero, add_zero] at hdet_ab; exact hdet_ab rfl
    rcases m1_ann_or_single_dir hb1 with hall | ⟨vb, α, β, hvb, hα, hb1_eq⟩
    · exact hsingle1 hcb0 (hall _ hcb0)
    · by_cases hveq : vb = coordV4 (pi0 (toAlg b))
      · refine hsingle1 hcb0 ⟨sVec vb 0, (hammingNorm_sVec_le vb 0).trans (by omega),
          augV4_pi0_sVec vb 0, by rw [coordV4_pi0_sVec, hveq], ?_⟩
        rw [mul_eq_det_smul_socleV4 (CharTwo.two_eq_zero : (2 : GF4) =
          0) hb1 (augV4_pi1_sVec vb 0), hb1_eq,
          coordV4_single_dir_f4, coordV4_pi1_sVec, omegaPow_zero]
        have hd0 : det2 (α * f2ToF4 vb.1, α * f2ToF4 vb.2)
            (f2ToF4 vb.1 * 1, f2ToF4 vb.2 * 1) = 0 := by
          dsimp only [det2]; rw [mul_one, mul_one]
          grind [(CharTwo.two_eq_zero : (2 : GF4) = 0)]
        rw [hd0, zero_smul]
      · exact zDistance_le_four_c0_socle ha0 hb0 hc0 hc0z hcc0 hdet_ab hc1 hvb hα hveq hb1_eq
  by_cases hcb0 : coordV4 (pi0 (toAlg b)) = (0, 0)
  · rw [← zDistance_groupCode_swap12]
    have hdet_ac : det2 (coordV4 (pi0 (toAlg a))) (coordV4 (pi0 (toAlg c))) ≠ 0 := by
      rcases hdet0 with h | h | h
      · rw [hcb0, det2, mul_zero, mul_zero, add_zero] at h; exact absurd rfl h
      · exact h
      · rw [hcb0, det2, zero_mul, zero_mul, add_zero] at h; exact absurd rfl h
    rcases m1_ann_or_single_dir hc1 with hall | ⟨vc, α, β, hvc, hα, hc1_eq⟩
    · rw [zDistance_groupCode_swap12]; exact hsingle2 hcc0 (hall _ hcc0)
    · by_cases hveq : vc = coordV4 (pi0 (toAlg c))
      · rw [zDistance_groupCode_swap12]
        refine hsingle2 hcc0 ⟨sVec vc 0, (hammingNorm_sVec_le vc 0).trans (by omega),
          augV4_pi0_sVec vc 0, by rw [coordV4_pi0_sVec, hveq], ?_⟩
        rw [mul_eq_det_smul_socleV4 (CharTwo.two_eq_zero : (2 : GF4) =
          0) hc1 (augV4_pi1_sVec vc 0), hc1_eq,
          coordV4_single_dir_f4, coordV4_pi1_sVec, omegaPow_zero]
        have hd0 : det2 (α * f2ToF4 vc.1, α * f2ToF4 vc.2)
            (f2ToF4 vc.1 * 1, f2ToF4 vc.2 * 1) = 0 := by
          dsimp only [det2]; rw [mul_one, mul_one]
          grind [(CharTwo.two_eq_zero : (2 : GF4) = 0)]
        rw [hd0, zero_smul]
      · exact zDistance_le_four_c0_socle ha0 hc0 hb0 hb0z hcb0 hdet_ac hb1 hvc hα hveq hc1_eq
  -- Both coordV4 (pi0 b) ≠ (0, 0) and coordV4 (pi0 c) ≠ (0, 0)!
  rcases m1_ann_or_single_dir hb1 with hall | ⟨vb, α, β, hvb, hα, hb1_eq⟩
  · exact hsingle1 hcb0 (hall _ hcb0)
  rcases m1_ann_or_single_dir hc1 with hall | ⟨vc, α', β', hvc, hα', hc1_eq⟩
  · exact hsingle2 hcc0 (hall _ hcc0)
  by_cases hvbeq : vb = coordV4 (pi0 (toAlg b))
  · refine hsingle1 hcb0 ⟨sVec vb 0, (hammingNorm_sVec_le vb 0).trans (by omega),
      augV4_pi0_sVec vb 0, by rw [coordV4_pi0_sVec, hvbeq], ?_⟩
    rw [mul_eq_det_smul_socleV4 (CharTwo.two_eq_zero : (2 : GF4) = 0) hb1 (augV4_pi1_sVec vb 0),
      hb1_eq,
      coordV4_single_dir_f4, coordV4_pi1_sVec, omegaPow_zero]
    have hd0 : det2 (α * f2ToF4 vb.1, α * f2ToF4 vb.2)
        (f2ToF4 vb.1 * 1, f2ToF4 vb.2 * 1) = 0 := by
      dsimp only [det2]; rw [mul_one, mul_one]
      grind [(CharTwo.two_eq_zero : (2 : GF4) = 0)]
    rw [hd0, zero_smul]
  by_cases hvceq : vc = coordV4 (pi0 (toAlg c))
  · refine hsingle2 hcc0 ⟨sVec vc 0, (hammingNorm_sVec_le vc 0).trans (by omega),
      augV4_pi0_sVec vc 0, by rw [coordV4_pi0_sVec, hvceq], ?_⟩
    rw [mul_eq_det_smul_socleV4 (CharTwo.two_eq_zero : (2 : GF4) = 0) hc1 (augV4_pi1_sVec vc 0),
      hc1_eq,
      coordV4_single_dir_f4, coordV4_pi1_sVec, omegaPow_zero]
    have hd0 : det2 (α' * f2ToF4 vc.1, α' * f2ToF4 vc.2)
        (f2ToF4 vc.1 * 1, f2ToF4 vc.2 * 1) = 0 := by
      dsimp only [det2]; rw [mul_one, mul_one]
      grind [(CharTwo.two_eq_zero : (2 : GF4) = 0)]
    rw [hd0, zero_smul]
  exact zDistance_le_four_of_both_single_dir hmul2 ha0 hb0 hc0 hb1 hc1 hcb0 hcc0
    hvb hvc hα hα' hvbeq hvceq hb1_eq hc1_eq

end TheoremB1

end Tricycle
