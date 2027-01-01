/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.GroupAlgebra.Tricycle.CharTwo.Field

/-!
# Tricycle codes on `ℤ₂ × ℤ₂`

`d_Z ≤ 2` for non-principal triples, hence `d_Z ≤ d_X` for abelian groups of order at most
seven.
-/

open Finset Matrix Module
open scoped Kronecker

namespace Tricycle

/-! ### Part 3: `d_Z ≤ d_X` on `ℤ₂ × ℤ₂` and groups of order `≤ 7` -/

section KleinFourAndSmallGroups

private noncomputable def sV4 : AddMonoidAlgebra F2 V4 := toAlg (fun _ : V4 => (1 : F2))

private theorem sV4_eq : sV4 = v4Alg (1, 1, 1, 1) :=
  (v4Alg_coeffs sV4).symm.trans (by simp [sV4])

private theorem v4_rev_eq (v : V4 → F2) : rev v = v := by
  funext g
  rw [rev_apply, neg_eq_of_add_eq_zero_left (v4_add_self g)]

private theorem v4_sq_eq (r : AddMonoidAlgebra F2 V4) :
    r * r = AddMonoidAlgebra.single (0 : V4) (augHom r) := by
  have h := toAlg_pow_two_pow_of_twoGroup (e := 1)
    (fun g => by rw [pow_one, two_nsmul]; exact v4_add_self g) (toAlg.symm r)
  simp only [pow_one, LinearEquiv.apply_symm_apply] at h
  rw [← sq r, h, augHom_apply]
  rfl

private theorem v4_isUnit_of_aug_eq_one {r : AddMonoidAlgebra F2 V4} (h : augHom r = 1) :
    IsUnit r :=
  isUnit_iff_exists_inv.2 ⟨r, by rw [v4_sq_eq, h]; exact AddMonoidAlgebra.one_def.symm⟩

private theorem v4_mul_sV4 (r : AddMonoidAlgebra F2 V4) :
    sV4 * r = if augHom r = 0 then 0 else sV4 := by
  obtain ⟨x, rfl⟩ := exists_v4Alg_eq r
  have key : ∀ x : F2 × F2 × F2 × F2, v4Conv (1, 1, 1, 1) x =
      if x.1 + x.2.1 + x.2.2.1 + x.2.2.2 = 0 then 0 else (1, 1, 1, 1) := by decide
  rw [sV4_eq, v4Alg_mul, augHom_v4Alg, key]
  split_ifs <;> simp [v4Alg_zero]

private theorem v4_aug_zero_mul_mem {r t : AddMonoidAlgebra F2 V4}
    (hr : augHom r = 0) (ht : augHom t = 0) :
    r * t = 0 ∨ r * t = sV4 := by
  obtain ⟨x, rfl⟩ := exists_v4Alg_eq r
  obtain ⟨y, rfl⟩ := exists_v4Alg_eq t
  have key : ∀ x y : F2 × F2 × F2 × F2,
      x.1 + x.2.1 + x.2.2.1 + x.2.2.2 = 0 ∧ y.1 + y.2.1 + y.2.2.1 + y.2.2.2 = 0 →
        v4Conv x y = 0 ∨ v4Conv x y = (1, 1, 1, 1) := by decide
  rw [augHom_v4Alg] at hr ht
  rw [v4Alg_mul, sV4_eq]
  exact (key x y ⟨hr, ht⟩).imp (fun h => by rw [h, v4Alg_zero]) (congrArg v4Alg)

private theorem v4_hammingNorm_eq_two {v : V4 → F2}
    (haug : augHom (toAlg v) = 0) (h0 : toAlg v ≠ 0) (hs : toAlg v ≠ sV4) :
    hammingNorm v = 2 := by
  have key : ∀ v : V4 → F2, ∑ g, v g = 0 ∧ v ≠ 0 ∧ v ≠ (fun _ => 1) → hammingNorm v = 2 := by
    decide
  refine key v ⟨by simpa [augHom_apply] using haug, fun h => h0 (by rw [h, map_zero]),
    fun h => hs (by rw [h, sV4])⟩

private theorem v4_dvd_of_mul_eq_zero {a b : AddMonoidAlgebra F2 V4}
    (haug_a : augHom a = 0) (haug_b : augHom b = 0) (ha0 : a ≠ 0) (has : a ≠ sV4)
    (hab : a * b = 0) : ∃ q, b = a * q := by
  obtain ⟨x, rfl⟩ := exists_v4Alg_eq a
  obtain ⟨y, rfl⟩ := exists_v4Alg_eq b
  have key : ∀ x : F2 × F2 × F2 × F2,
      x.1 + x.2.1 + x.2.2.1 + x.2.2.2 = 0 ∧ x ≠ 0 ∧ x ≠ (1, 1, 1, 1) →
        ∀ y : F2 × F2 × F2 × F2, y.1 + y.2.1 + y.2.2.1 + y.2.2.2 = 0 ∧ v4Conv x y = 0 →
          y ∈ Finset.univ.image (v4Conv x) := by decide
  rw [augHom_v4Alg] at haug_a haug_b
  rw [v4Alg_mul, ← v4Alg_zero] at hab
  obtain ⟨q, -, hq⟩ := Finset.mem_image.1 (key x
    ⟨haug_a, fun h => ha0 (by rw [h, v4Alg_zero]), fun h => has (by rw [h, sV4_eq])⟩
    y ⟨haug_b, v4Alg_injective hab⟩)
  exact ⟨v4Alg q, by rw [v4Alg_mul, hq]⟩

private theorem v4_not_isPrincipalTriple_exists_mul_ne {a b c : V4 → F2}
    (hnotP : ¬ IsPrincipalTriple (toAlg a) (toAlg b) (toAlg c)) :
    augHom (toAlg a) = 0 ∧ augHom (toAlg b) = 0 ∧ augHom (toAlg c) = 0 ∧
      (toAlg a * toAlg b ≠ 0 ∨ toAlg b * toAlg c ≠ 0 ∨ toAlg c * toAlg a ≠ 0) := by
  let ta := toAlg a
  let tb := toAlg b
  let tc := toAlg c
  have hauga : augHom ta = 0 := by
    by_contra h
    have h1 : augHom ta = 1 := (f2_eq_zero_or_one (augHom ta)).resolve_left h
    obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.1 (v4_isUnit_of_aug_eq_one h1)
    exact hnotP ⟨1, ta, tb, tc, u, 0, 0, by ring, by ring, by ring, by simpa using hu⟩
  have haugb : augHom tb = 0 := by
    by_contra h
    have h1 : augHom tb = 1 := (f2_eq_zero_or_one (augHom tb)).resolve_left h
    obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.1 (v4_isUnit_of_aug_eq_one h1)
    exact hnotP ⟨1, ta, tb, tc, 0, u, 0, by ring, by ring, by ring, by simpa using hu⟩
  have haugc : augHom tc = 0 := by
    by_contra h
    have h1 : augHom tc = 1 := (f2_eq_zero_or_one (augHom tc)).resolve_left h
    obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.1 (v4_isUnit_of_aug_eq_one h1)
    exact hnotP ⟨1, ta, tb, tc, 0, 0, u, by ring, by ring, by ring, by simpa using hu⟩
  have hnot_all_m2 : ¬ ((ta = 0 ∨ ta = sV4) ∧ (tb = 0 ∨ tb = sV4) ∧ (tc = 0 ∨ tc = sV4)) := by
    rintro ⟨ha', hb', hc'⟩
    have hgen : ∀ r : AddMonoidAlgebra F2 V4, (r = 0 ∨ r = sV4) → ∃ q, r = sV4 * q := by
      rintro r (rfl | rfl)
      · exact ⟨0, by ring⟩
      · exact ⟨1, by ring⟩
    obtain ⟨qa, hqa⟩ := hgen ta ha'
    obtain ⟨qb, hqb⟩ := hgen tb hb'
    obtain ⟨qc, hqc⟩ := hgen tc hc'
    rcases ha' with ha0 | has
    · rcases hb' with hb0 | hbs
      · rcases hc' with hc0 | hcs
        · exact hnotP ⟨0, 0, 0, 0, 0, 0, 0, by change ta = 0 * 0; rw [ha0]; ring,
            by change tb = 0 * 0; rw [hb0]; ring, by change tc = 0 * 0; rw [hc0]; ring, by ring⟩
        · exact hnotP ⟨sV4, qa, qb, qc, 0, 0, 1, hqa, hqb, hqc, by
            change ta * 0 + tb * 0 + tc * 1 = sV4; rw [hcs]; ring⟩
      · exact hnotP ⟨sV4, qa, qb, qc, 0, 1, 0, hqa, hqb, hqc, by
          change ta * 0 + tb * 1 + tc * 0 = sV4; rw [hbs]; ring⟩
    · exact hnotP ⟨sV4, qa, qb, qc, 1, 0, 0, hqa, hqb, hqc, by
        change ta * 1 + tb * 0 + tc * 0 = sV4; rw [has]; ring⟩
  refine ⟨hauga, haugb, haugc, ?_⟩
  by_contra hnone
  push Not at hnone
  obtain ⟨hab0, hbc0, hca0⟩ := hnone
  by_cases ha_m2 : ta = 0 ∨ ta = sV4
  · by_cases hb_m2 : tb = 0 ∨ tb = sV4
    · by_cases hc_m2 : tc = 0 ∨ tc = sV4
      · exact hnot_all_m2 ⟨ha_m2, hb_m2, hc_m2⟩
      · push Not at hc_m2
        obtain ⟨qa, hqa⟩ := v4_dvd_of_mul_eq_zero haugc hauga hc_m2.1 hc_m2.2 hca0
        obtain ⟨qb, hqb⟩ :=
          v4_dvd_of_mul_eq_zero haugc haugb hc_m2.1 hc_m2.2 (mul_comm tb tc ▸ hbc0)
        exact hnotP ⟨tc, qa, qb, 1, 0, 0, 1, hqa, hqb, by ring, by ring⟩
    · push Not at hb_m2
      obtain ⟨qa, hqa⟩ := v4_dvd_of_mul_eq_zero haugb hauga hb_m2.1 hb_m2.2 (mul_comm ta tb ▸ hab0)
      obtain ⟨qc, hqc⟩ := v4_dvd_of_mul_eq_zero haugb haugc hb_m2.1 hb_m2.2 hbc0
      exact hnotP ⟨tb, qa, 1, qc, 0, 1, 0, hqa, by ring, hqc, by ring⟩
  · push Not at ha_m2
    obtain ⟨qb, hqb⟩ := v4_dvd_of_mul_eq_zero hauga haugb ha_m2.1 ha_m2.2 hab0
    obtain ⟨qc, hqc⟩ := v4_dvd_of_mul_eq_zero hauga haugc ha_m2.1 ha_m2.2 (mul_comm tc ta ▸ hca0)
    exact hnotP ⟨ta, 1, qb, qc, 1, 0, 0, by ring, hqb, hqc, by ring⟩

private theorem v4_zDistance_le_two_of_mul_ne {a b c : V4 → F2}
    (hauga : augHom (toAlg a) = 0) (haugb : augHom (toAlg b) = 0)
    (haugc : augHom (toAlg c) = 0) (hab : toAlg a * toAlg b ≠ 0) :
    (groupCode a b c).zDistance ≤ 2 := by
  have habs : toAlg a * toAlg b = sV4 := (v4_aug_zero_mul_mem hauga haugb).resolve_left hab
  have ha0 : toAlg a ≠ 0 := fun h => hab (by rw [h, zero_mul])
  have has : toAlg a ≠ sV4 := fun h => hab (by rw [h, v4_mul_sV4, ite_eq_left haugb])
  have ha_sq : toAlg a * toAlg a = 0 := by
    rw [v4_sq_eq, hauga, AddMonoidAlgebra.single_zero]
  have hb_sq : toAlg b * toAlg b = 0 := by
    rw [v4_sq_eq, haugb, AddMonoidAlgebra.single_zero]
  have haug_of : ∀ u : AddMonoidAlgebra F2 V4, sV4 * u = 0 → augHom u = 0 := fun u hu => by
    by_contra hne
    rw [v4_mul_sV4, ite_eq_right hne, sV4_eq, ← v4Alg_zero] at hu
    exact absurd (v4Alg_injective hu) (by decide)
  have hz_not : ofBlks (rev a) 0 0 ∉ (groupCode a b c).C_Z := by
    intro hmem
    obtain ⟨u, v, w, h0, h1, h2⟩ :=
      (ofBlks_rev_mem_C_Z a b c (q₁ := 0) (q₂ := 0)).1 (by simpa using hmem)
    rw [map_zero] at h1 h2
    have hu : augHom u = 0 := haug_of u (by
      calc sV4 * u = toAlg b * (toAlg a * u + toAlg b * v) := by
            rw [← habs, mul_add, ← mul_assoc (toAlg b) (toAlg b), hb_sq]; ring
        _ = 0 := by rw [← h2, mul_zero])
    have hv : augHom v = 0 := haug_of v (by
      calc sV4 * v = toAlg a * (toAlg a * u + toAlg b * v) := by
            rw [← habs, mul_add (toAlg a), ← mul_assoc (toAlg a) (toAlg a), ha_sq]; ring
        _ = 0 := by rw [← h2, mul_zero])
    have hbcv : toAlg b * toAlg c * v = 0 := by
      rcases v4_aug_zero_mul_mem haugb haugc with h | h <;> rw [h]
      · rw [zero_mul]
      · rw [v4_mul_sV4, ite_eq_left hv]
    have hw : augHom w = 0 := haug_of w (by
      calc sV4 * w = toAlg b * (toAlg c * v + toAlg a * w) + toAlg b * toAlg c * v := by
            have htwo : toAlg b * toAlg c * v + toAlg b * toAlg c * v = 0 :=
              add_self_addMonoidAlgebra _
            rw [← habs]
            linear_combination -htwo
        _ = 0 := by rw [← h1, hbcv, mul_zero, add_zero])
    have hmem2 : toAlg c * u + toAlg b * w = 0 ∨ toAlg c * u + toAlg b * w = sV4 := by
      rcases v4_aug_zero_mul_mem haugc hu with h | h <;>
        rcases v4_aug_zero_mul_mem haugb hw with h' | h' <;>
          simp [h, h', add_self_addMonoidAlgebra]
    rw [← h0] at hmem2
    exact hmem2.elim ha0 has
  refine (CSSCode.zDistance_le (ofBlks_mem_C_X_dual_zero a b c ha_sq) hz_not).trans ?_
  rw [hammingNorm_ofBlks, hammingNorm_rev, hammingNorm_zero, v4_hammingNorm_eq_two hauga ha0 has]
  rfl

/-- `d_Z ≤ 2` for every non-principal tricycle code on `G = ℤ₂ × ℤ₂`:
even though Menon et al.'s distributivity lemma and the direct `zOfX` map both fail on `ℤ₂ × ℤ₂`,
every non-principal triple `(a, b, c)` over `𝔽₂[ℤ₂ × ℤ₂]` admits an explicit weight-`2`
`Z`-logical (`ofBlks a 0 0`, `ofBlks 0 b 0`, or `ofBlks 0 0 c`). -/
theorem zDistance_le_two_of_not_isPrincipalTriple_v4 {a b c : V4 → F2}
    (hnotP : ¬ IsPrincipalTriple (toAlg a) (toAlg b) (toAlg c)) :
    (groupCode a b c).zDistance ≤ 2 := by
  obtain ⟨hauga, haugb, haugc, h | h | h⟩ := v4_not_isPrincipalTriple_exists_mul_ne hnotP
  · exact v4_zDistance_le_two_of_mul_ne hauga haugb haugc h
  · rw [← zDistance_groupCode_swap01 a b c, ← zDistance_groupCode_swap12 b a c]
    exact v4_zDistance_le_two_of_mul_ne haugb haugc hauga h
  · rw [← zDistance_groupCode_swap12 a b c, ← zDistance_groupCode_swap01 a c b]
    exact v4_zDistance_le_two_of_mul_ne haugc hauga haugb h

/-- Menon et al. Theorem `thm::dzdx` (`d_Z ≤ d_X`) on `G = ℤ₂ × ℤ₂`
(arXiv:2508.10714v2): holds for every triple `(a, b, c : ZMod 2 × ZMod 2 → F2)`, bypassing both
the false distributivity lemma and the failing direct `zOfX` map. -/
theorem zDistance_le_xDistance_v4 (a b c : ZMod 2 × ZMod 2 → F2) :
    (groupCode a b c).zDistance ≤ (groupCode a b c).xDistance := by
  by_cases hP : IsPrincipalTriple (toAlg a) (toAlg b) (toAlg c)
  · exact zDistance_le_xDistance_of_isPrincipalTriple hP
  · exact (zDistance_le_two_of_not_isPrincipalTriple_v4 hP).trans
      (two_le_xDistance_of_not_isPrincipalTriple hP)

/-- On `G = ℤ₂ × ℤ₂`, the overall code distance of every tricycle code equals `d_Z`. -/
theorem distance_toStabCode_eq_zDistance_v4 (a b c : ZMod 2 × ZMod 2 → F2) :
    (groupCode a b c).toStabCode.distance = (groupCode a b c).zDistance := by
  rw [CSSCode.distance_toStabCode, min_eq_right (zDistance_le_xDistance_v4 a b c)]

/-- Transfer `d_Z ≤ d_X` across an additive group isomorphism `e : H ≃+ G`. -/
theorem zDistance_le_xDistance_of_addEquiv {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H] (e : H ≃+ G) (a b c : G → F2)
    (hH : (groupCode (a ∘ e) (b ∘ e) (c ∘ e)).zDistance ≤
      (groupCode (a ∘ e) (b ∘ e) (c ∘ e)).xDistance) :
    (groupCode a b c).zDistance ≤ (groupCode a b c).xDistance := by
  rwa [zDistance_groupCode_comp_addEquiv, xDistance_groupCode_comp_addEquiv] at hH

/-- Menon et al. Theorem `thm::dzdx` (`d_Z ≤ d_X`) for every finite abelian group
`G` of order at most `7` (`ℤ₁, ℤ₂, ℤ₃, ℤ₄, ℤ₂ × ℤ₂, ℤ₅, ℤ₆, ℤ₇`): holds for every triple
`(a, b, c : G → F2)` with no cyclic or odd-order hypothesis. -/
theorem zDistance_le_xDistance_of_card_le_seven {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (hcard : Fintype.card G ≤ 7) (a b c : G → F2) :
    (groupCode a b c).zDistance ≤ (groupCode a b c).xDistance := by
  by_cases h2 : Fintype.card {g : G // g + g = 0} ≤ 2
  · exact zDistance_le_xDistance_of_twoTorsion_le_two h2 a b c
  · have hgt : 2 < Fintype.card {g : G // g + g = 0} := by omega
    let T : AddSubgroup G :=
      { carrier := {g | g + g = 0}
        zero_mem' := add_zero 0
        add_mem' := fun {x y} hx hy => by
          change (x + y) + (x + y) = 0
          grind
        neg_mem' := fun {x} hx => by
          change (-x) + (-x) = 0
          calc
            (-x) + (-x) = -(x + x) := by abel
            _ = 0 := by rw [hx, neg_zero] }
    let sm : F2 → T → T := fun k x => if k = 0 then 0 else x
    let : Module F2 T :=
      { smul := sm
        one_smul := fun x => by change sm 1 x = x; simp [sm]
        mul_smul := fun r s x => by
          change sm (r * s) x = sm r (sm s x)
          rcases f2_eq_zero_or_one r with rfl | rfl <;> rcases f2_eq_zero_or_one s with rfl | rfl
            <;> simp [sm]
        smul_zero := fun r => by
          change sm r 0 = 0
          rcases f2_eq_zero_or_one r with rfl | rfl <;> simp [sm]
        smul_add := fun r x y => by
          change sm r (x + y) = sm r x + sm r y
          rcases f2_eq_zero_or_one r with rfl | rfl <;> simp [sm]
        add_smul := fun r s x => by
          change sm (r + s) x = sm r x + sm s x
          rcases f2_eq_zero_or_one r with rfl | rfl <;> rcases f2_eq_zero_or_one s with rfl | rfl
          · simp [sm]
          · simp [sm]
          · simp [sm]
          · simp only [F2.add_self, sm, ↓reduceIte, one_ne_zero]
            exact Subtype.ext x.property.symm
        zero_smul := fun x => by change sm 0 x = 0; simp [sm] }
    have hcardT_pow : Fintype.card T = 2 ^ Module.finrank F2 T := by
      have eB := (Module.finBasis F2 T).equivFun
      rw [Fintype.card_congr eB.toEquiv, Fintype.card_fun, Fintype.card_fin,
        show Fintype.card F2 = 2 by decide]
    have hdvd : Fintype.card T ∣ Fintype.card G :=
      ⟨T.index, by
        rw [mul_comm, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
        exact T.index_mul_card.symm⟩
    have hcardT_le : Fintype.card T ≤ 7 :=
      (Nat.le_of_dvd Fintype.card_pos hdvd).trans hcard
    have hcardT_eq : Fintype.card T = Fintype.card {g : G // g + g = 0} := rfl
    have hdim2 : Module.finrank F2 T = 2 := by
      have h1 : 2 < 2 ^ Module.finrank F2 T := by omega
      have h2' : 2 ^ Module.finrank F2 T ≤ 7 := by omega
      have hlt3 : Module.finrank F2 T < 3 := by
        by_contra hge
        have : 8 ≤ 2 ^ Module.finrank F2 T := by
          calc
            8 = 2 ^ 3 := by norm_num
            _ ≤ 2 ^ Module.finrank F2 T := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hgt1 : 1 < Module.finrank F2 T := by
        by_contra hle1
        have : 2 ^ Module.finrank F2 T ≤ 2 := by
          calc
            2 ^ Module.finrank F2 T ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) (by omega)
            _ = 2 := by norm_num
        omega
      omega
    have hcardT4 : Fintype.card T = 4 := by rw [hcardT_pow, hdim2]; norm_num
    have hcardG4 : Fintype.card G = 4 := by
      obtain ⟨k, hk⟩ := hdvd
      rw [hcardT4] at hk
      have hkpos : 0 < k := by
        have := Fintype.card_pos (α := G)
        omega
      omega
    have hallT : ∀ g : G, g ∈ T := fun g => by
      have him : (Finset.univ.image (Subtype.val : T → G)) = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ,
          hcardT4, hcardG4]
      have hmem : g ∈ Finset.univ.image (Subtype.val : T → G) := by rw [him]; simp
      obtain ⟨⟨x, hx⟩, _, rfl⟩ := Finset.mem_image.1 hmem
      exact hx
    let eTG : T ≃+ G :=
      { toFun := Subtype.val
        invFun := fun g => ⟨g, hallT g⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl }
    let bT := Module.finBasisOfFinrankEq F2 T hdim2
    let eFin2 : (Fin 2 → F2) ≃+ T := bT.equivFun.symm.toAddEquiv
    let eV4Fin : V4 ≃+ (Fin 2 → F2) :=
      { toFun := fun p i => if i = 0 then p.1 else p.2
        invFun := fun f => (f 0, f 1)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun f => funext fun i => by fin_cases i <;> rfl
        map_add' := fun p q => funext fun i => by fin_cases i <;> rfl }
    let e : V4 ≃+ G := (eV4Fin.trans eFin2).trans eTG
    exact zDistance_le_xDistance_of_addEquiv e a b c
      (zDistance_le_xDistance_v4 (a ∘ e) (b ∘ e) (c ∘ e))

/-- For every finite abelian group `G` of order at most `7`, the overall distance of every
tricycle code on `G` equals `d_Z`. -/
theorem distance_toStabCode_eq_zDistance_of_card_le_seven {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (hcard : Fintype.card G ≤ 7) (a b c : G → F2) :
    (groupCode a b c).toStabCode.distance = (groupCode a b c).zDistance := by
  rw [CSSCode.distance_toStabCode,
    min_eq_right (zDistance_le_xDistance_of_card_le_seven hcard a b c)]

end KleinFourAndSmallGroups

end Tricycle
