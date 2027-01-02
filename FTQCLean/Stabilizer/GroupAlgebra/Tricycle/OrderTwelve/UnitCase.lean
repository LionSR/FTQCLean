/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.GroupAlgebra.Tricycle.OrderTwelve.LowWeight

/-!
# Tricycle codes on `V₄ × ℤ₃`: two unit components

`d_Z ≤ d_X` if the `𝔽₂[V₄]` projection is non-principal and two `𝔽₄[V₄]` components are units.
-/

open Finset Matrix

namespace Tricycle

/-! ### Part 6: Theorem B2 (`e₀`-non-principal, `a₁, b₁` units ⇒ `d_Z ≤ d_X`) and `V₄ × ℤ₃` -/

section TheoremB2

private def tShift (k : ZMod 3) (f : V4Z3 → F2) : V4Z3 → F2 :=
  fun p => f (p.1, p.2 - k)

private theorem hammingNorm_tShift (k : ZMod 3) (f : V4Z3 → F2) :
    hammingNorm (tShift k f) = hammingNorm f := by
  rw [hammingNorm, hammingNorm]
  refine Finset.card_bij (fun p _ => (p.1, p.2 - k)) ?_ ?_ ?_
  · intro p hp; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hp).2⟩
  · intro p1 _ p2 _ h
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    exact Prod.ext h1 (sub_left_inj.1 h2)
  · intro q hq
    refine ⟨(q.1, q.2 + k), ?_, ?_⟩
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      change f (q.1, q.2 + k - k) ≠ 0
      rw [add_sub_cancel_right]
      exact (Finset.mem_filter.1 hq).2
    · exact Prod.ext rfl (add_sub_cancel_right q.2 k)

private theorem pi0_tShift (k : ZMod 3) (f : V4Z3 → F2) :
    pi0 (toAlg (tShift k f)) = pi0 (toAlg f) := by
  ext v
  rw [coeff_pi0_toAlg, coeff_pi0_toAlg]
  dsimp only [tShift]
  rcases ZMod.eq_zero_or_one_or_two k with rfl | rfl | rfl
  · simp only [sub_zero]
  · rw [show (0 : ZMod 3) - 1 = 2 by decide, show (1 : ZMod 3) - 1 = 0 by decide,
      show (2 : ZMod 3) - 1 = 1 by decide]; abel
  · rw [show (0 : ZMod 3) - 2 = 1 by decide, show (1 : ZMod 3) - 2 = 2 by decide,
      show (2 : ZMod 3) - 2 = 0 by decide]; abel

private theorem pi1_tShift (k : ZMod 3) (f : V4Z3 → F2) :
    pi1 (toAlg (tShift k f)) = omegaPow k • pi1 (toAlg f) := by
  have key : ∀ (k : ZMod 3) (g : ZMod 3 → F2),
      f2ToF4 (g (0 - k)) + f2ToF4 (g (1 - k)) * GF4.ω + f2ToF4 (g (2 - k)) * GF4.ω ^ 2 =
        omegaPow k * (f2ToF4 (g 0) + f2ToF4 (g 1) * GF4.ω + f2ToF4 (g 2) * GF4.ω ^ 2) := by decide
  ext1
  refine Finsupp.ext fun v => ?_
  rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, coeff_pi1_toAlg,
    coeff_pi1_toAlg]
  exact key k fun t => f (v, t)

private theorem three_dvd_hammingNorm_of_pi1_eq_zero {f : V4Z3 → F2}
    (h : pi1 (toAlg f) = 0) : 3 ∣ hammingNorm f := by
  have hfib : ∀ v : V4, f (v, 0) = f (v, 1) ∧ f (v, 1) = f (v, 2) := fun v => by
    have hv := congrArg (fun x => x.coeff v) h
    rw [coeff_pi1_toAlg, AddMonoidAlgebra.coeff_zero] at hv
    have haux : ∀ a0 a1 a2 : F2,
        f2ToF4 a0 + f2ToF4 a1 * GF4.ω + f2ToF4 a2 * (GF4.ω ^ 2) = 0 → a0 = a1 ∧ a1 = a2 := by
      decide
    exact haux _ _ _ hv
  have hcard : hammingNorm f = ∑ v : V4, (if f (v, 0) = 0 then 0 else 3) := by
    rw [hammingNorm, Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [ZMod.sum_univ_three]
    obtain ⟨h01, h12⟩ := hfib v
    rw [← h12, ← h01]
    rcases F2.eq_zero_or_eq_one (f (v, 0)) with hf | hf <;> simp [hf]
  rw [hcard]
  refine ⟨∑ v : V4, (if f (v, 0) = 0 then 0 else 1), ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => by split_ifs <;> omega

private theorem augAlg_eq_augV4_pi0 (f : V4Z3 → F2) :
    augAlg (toAlg f) = augHom (pi0 (toAlg f)) := by
  rw [augAlg, augHom_v4]
  simp_rw [coeff_toAlg, coeff_pi0_toAlg]
  rw [Fintype.sum_prod_type, sum_v4]
  simp_rw [ZMod.sum_univ_three]

private theorem odd_hammingNorm_iff_augV4_pi0 (f : V4Z3 → F2) :
    Odd (hammingNorm f) ↔ augHom (pi0 (toAlg f)) = 1 := by
  rw [← sum_eq_one_iff_odd_hammingNorm, ← augAlg_eq_augV4_pi0]
  dsimp only [augAlg]; simp_rw [coeff_toAlg]

private theorem eq_ptVec_add_ptVec_of_hammingNorm_two {f : V4Z3 → F2}
    (h2 : hammingNorm f = 2) :
    ∃ p1 p2 : V4Z3, p1 ≠ p2 ∧ f = ptVec p1.1 p1.2 + ptVec p2.1 p2.2 := by
  rw [hammingNorm, Finset.card_eq_two] at h2
  obtain ⟨p1, p2, hne, hset⟩ := h2
  refine ⟨p1, p2, hne, ?_⟩
  ext p
  simp only [Pi.add_apply, ptVec]
  have hmem : p ∈ (Finset.univ.filter fun q : V4Z3 => f q ≠ 0) ↔ p = p1 ∨ p = p2 := by
    rw [hset, Finset.mem_insert, Finset.mem_singleton]
  rw [Finset.mem_filter] at hmem
  by_cases hp1 : p = p1
  · subst hp1
    have hf1 : f p = 1 := (F2.eq_zero_or_eq_one (f p)).resolve_left (hmem.2 (Or.inl rfl)).2
    simp only [hf1, ↓reduceIte, hne, add_zero]
  · by_cases hp2 : p = p2
    · subst hp2
      have hf2 : f p = 1 := (F2.eq_zero_or_eq_one (f p)).resolve_left (hmem.2 (Or.inr rfl)).2
      simp only [hf2, hp1, ↓reduceIte, zero_add]
    · have hf0 : f p = 0 := by
        by_contra hnz
        rcases hmem.1 ⟨Finset.mem_univ _, hnz⟩ with h | h
        · exact hp1 h
        · exact hp2 h
      simp only [hf0, hp1, hp2, ↓reduceIte, add_zero]

private theorem coordV4_single_add_single_v4 {K : Type*} [CommRing K] (h2 : (2 : K) = 0)
    (v1 v2 : V4) (c : K) :
    coordV4 (AddMonoidAlgebra.single v1 c + AddMonoidAlgebra.single v2 c) =
      (if (v1 + v2).1 = 0 then 0 else c, if (v1 + v2).2 = 0 then 0 else c) := by
  rw [coordV4_add]
  rcases v4_cases v1 with rfl | rfl | rfl | rfl <;>
  rcases v4_cases v2 with rfl | rfl | rfl | rfl <;>
    simp only [coordV4_single_00, coordV4_single_10, coordV4_single_01, coordV4_single_11,
      add_zero, zero_add, add_self_of_two_eq_zero h2] <;>
    (refine Prod.ext ?_ ?_ <;> simp [show ((0 : ZMod 2), (0 : ZMod 2)) + (1, 0) = (1, 0) by decide,
      show ((0 : ZMod 2), (0 : ZMod 2)) + (0, 1) = (0, 1) by decide,
      show ((0 : ZMod 2), (0 : ZMod 2)) + (1, 1) = (1, 1) by decide,
      show ((1 : ZMod 2), (0 : ZMod 2)) + (1, 0) = (0, 0) by decide,
      show ((1 : ZMod 2), (0 : ZMod 2)) + (0, 1) = (1, 1) by decide,
      show ((1 : ZMod 2), (0 : ZMod 2)) + (1, 1) = (0, 1) by decide,
      show ((0 : ZMod 2), (1 : ZMod 2)) + (1, 0) = (1, 1) by decide,
      show ((0 : ZMod 2), (1 : ZMod 2)) + (0, 1) = (0, 0) by decide,
      show ((0 : ZMod 2), (1 : ZMod 2)) + (1, 1) = (1, 0) by decide,
      show ((1 : ZMod 2), (1 : ZMod 2)) + (1, 0) = (0, 1) by decide,
      show ((1 : ZMod 2), (1 : ZMod 2)) + (0, 1) = (1, 0) by decide,
      show ((1 : ZMod 2), (1 : ZMod 2)) + (1, 1) = (0, 0) by decide])

private theorem hammingNorm_two_pi0_coord {f : V4Z3 → F2} (h2 : hammingNorm f = 2)
    (h0ne : pi0 (toAlg f) ≠ 0) :
    augHom (pi0 (toAlg f)) = 0 ∧ coordV4 (pi0 (toAlg f)) ≠ (0, 0) := by
  obtain ⟨p1, p2, hne, rfl⟩ := eq_ptVec_add_ptVec_of_hammingNorm_two h2
  have hpi0 : pi0 (toAlg (ptVec p1.1 p1.2 + ptVec p2.1 p2.2)) =
      AddMonoidAlgebra.single p1.1 1 + AddMonoidAlgebra.single p2.1 1 := by
    simp only [map_add, pi0_ptVec]
  rw [hpi0] at h0ne ⊢
  refine ⟨by rw [map_add, augHom_single, augHom_single]; decide, ?_⟩
  have hvne : p1.1 ≠ p2.1 := fun heq => h0ne (by rw [heq]; exact add_self_addMonoidAlgebra _)
  rw [coordV4_single_add_single_v4 (CharTwo.two_eq_zero : (2 : F2) = 0)]
  intro hc
  have h1 : (p1.1 + p2.1).1 = 0 := by
    have := congrArg Prod.fst hc; dsimp only at this
    rcases F2.eq_zero_or_eq_one (p1.1 + p2.1).1 with h | h
    · exact h
    · simp only [h, one_ne_zero, ↓reduceIte] at this
  have h2' : (p1.1 + p2.1).2 = 0 := by
    have := congrArg Prod.snd hc; dsimp only at this
    rcases F2.eq_zero_or_eq_one (p1.1 + p2.1).2 with h | h
    · exact h
    · simp only [h, one_ne_zero, ↓reduceIte] at this
  apply hvne
  have hsum : p1.1 + p2.1 = 0 := Prod.ext h1 h2'
  calc p1.1 = p1.1 + (p2.1 + p2.1) := by rw [v4_add_self, add_zero]
    _ = (p1.1 + p2.1) + p2.1 := by abel
    _ = p2.1 := by rw [hsum, zero_add]

private theorem hammingNorm_two_aug1_zero_coord {f : V4Z3 → F2} (h2 : hammingNorm f = 2)
    (h1z : augHom (pi1 (toAlg f)) = 0) :
    ∃ (d : V4) (t : ZMod 3), d ≠ (0, 0) ∧
      coordV4 (pi0 (toAlg f)) = d ∧
      coordV4 (pi1 (toAlg f)) = (f2ToF4 d.1 * omegaPow t, f2ToF4 d.2 * omegaPow t) := by
  obtain ⟨p1, p2, hne, rfl⟩ := eq_ptVec_add_ptVec_of_hammingNorm_two h2
  have hpi1 : pi1 (toAlg (ptVec p1.1 p1.2 + ptVec p2.1 p2.2)) =
      AddMonoidAlgebra.single p1.1 (omegaPow p1.2) +
      AddMonoidAlgebra.single p2.1 (omegaPow p2.2) := by
    simp only [map_add, pi1_ptVec]
  rw [hpi1, map_add, augHom_single, augHom_single] at h1z
  have ht : p1.2 = p2.2 := by
    have haux : ∀ t1 t2 : ZMod 3, omegaPow t1 + omegaPow t2 = 0 → t1 = t2 := by decide
    exact haux p1.2 p2.2 h1z
  have hvne : p1.1 ≠ p2.1 := fun heq => hne (Prod.ext heq ht)
  have hd : p1.1 + p2.1 ≠ (0, 0) := fun h0 => hvne (by
    calc p1.1 = p1.1 + (p2.1 + p2.1) := by rw [v4_add_self, add_zero]
      _ = (p1.1 + p2.1) + p2.1 := by abel
      _ = p2.1 := by rw [h0, Prod.mk_zero_zero, zero_add])
  refine ⟨p1.1 + p2.1, p1.2, hd, ?_, ?_⟩
  · rw [map_add, map_add, pi0_ptVec, pi0_ptVec,
      coordV4_single_add_single_v4 (CharTwo.two_eq_zero : (2 : F2) = 0)]
    refine Prod.ext ?_ ?_
    · rcases F2.eq_zero_or_eq_one (p1.1 + p2.1).1 with h | h <;> simp [h]
    · rcases F2.eq_zero_or_eq_one (p1.1 + p2.1).2 with h | h <;> simp [h]
  · rw [hpi1, ← ht, coordV4_single_add_single_v4 (CharTwo.two_eq_zero : (2 : GF4) = 0)]
    refine Prod.ext ?_ ?_
    · rcases F2.eq_zero_or_eq_one (p1.1 + p2.1).1 with h | h <;>
        simp [h, show f2ToF4 0 = 0 from rfl, show f2ToF4 1 = 1 from rfl]
    · rcases F2.eq_zero_or_eq_one (p1.1 + p2.1).2 with h | h <;>
        simp [h, show f2ToF4 0 = 0 from rfl, show f2ToF4 1 = 1 from rfl]

/-- Helper 1 for `d_X = 4` in Theorem B2: refutes `coordV4 (pi0 u) = coordV4 (pi0 v) ≠ (0, 0)`
when `x = (u, v, 0) ∈ ker H_Z` has `zOfX x 2 ∈ C_Z` and `zOfX x 0 ∈ C_Z`. -/
private theorem contradiction_of_same_dir_v4 {a b c u v : V4Z3 → F2}
    (ha0 : augHom (pi0 (toAlg a)) = 0) (hb0 : augHom (pi0 (toAlg b)) = 0)
    (hc0 : augHom (pi0 (toAlg c)) = 0)
    (hdet0 : det2 (coordV4 (pi0 (toAlg a))) (coordV4 (pi0 (toAlg b))) ≠ 0 ∨
      det2 (coordV4 (pi0 (toAlg a))) (coordV4 (pi0 (toAlg c))) ≠ 0 ∨
      det2 (coordV4 (pi0 (toAlg b))) (coordV4 (pi0 (toAlg c))) ≠ 0)
    (hu0 : augHom (pi0 (toAlg u)) = 0) (hv0 : augHom (pi0 (toAlg v)) = 0)
    (hcu : pi0 (toAlg c) * pi0 (toAlg u) = 0)
    (hbuav : pi0 (toAlg b) * pi0 (toAlg u) + pi0 (toAlg a) * pi0 (toAlg v) = 0)
    (hd_ne : coordV4 (pi0 (toAlg u)) ≠ (0, 0))
    (hd_eq : coordV4 (pi0 (toAlg u)) = coordV4 (pi0 (toAlg v)))
    (hz2 : ∃ p q t : AddMonoidAlgebra F2 V4,
      pi0 (toAlg v) = pi0 (toAlg c) * p + pi0 (toAlg b) * t ∧
      pi0 (toAlg u) = pi0 (toAlg c) * q + pi0 (toAlg a) * t ∧
      (0 : AddMonoidAlgebra F2 V4) = pi0 (toAlg a) * p + pi0 (toAlg b) * q)
    (hz0 : ∃ p q t : AddMonoidAlgebra F2 V4,
      (0 : AddMonoidAlgebra F2 V4) = pi0 (toAlg c) * p + pi0 (toAlg b) * t ∧
      (0 : AddMonoidAlgebra F2 V4) = pi0 (toAlg c) * q + pi0 (toAlg a) * t ∧
      pi0 (toAlg v) = pi0 (toAlg a) * p + pi0 (toAlg b) * q) : False := by
  let d := coordV4 (pi0 (toAlg u))
  -- From c0 * u0 = 0: coord c0 ∈ {0, d}!
  have hc_sub : coordV4 (pi0 (toAlg c)) = (0, 0) ∨ coordV4 (pi0 (toAlg c)) = d := by
    rw [mul_eq_det_smul_socleV4 (CharTwo.two_eq_zero : (2 : F2) = 0) hc0 hu0] at hcu
    have hdetc : det2 (coordV4 (pi0 (toAlg c))) d = 0 := by
      have h1 := congrArg (fun r => r.coeff (0, 0)) hcu
      rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, coeff_socleV4, mul_one,
        AddMonoidAlgebra.coeff_zero] at h1
      exact h1
    by_cases hcc : coordV4 (pi0 (toAlg c)) = (0, 0)
    · exact Or.inl hcc
    · right
      by_contra hne
      exact ((det2_f2_ne_zero_iff hcc hd_ne).2 hne) hdetc
  -- From b0 * u0 + a0 * v0 = 0: det2(coord a0 + coord b0, d) = 0, so coord a0 + coord b0 ∈ {0, d}!
  have hab_sub : (coordV4 (pi0 (toAlg a)) = coordV4 (pi0 (toAlg b))) ∨
      (coordV4 (pi0 (toAlg a)) + coordV4 (pi0 (toAlg b)) = d) := by
    rw [mul_eq_det_smul_socleV4 (CharTwo.two_eq_zero : (2 : F2) = 0) hb0 hu0,
      mul_eq_det_smul_socleV4 (CharTwo.two_eq_zero : (2 : F2) = 0) ha0 hv0, ← hd_eq,
        ← add_smul] at hbuav
    have hsum_det : det2 (coordV4 (pi0 (toAlg a)) + coordV4 (pi0 (toAlg b))) d = 0 := by
      have h1 := congrArg (fun r => r.coeff (0, 0)) hbuav
      rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, coeff_socleV4, mul_one,
        AddMonoidAlgebra.coeff_zero] at h1
      dsimp only [det2] at h1 ⊢
      calc ((coordV4 (pi0 (toAlg a))).1 + (coordV4 (pi0 (toAlg b))).1) * d.2 +
            ((coordV4 (pi0 (toAlg a))).2 + (coordV4 (pi0 (toAlg b))).2) * d.1
          = ((coordV4 (pi0 (toAlg b))).1 * d.2 + (coordV4 (pi0 (toAlg b))).2 * d.1) +
              ((coordV4 (pi0 (toAlg a))).1 * d.2 + (coordV4 (pi0 (toAlg a))).2 * d.1) := by ring
        _ = 0 := h1
    by_cases h0 : coordV4 (pi0 (toAlg a)) + coordV4 (pi0 (toAlg b)) = (0, 0)
    · left
      calc coordV4 (pi0 (toAlg a)) = coordV4 (pi0 (toAlg a)) +
            (coordV4 (pi0 (toAlg b)) + coordV4 (pi0 (toAlg b))) := by rw [v4_add_self, add_zero]
        _ = (coordV4 (pi0 (toAlg a)) + coordV4 (pi0 (toAlg b))) + coordV4 (pi0 (toAlg b)) := by
            abel
        _ = coordV4 (pi0 (toAlg b)) := by rw [h0, Prod.mk_zero_zero, zero_add]
    · right
      by_contra hne
      exact ((det2_f2_ne_zero_iff h0 hd_ne).2 hne) hsum_det
  -- Neither `coord a0` nor `coord b0` lies in `{0, d}` (else all three do, contradicting `hdet0`).
  have ha_notin : coordV4 (pi0 (toAlg a)) ≠ (0, 0) ∧ coordV4 (pi0 (toAlg a)) ≠ d := by
    have hnot : ∀ h : coordV4 (pi0 (toAlg a)) = (0, 0) ∨ coordV4 (pi0 (toAlg a)) = d, False := by
      intro ha_in
      have hb_in : coordV4 (pi0 (toAlg b)) = (0, 0) ∨ coordV4 (pi0 (toAlg b)) = d := by
        rcases hab_sub with hab | hab
        · rw [← hab]; exact ha_in
        · rcases ha_in with ha0' | had
          · rw [ha0', Prod.mk_zero_zero, zero_add] at hab; exact Or.inr hab
          · rw [had] at hab
            have := congrArg (d + ·) hab
            rw [← add_assoc, v4_add_self, zero_add] at this
            exact Or.inl this
      have hdet_zero : ∀ p q : V4, (p = (0, 0) ∨ p = d) → (q = (0, 0) ∨ q = d) → det2 p q = 0 := by
        rintro p q (rfl | rfl) (rfl | rfl)
        · simp [det2]
        · simp [det2]
        · simp [det2]
        · exact det2_self (CharTwo.two_eq_zero : (2 : F2) = 0) d
      rcases hdet0 with h | h | h
      · exact h (hdet_zero _ _ ha_in hb_in)
      · exact h (hdet_zero _ _ ha_in hc_sub)
      · exact h (hdet_zero _ _ hb_in hc_sub)
    exact ⟨fun h => hnot (Or.inl h), fun h => hnot (Or.inr h)⟩
  have hb_notin : coordV4 (pi0 (toAlg b)) ≠ (0, 0) ∧ coordV4 (pi0 (toAlg b)) ≠ d := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases hab_sub with hab | hab
      · rw [h] at hab; exact ha_notin.1 hab
      · rw [h, Prod.mk_zero_zero, add_zero] at hab; exact ha_notin.2 hab
    · rcases hab_sub with hab | hab
      · rw [h] at hab; exact ha_notin.2 hab
      · rw [h] at hab
        have := congrArg (· + d) hab
        rw [add_assoc, v4_add_self, add_zero] at this
        exact ha_notin.1 this
  -- Use hz2: d = aug p • coord c0 + aug t • coord b0, d = aug q • coord c0 + aug t • coord a0,
  -- 0 = aug p • coord a0 + aug q • coord b0!
  obtain ⟨p, q, t, h0, h1, h2⟩ := hz2
  have hc0' := congrArg coordV4 h0
  have hc1' := congrArg coordV4 h1
  have hc2' := congrArg coordV4 h2
  rw [← hd_eq, coordV4_add, coordV4_mul (CharTwo.two_eq_zero : (2 : F2) = 0) hc0,
    coordV4_mul (CharTwo.two_eq_zero : (2 : F2) = 0) hb0] at hc0'
  rw [coordV4_add, coordV4_mul (CharTwo.two_eq_zero : (2 : F2) = 0) hc0,
    coordV4_mul (CharTwo.two_eq_zero : (2 : F2) = 0) ha0] at hc1'
  rw [coordV4_zero, coordV4_add, coordV4_mul (CharTwo.two_eq_zero : (2 : F2) = 0) ha0,
    coordV4_mul (CharTwo.two_eq_zero : (2 : F2) = 0) hb0] at hc2'
  have ht0 : augHom t = 0 := by
    rcases F2.eq_zero_or_eq_one (augHom t) with ht | ht
    · exact ht
    · rw [ht, one_mul, one_mul] at hc0'
      rcases F2.eq_zero_or_eq_one (augHom p) with hp | hp
      · rw [hp, zero_mul, zero_mul, zero_add, zero_add] at hc0'
        exact absurd hc0'.symm hb_notin.2
      · rw [hp, one_mul, one_mul] at hc0'
        rcases hc_sub with hc_z | hc_d
        · rw [hc_z] at hc0'; simp only [zero_add] at hc0'; exact absurd hc0'.symm hb_notin.2
        · rw [hc_d] at hc0'
          have hbz : coordV4 (pi0 (toAlg b)) = (0, 0) := by
            refine Prod.ext ?_ ?_
            · have := congrArg Prod.fst hc0'; dsimp only at this
              have := congrArg (d.1 + ·) this
              rw [← add_assoc, F2.add_self, zero_add] at this; exact this.symm
            · have := congrArg Prod.snd hc0'; dsimp only at this
              have := congrArg (d.2 + ·) this
              rw [← add_assoc, F2.add_self, zero_add] at this; exact this.symm
          exact absurd hbz hb_notin.1
  rw [ht0, zero_mul, zero_mul, add_zero, add_zero] at hc0' hc1'
  have hp1 : augHom p = 1 := by
    rcases F2.eq_zero_or_eq_one (augHom p) with hp | hp
    · rw [hp, zero_mul, zero_mul] at hc0'; exact absurd hc0' hd_ne
    · exact hp
  have hq1 : augHom q = 1 := by
    rcases F2.eq_zero_or_eq_one (augHom q) with hq | hq
    · rw [hq, zero_mul, zero_mul] at hc1'; exact absurd hc1' hd_ne
    · exact hq
  rw [hp1, hq1, one_mul, one_mul, one_mul, one_mul] at hc2'
  have hab_eq : coordV4 (pi0 (toAlg a)) = coordV4 (pi0 (toAlg b)) := by
    refine Prod.ext ?_ ?_
    · have := congrArg Prod.fst hc2'; dsimp only at this
      have := congrArg (· + (coordV4 (pi0 (toAlg b))).1) this
      rw [zero_add, add_assoc, F2.add_self, add_zero] at this; exact this.symm
    · have := congrArg Prod.snd hc2'; dsimp only at this
      have := congrArg (· + (coordV4 (pi0 (toAlg b))).2) this
      rw [zero_add, add_assoc, F2.add_self, add_zero] at this; exact this.symm
  -- Now hz0 gives d = aug p' • coord a0 + aug q' • coord b0 = (aug p' + aug q') • coord a0!
  obtain ⟨p', q', _, _, _, hz2'⟩ := hz0
  have hcz := congrArg coordV4 hz2'
  rw [← hd_eq, coordV4_add, coordV4_mul (CharTwo.two_eq_zero : (2 : F2) = 0) ha0,
    coordV4_mul (CharTwo.two_eq_zero : (2 : F2) = 0) hb0, ← hab_eq] at hcz
  rcases F2.eq_zero_or_eq_one (augHom p') with hp' | hp' <;>
  rcases F2.eq_zero_or_eq_one (augHom q') with hq' | hq'
  · rw [hp', hq'] at hcz; simp only [zero_mul, add_zero] at hcz; exact hd_ne hcz
  · rw [hp', hq'] at hcz; simp only [zero_mul, one_mul, zero_add] at hcz
    exact ha_notin.2 hcz.symm
  · rw [hp', hq'] at hcz; simp only [zero_mul, one_mul, add_zero] at hcz
    exact ha_notin.2 hcz.symm
  · rw [hp', hq'] at hcz; simp only [one_mul, F2.add_self] at hcz; exact hd_ne hcz

/-- Helper 2 for `d_X = 4` in Theorem B2: refutes `pi0 u = 0` and `coordV4 (pi0 v) ≠ (0, 0)`
when `x = (u, v, 0) ∈ ker H_Z` has `zOfX x 0 ∈ C_Z` and `zOfX x 2 ∈ C_Z`. -/
private theorem contradiction_of_pi0_u_zero {a b c v : V4Z3 → F2}
    (ha0 : augHom (pi0 (toAlg a)) = 0) (hb0 : augHom (pi0 (toAlg b)) = 0)
    (hc0 : augHom (pi0 (toAlg c)) = 0)
    (hdet0 : det2 (coordV4 (pi0 (toAlg a))) (coordV4 (pi0 (toAlg b))) ≠ 0 ∨
      det2 (coordV4 (pi0 (toAlg a))) (coordV4 (pi0 (toAlg c))) ≠ 0 ∨
      det2 (coordV4 (pi0 (toAlg b))) (coordV4 (pi0 (toAlg c))) ≠ 0)
    (hv0 : augHom (pi0 (toAlg v)) = 0) (hd_ne : coordV4 (pi0 (toAlg v)) ≠ (0, 0))
    (hav : pi0 (toAlg a) * pi0 (toAlg v) = 0) (hcv : pi0 (toAlg c) * pi0 (toAlg v) = 0)
    (hz0 : ∃ p q t : AddMonoidAlgebra F2 V4,
      (0 : AddMonoidAlgebra F2 V4) = pi0 (toAlg c) * p + pi0 (toAlg b) * t ∧
      (0 : AddMonoidAlgebra F2 V4) = pi0 (toAlg c) * q + pi0 (toAlg a) * t ∧
      pi0 (toAlg v) = pi0 (toAlg a) * p + pi0 (toAlg b) * q)
    (hz2 : ∃ p q t : AddMonoidAlgebra F2 V4,
      pi0 (toAlg v) = pi0 (toAlg c) * p + pi0 (toAlg b) * t ∧
      (0 : AddMonoidAlgebra F2 V4) = pi0 (toAlg c) * q + pi0 (toAlg a) * t ∧
      (0 : AddMonoidAlgebra F2 V4) = pi0 (toAlg a) * p + pi0 (toAlg b) * q) : False := by
  let d := coordV4 (pi0 (toAlg v))
  have ha_sub : coordV4 (pi0 (toAlg a)) = (0, 0) ∨ coordV4 (pi0 (toAlg a)) = d := by
    rw [mul_eq_det_smul_socleV4 (CharTwo.two_eq_zero : (2 : F2) = 0) ha0 hv0] at hav
    have h1 := congrArg (fun r => r.coeff (0, 0)) hav
    rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, coeff_socleV4, mul_one,
      AddMonoidAlgebra.coeff_zero] at h1
    by_cases hca : coordV4 (pi0 (toAlg a)) = (0, 0)
    · exact Or.inl hca
    · right; by_contra hne; exact ((det2_f2_ne_zero_iff hca hd_ne).2 hne) h1
  have hc_sub : coordV4 (pi0 (toAlg c)) = (0, 0) ∨ coordV4 (pi0 (toAlg c)) = d := by
    rw [mul_eq_det_smul_socleV4 (CharTwo.two_eq_zero : (2 : F2) = 0) hc0 hv0] at hcv
    have h1 := congrArg (fun r => r.coeff (0, 0)) hcv
    rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, coeff_socleV4, mul_one,
      AddMonoidAlgebra.coeff_zero] at h1
    by_cases hcc : coordV4 (pi0 (toAlg c)) = (0, 0)
    · exact Or.inl hcc
    · right; by_contra hne; exact ((det2_f2_ne_zero_iff hcc hd_ne).2 hne) h1
  have hb_notin : coordV4 (pi0 (toAlg b)) ≠ (0, 0) ∧ coordV4 (pi0 (toAlg b)) ≠ d := by
    have hnot :
        ∀ hb_in : coordV4 (pi0 (toAlg b)) = (0, 0) ∨ coordV4 (pi0 (toAlg b)) = d, False := by
      intro hb_in
      have hdet_zero : ∀ p q : V4, (p = (0, 0) ∨ p = d) → (q = (0, 0) ∨ q = d) → det2 p q = 0 := by
        rintro p q (rfl | rfl) (rfl | rfl)
        · simp [det2]
        · simp [det2]
        · simp [det2]
        · exact det2_self (CharTwo.two_eq_zero : (2 : F2) = 0) d
      rcases hdet0 with h | h | h
      · exact h (hdet_zero _ _ ha_sub hb_in)
      · exact h (hdet_zero _ _ ha_sub hc_sub)
      · exact h (hdet_zero _ _ hb_in hc_sub)
    exact ⟨fun h => hnot (Or.inl h), fun h => hnot (Or.inr h)⟩
  -- From hz0: 0 = aug p • coord c0 + aug t • coord b0, d = aug p • coord a0 + aug q • coord b0!
  obtain ⟨p, q, t, h0, _, h2⟩ := hz0
  have hc0' := congrArg coordV4 h0
  have hc2' := congrArg coordV4 h2
  rw [coordV4_zero, coordV4_add, coordV4_mul (CharTwo.two_eq_zero : (2 : F2) = 0) hc0,
    coordV4_mul (CharTwo.two_eq_zero : (2 : F2) = 0) hb0] at hc0'
  rw [coordV4_add, coordV4_mul (CharTwo.two_eq_zero : (2 : F2) = 0) ha0,
    coordV4_mul (CharTwo.two_eq_zero : (2 : F2) = 0) hb0] at hc2'
  have hq0 : augHom q = 0 := by
    rcases F2.eq_zero_or_eq_one (augHom q) with hq | hq
    · exact hq
    · rw [hq, one_mul, one_mul] at hc2'
      rcases F2.eq_zero_or_eq_one (augHom p) with hp | hp
      · rw [hp, zero_mul, zero_mul, zero_add, zero_add] at hc2'
        exact absurd hc2'.symm hb_notin.2
      · rw [hp, one_mul, one_mul] at hc2'
        rcases ha_sub with ha_z | ha_d
        · rw [ha_z] at hc2'; simp only [zero_add] at hc2'; exact absurd hc2'.symm hb_notin.2
        · rw [ha_d] at hc2'
          have hbz : coordV4 (pi0 (toAlg b)) = (0, 0) := by
            refine Prod.ext ?_ ?_
            · have := congrArg Prod.fst hc2'; dsimp only at this
              have := congrArg (d.1 + ·) this
              rw [← add_assoc, F2.add_self, zero_add] at this; exact this.symm
            · have := congrArg Prod.snd hc2'; dsimp only at this
              have := congrArg (d.2 + ·) this
              rw [← add_assoc, F2.add_self, zero_add] at this; exact this.symm
          exact absurd hbz hb_notin.1
  rw [hq0, zero_mul, zero_mul, add_zero, add_zero] at hc2'
  have hp1 : augHom p = 1 := by
    rcases F2.eq_zero_or_eq_one (augHom p) with hp | hp
    · rw [hp, zero_mul, zero_mul] at hc2'; exact absurd hc2' hd_ne
    · exact hp
  rw [hp1, one_mul, one_mul] at hc0'
  have hcc_z : coordV4 (pi0 (toAlg c)) = (0, 0) := by
    rcases F2.eq_zero_or_eq_one (augHom t) with ht | ht
    · rw [ht, zero_mul, zero_mul, add_zero, add_zero] at hc0'; exact hc0'.symm
    · rw [ht, one_mul, one_mul] at hc0'
      rcases hc_sub with hc_z | hc_d
      · exact hc_z
      · rw [hc_d] at hc0'
        have hbd : coordV4 (pi0 (toAlg b)) = d := by
          refine Prod.ext ?_ ?_
          · have := congrArg Prod.fst hc0'; dsimp only at this
            have := congrArg (d.1 + ·) this
            rw [add_zero, ← add_assoc, F2.add_self, zero_add] at this; exact this.symm
          · have := congrArg Prod.snd hc0'; dsimp only at this
            have := congrArg (d.2 + ·) this
            rw [add_zero, ← add_assoc, F2.add_self, zero_add] at this; exact this.symm
        exact absurd hbd hb_notin.2
  -- Now hz2 gives d = aug p' • coord c0 + aug t' • coord b0 = aug t' • coord b0!
  obtain ⟨_, _, t', h0', _, _⟩ := hz2
  have hc0'' := congrArg coordV4 h0'
  rw [coordV4_add, coordV4_mul (CharTwo.two_eq_zero : (2 : F2) = 0) hc0,
    coordV4_mul (CharTwo.two_eq_zero : (2 : F2) = 0) hb0,
    hcc_z] at hc0''
  simp only [mul_zero, zero_add] at hc0''
  rcases F2.eq_zero_or_eq_one (augHom t') with ht' | ht'
  · rw [ht', zero_mul, zero_mul] at hc0''; exact hd_ne hc0''
  · rw [ht', one_mul, one_mul] at hc0''; exact hb_notin.2 hc0''.symm

private theorem sum_mul_sq_v4 {K : Type*} [CommRing K] (h2 : (2 : K) = 0)
    (x y r : AddMonoidAlgebra K V4) (w : K) :
    x * r * x + y * r * (w • y) =
      (augHom x * augHom x + augHom y * augHom y * w) • r := by
  rw [mul_smul_comm, mul_comm x r, mul_assoc, sq_v4 h2, mul_comm y r, mul_assoc, sq_v4 h2,
    mul_single_zero_v4 r, mul_single_zero_v4 r, smul_smul, ← add_smul, mul_comm w]

/-- Helper 3 for `d_X = 4` in Theorem B2: handles the `r`-unit case (`pi1 c = 0`,
`pi1 u = pi1 a * r`, `pi1 v = pi1 b * r`, `pi0 u ≠ 0`, `pi0 v ≠ 0`, `wt u = wt v = 2`). -/
private theorem zDistance_le_four_of_unit_r_v4z3 {a b c u v : V4Z3 → F2}
    (ha0 : augHom (pi0 (toAlg a)) = 0) (hb0 : augHom (pi0 (toAlg b)) = 0)
    (hc0 : augHom (pi0 (toAlg c)) = 0)
    (hdet0 : det2 (coordV4 (pi0 (toAlg a))) (coordV4 (pi0 (toAlg b))) ≠ 0 ∨
      det2 (coordV4 (pi0 (toAlg a))) (coordV4 (pi0 (toAlg c))) ≠ 0 ∨
      det2 (coordV4 (pi0 (toAlg b))) (coordV4 (pi0 (toAlg c))) ≠ 0)
    (hc1 : pi1 (toAlg c) = 0)
    {r : AddMonoidAlgebra GF4 V4} (hr : augHom r ≠ 0)
    (hu1 : pi1 (toAlg u) = pi1 (toAlg a) * r) (hv1 : pi1 (toAlg v) = pi1 (toAlg b) * r)
    (hwu : hammingNorm u = 2) (hwv : hammingNorm v = 2)
    (hu0_ne : pi0 (toAlg u) ≠ 0) (hv0_ne : pi0 (toAlg v) ≠ 0)
    (hz2 : ∃ p q t : AddMonoidAlgebra F2 V4,
      pi0 (toAlg v) = pi0 (toAlg c) * p + pi0 (toAlg b) * t ∧
      pi0 (toAlg u) = pi0 (toAlg c) * q + pi0 (toAlg a) * t ∧
      (0 : AddMonoidAlgebra F2 V4) = pi0 (toAlg a) * p + pi0 (toAlg b) * q) :
    (groupCode a b c).zDistance ≤ 4 := by
  have hmul2 : ∀ x y : F2, x * y = 0 → x = 0 ∨ y = 0 := fun x y h => by
    rcases F2.eq_zero_or_eq_one x with rfl | rfl
    · exact Or.inl rfl
    · rw [one_mul] at h; exact Or.inr h
  by_cases hc0z : pi0 (toAlg c) = 0
  · refine zDistance_le_of_witness_v4z3 (m := 4) (q0 := 0) (q1 := 0) (q2 := ptVec (0, 0) 0)
      (by simp [hc0z]) (by simp [hc1]) (fun hmem => ?_) ?_
    · obtain ⟨p, q, t, h0, h1, h2⟩ := mem_im_hZ_pi0_of_mem_C_Z hmem
      have haug := augV4_eq_zero_of_im_hZ_v4 ha0 hb0 hc0 ⟨p, q, t, h0, h1, h2⟩
      rw [pi0_ptVec, augHom_single] at haug
      exact one_ne_zero haug.2.2
    · have h0 : hammingNorm (0 : V4Z3 → F2) = 0 := by simp [hammingNorm]
      rw [h0, hammingNorm_ptVec]; omega
  by_cases hcc0 : coordV4 (pi0 (toAlg c)) ≠ (0, 0)
  · refine zDistance_le_of_witness_v4z3 (m := 4) (q0 := 0) (q1 := 0)
      (q2 := sVec (coordV4 (pi0 (toAlg c))) 0) ?_ (by simp [hc1]) (fun hmem => ?_) ?_
    · simp only [map_zero, mul_zero, zero_add]
      rw [mul_eq_det_smul_socleV4 (CharTwo.two_eq_zero : (2 : F2) = 0) hc0 (augV4_pi0_sVec _ 0),
        coordV4_pi0_sVec,
        det2_self (CharTwo.two_eq_zero : (2 : F2) = 0), zero_smul]
    · obtain ⟨p, q, t, h0, h1, h2⟩ := mem_im_hZ_pi0_of_mem_C_Z hmem
      simp only [map_zero] at h0 h1
      exact not_im_hZ_v4_block_two_of_coord_eq (CharTwo.two_eq_zero : (2 : F2) =
        0) hmul2 ha0 hb0 hc0 hdet0
        hcc0 (coordV4_pi0_sVec _ 0) ⟨p, q, t, h0, h1, h2⟩
    · have h0 : hammingNorm (0 : V4Z3 → F2) = 0 := by simp [hammingNorm]
      have h2 := hammingNorm_sVec_le (coordV4 (pi0 (toAlg c))) 0
      omega
  · push Not at hcc0
    -- coordV4 (pi0 c) = 0 ⇒ det2 (coord a0, coord b0) ≠ 0!
    have hdet_ab : det2 (coordV4 (pi0 (toAlg a))) (coordV4 (pi0 (toAlg b))) ≠ 0 := by
      rcases hdet0 with h | h | h
      · exact h
      · rw [hcc0, det2, mul_zero, mul_zero, add_zero] at h; exact absurd rfl h
      · rw [hcc0, det2, mul_zero, mul_zero, add_zero] at h; exact absurd rfl h
    obtain ⟨hu0_aug, hcu0_ne⟩ := hammingNorm_two_pi0_coord hwu hu0_ne
    obtain ⟨hv0_aug, _⟩ := hammingNorm_two_pi0_coord hwv hv0_ne
    obtain ⟨l, hlv, hlu⟩ := coordV4_of_im_hZ_v4_zero_two (CharTwo.two_eq_zero : (2 : F2) = 0) hmul2
      ha0 hb0 hc0 hdet_ab hz2
    have hl1 : l = 1 := by
      rcases F2.eq_zero_or_eq_one l with rfl | rfl
      · simp only [zero_mul] at hlu; exact absurd hlu hcu0_ne
      · rfl
    rw [hl1, one_mul, one_mul] at hlv hlu
    -- Now coordV4 (pi0 u) = coordV4 a0 and coordV4 (pi0 v) = coordV4 b0!
    have ha0u0 : pi0 (toAlg a) * pi0 (toAlg u) = 0 := by
      rw [mul_eq_det_smul_socleV4 (CharTwo.two_eq_zero : (2 : F2) = 0) ha0 hu0_aug, hlu,
        det2_self (CharTwo.two_eq_zero : (2 : F2) = 0), zero_smul]
    have hb0v0 : pi0 (toAlg b) * pi0 (toAlg v) = 0 := by
      rw [mul_eq_det_smul_socleV4 (CharTwo.two_eq_zero : (2 : F2) = 0) hb0 hv0_aug, hlv,
        det2_self (CharTwo.two_eq_zero : (2 : F2) = 0), zero_smul]
    let rinv : AddMonoidAlgebra GF4 V4 := augHom r • r
    have hrinv : r * rinv = 1 := mul_inv_v4_f4 hr
    have ha1_eq : pi1 (toAlg a) = pi1 (toAlg u) * rinv := by
      rw [hu1, mul_assoc, hrinv, mul_one]
    have hb1_eq : pi1 (toAlg b) = pi1 (toAlg v) * rinv := by
      rw [hv1, mul_assoc, hrinv, mul_one]
    by_cases hau1 : augHom (pi1 (toAlg u)) = 0
    · refine zDistance_le_of_witness_v4z3 (m := 4) (q0 := u) (q1 := 0) (q2 := 0)
        (by simp [ha0u0]) ?_ (fun hmem => ?_) ?_
      · simp only [map_zero, mul_zero, add_zero, ha1_eq]
        calc pi1 (toAlg u) * rinv * pi1 (toAlg u)
            = rinv * (pi1 (toAlg u) * pi1 (toAlg u)) := by ring
          _ = rinv * 0 := by rw [mul_self_eq_zero_of_augV4_zero (CharTwo.two_eq_zero : (2 : GF4) =
            0) hau1]
          _ = 0 := mul_zero _
      · obtain ⟨p, q, t, h0, h1, h2⟩ := mem_im_hZ_pi0_of_mem_C_Z hmem
        simp only [map_zero] at h1 h2
        obtain ⟨l', hl0', hl1'⟩ := coordV4_of_im_hZ_v4_zero_two (CharTwo.two_eq_zero : (2 : F2) =
          0) hmul2
          ha0 hb0 hc0 hdet_ab ⟨p, q, t, h0, h1, h2⟩
        rw [coordV4_zero] at hl1'
        rcases F2.eq_zero_or_eq_one l' with rfl | rfl
        · simp only [zero_mul] at hl0'; exact hcu0_ne hl0'
        · simp only [one_mul] at hl1'; rw [hlu] at hcu0_ne; exact hcu0_ne hl1'.symm
      · have h0 : hammingNorm (0 : V4Z3 → F2) = 0 := by simp [hammingNorm]
        rw [h0, hwu]; omega
    by_cases hbv1 : augHom (pi1 (toAlg v)) = 0
    · refine zDistance_le_of_witness_v4z3 (m := 4) (q0 := 0) (q1 := v) (q2 := 0)
        (by simp [hb0v0]) ?_ (fun hmem => ?_) ?_
      · simp only [map_zero, mul_zero, zero_add, add_zero, hb1_eq]
        calc pi1 (toAlg v) * rinv * pi1 (toAlg v)
            = rinv * (pi1 (toAlg v) * pi1 (toAlg v)) := by ring
          _ = rinv * 0 := by rw [mul_self_eq_zero_of_augV4_zero (CharTwo.two_eq_zero : (2 : GF4) =
            0) hbv1]
          _ = 0 := mul_zero _
      · obtain ⟨p, q, t, h0, h1, h2⟩ := mem_im_hZ_pi0_of_mem_C_Z hmem
        simp only [map_zero] at h0 h2
        obtain ⟨l', hl0', hl1'⟩ := coordV4_of_im_hZ_v4_zero_two (CharTwo.two_eq_zero : (2 : F2) =
          0) hmul2
          ha0 hb0 hc0 hdet_ab ⟨p, q, t, h0, h1, h2⟩
        rw [coordV4_zero] at hl0'
        have hcv0_ne : coordV4 (pi0 (toAlg v)) ≠ (0, 0) := (hammingNorm_two_pi0_coord hwv hv0_ne).2
        rcases F2.eq_zero_or_eq_one l' with rfl | rfl
        · simp only [zero_mul] at hl1'; exact hcv0_ne hl1'
        · simp only [one_mul] at hl0'; rw [hlv] at hcv0_ne; exact hcv0_ne hl0'.symm
      · have h0 : hammingNorm (0 : V4Z3 → F2) = 0 := by simp [hammingNorm]
        rw [h0, hwv]; omega
    -- Both augmentations are nonzero: pick `k` with `(aug u₁)² + (aug v₁)² ω^k = 0`.
    have hsq_u : augHom (pi1 (toAlg u)) * augHom (pi1 (toAlg u)) ≠ 0 := fun h =>
      (mul_eq_zero.1 h).elim hau1 hau1
    have hsq_v : augHom (pi1 (toAlg v)) * augHom (pi1 (toAlg v)) ≠ 0 := fun h =>
      (mul_eq_zero.1 h).elim hbv1 hbv1
    obtain ⟨k, hk⟩ := exists_omegaPow_mul_add_zero hsq_u hsq_v
    refine zDistance_le_of_witness_v4z3 (m := 4) (q0 := u) (q1 := tShift k v) (q2 := 0)
      ?_ ?_ (fun hmem => ?_) ?_
    · simp only [map_zero, mul_zero, add_zero, pi0_tShift, ha0u0, hb0v0]
    · simp only [map_zero, mul_zero, add_zero, pi1_tShift, ha1_eq, hb1_eq]
      rw [sum_mul_sq_v4 (CharTwo.two_eq_zero : (2 : GF4) = 0), hk, zero_smul]
    · obtain ⟨p, q, t, h0, h1, h2⟩ := mem_im_hZ_pi0_of_mem_C_Z hmem
      simp only [map_zero, pi0_tShift] at h1 h2
      obtain ⟨l', hl0', hl1'⟩ := coordV4_of_im_hZ_v4_zero_two (CharTwo.two_eq_zero : (2 : F2) =
        0) hmul2
        ha0 hb0 hc0 hdet_ab ⟨p, q, t, h0, h1, h2⟩
      rw [hlu] at hl0'
      rcases F2.eq_zero_or_eq_one l' with rfl | rfl
      · simp only [zero_mul] at hl0'; rw [hlu] at hcu0_ne; exact hcu0_ne hl0'
      · simp only [one_mul] at hl0'
        have hab_c : coordV4 (pi0 (toAlg a)) = coordV4 (pi0 (toAlg b)) :=
          Prod.ext (congrArg Prod.fst hl0') (congrArg Prod.snd hl0')
        rw [hab_c, det2_self (CharTwo.two_eq_zero : (2 : F2) = 0)] at hdet_ab
        exact hdet_ab rfl
    · have h0 : hammingNorm (0 : V4Z3 → F2) = 0 := by simp [hammingNorm]
      rw [h0, hammingNorm_tShift, hwu, hwv]

/-- Subcase `augHom r = 0` of a weight-`4` `X`-logical in Theorem B2: forces
`coordV4 (pi0 u) = coordV4 (pi0 v) ≠ 0`, yielding a contradiction. -/
private theorem contradiction_of_aug_r_zero_v4z3 {a b c u v : V4Z3 → F2}
    {a1_inv r : AddMonoidAlgebra GF4 V4}
    (ha0 : augHom (pi0 (toAlg a)) = 0) (hb0 : augHom (pi0 (toAlg b)) = 0)
    (hc0 : augHom (pi0 (toAlg c)) = 0)
    (hdet0 : det2 (coordV4 (pi0 (toAlg a))) (coordV4 (pi0 (toAlg b))) ≠ 0 ∨
      det2 (coordV4 (pi0 (toAlg a))) (coordV4 (pi0 (toAlg c))) ≠ 0 ∨
      det2 (coordV4 (pi0 (toAlg b))) (coordV4 (pi0 (toAlg c))) ≠ 0)
    (hb1 : augHom (pi1 (toAlg b)) ≠ 0) (ha1_inv : pi1 (toAlg a) * a1_inv = 1)
    (hu1 : pi1 (toAlg u) = pi1 (toAlg a) * r) (hv1 : pi1 (toAlg v) = pi1 (toAlg b) * r)
    (hwu2 : hammingNorm u = 2) (hwv2 : hammingNorm v = 2)
    (hcu0 : pi0 (toAlg c) * pi0 (toAlg u) = 0)
    (hbu0 : pi0 (toAlg b) * pi0 (toAlg u) + pi0 (toAlg a) * pi0 (toAlg v) = 0)
    (hpi0_z0' : ∃ p q t : AddMonoidAlgebra F2 V4,
      (0 : AddMonoidAlgebra F2 V4) = pi0 (toAlg c) * p + pi0 (toAlg b) * t ∧
      (0 : AddMonoidAlgebra F2 V4) = pi0 (toAlg c) * q + pi0 (toAlg a) * t ∧
      pi0 (toAlg v) = pi0 (toAlg a) * p + pi0 (toAlg b) * q)
    (hpi0_z2' : ∃ p q t : AddMonoidAlgebra F2 V4,
      pi0 (toAlg v) = pi0 (toAlg c) * p + pi0 (toAlg b) * t ∧
      pi0 (toAlg u) = pi0 (toAlg c) * q + pi0 (toAlg a) * t ∧
      (0 : AddMonoidAlgebra F2 V4) = pi0 (toAlg a) * p + pi0 (toAlg b) * q)
    (hr0 : augHom r = 0) : False := by
  have hu1_aug : augHom (pi1 (toAlg u)) = 0 := by rw [hu1, map_mul, hr0, mul_zero]
  have hv1_aug : augHom (pi1 (toAlg v)) = 0 := by rw [hv1, map_mul, hr0, mul_zero]
  obtain ⟨du, tu, hdu_ne, hdu0, hdu1⟩ := hammingNorm_two_aug1_zero_coord hwu2 hu1_aug
  obtain ⟨dv, tv, hdv_ne, hdv0, hdv1⟩ := hammingNorm_two_aug1_zero_coord hwv2 hv1_aug
  have hba_eq : pi1 (toAlg v) = pi1 (toAlg u) * (pi1 (toAlg b) * a1_inv) := by
    rw [hu1, hv1]
    grind
  have hc_rel := congrArg coordV4 hba_eq
  rw [coordV4_mul (CharTwo.two_eq_zero : (2 : GF4) = 0) hu1_aug, hdu1, hdv1] at hc_rel
  let s : GF4 := augHom (pi1 (toAlg b) * a1_inv)
  have hs_ne : s ≠ 0 := by
    dsimp only [s]; rw [map_mul]
    intro h; rcases mul_eq_zero.1 h with hb0' | ha0'
    · exact hb1 hb0'
    · have h1 := congrArg augHom ha1_inv
      rw [map_mul, ha0', mul_zero, AddMonoidAlgebra.one_def, augHom_single] at h1
      exact (by decide : (0 : GF4) ≠ 1) h1
  have hdu_dv : du = dv := by
    by_contra hne
    have hdet1 := det2_f4_of_v4 hdu_ne hdv_ne hne
    have hdet_eq : det2 (f2ToF4 du.1 * omegaPow tu, f2ToF4 du.2 * omegaPow tu)
        (f2ToF4 dv.1 * omegaPow tv, f2ToF4 dv.2 * omegaPow tv) = 0 := by
      rw [hc_rel]; dsimp only [det2]
      grind [(CharTwo.two_eq_zero : (2 : GF4) = 0)]
    have hdet_lhs : det2 (f2ToF4 du.1 * omegaPow tu, f2ToF4 du.2 * omegaPow tu)
        (f2ToF4 dv.1 * omegaPow tv, f2ToF4 dv.2 * omegaPow tv) =
        omegaPow tu * omegaPow tv := by
      dsimp only [det2] at hdet1 ⊢
      grind
    rw [hdet_lhs] at hdet_eq
    rcases mul_eq_zero.1 hdet_eq with h1 | h2
    · exact omegaPow_ne_zero tu h1
    · exact omegaPow_ne_zero tv h2
  have hu0_aug : augHom (pi0 (toAlg u)) = 0 := by
    rcases F2.eq_zero_or_eq_one (augHom (pi0 (toAlg u))) with h | h
    · exact h
    · rw [← odd_hammingNorm_iff_augV4_pi0, hwu2] at h
      exact absurd h (by decide : ¬ Odd 2)
  have hv0_aug : augHom (pi0 (toAlg v)) = 0 := by
    rcases F2.eq_zero_or_eq_one (augHom (pi0 (toAlg v))) with h | h
    · exact h
    · rw [← odd_hammingNorm_iff_augV4_pi0, hwv2] at h
      exact absurd h (by decide : ¬ Odd 2)
  exact contradiction_of_same_dir_v4 ha0 hb0 hc0 hdet0 hu0_aug hv0_aug hcu0 hbu0
    (by rw [hdu0]; exact hdu_ne) (by rw [hdu0, hdv0, hdu_dv]) hpi0_z2' hpi0_z0'

/-- Subcase `augHom r ≠ 0` of a weight-`4` `X`-logical in Theorem B2. -/
private theorem zDistance_le_four_of_aug_r_ne_zero_v4z3 {a b c : V4Z3 → F2}
    {x : Fin 3 × V4Z3 → F2} {r : AddMonoidAlgebra GF4 V4}
    (ha0 : augHom (pi0 (toAlg a)) = 0) (hb0 : augHom (pi0 (toAlg b)) = 0)
    (hc0 : augHom (pi0 (toAlg c)) = 0)
    (hdet0 : det2 (coordV4 (pi0 (toAlg a))) (coordV4 (pi0 (toAlg b))) ≠ 0 ∨
      det2 (coordV4 (pi0 (toAlg a))) (coordV4 (pi0 (toAlg c))) ≠ 0 ∨
      det2 (coordV4 (pi0 (toAlg b))) (coordV4 (pi0 (toAlg c))) ≠ 0)
    (hxNot : x ∉ (groupCode a b c).C_X)
    (hu1 : pi1 (toAlg (blk x 0)) = pi1 (toAlg a) * r)
    (hv1 : pi1 (toAlg (blk x 1)) = pi1 (toAlg b) * r)
    (hw1 : pi1 (toAlg (blk x 2)) = pi1 (toAlg c) * r)
    (hwu2 : hammingNorm (blk x 0) = 2) (hwv2 : hammingNorm (blk x 1) = 2)
    (hww0 : blk x 2 = 0)
    (hcu0 : pi0 (toAlg c) * pi0 (toAlg (blk x 0)) = 0)
    (hcv0 : pi0 (toAlg c) * pi0 (toAlg (blk x 1)) = 0)
    (hbu0 : pi0 (toAlg b) * pi0 (toAlg (blk x 0)) + pi0 (toAlg a) * pi0 (toAlg (blk x 1)) = 0)
    (hpi0_z0' : ∃ p q t : AddMonoidAlgebra F2 V4,
      (0 : AddMonoidAlgebra F2 V4) = pi0 (toAlg c) * p + pi0 (toAlg b) * t ∧
      (0 : AddMonoidAlgebra F2 V4) = pi0 (toAlg c) * q + pi0 (toAlg a) * t ∧
      pi0 (toAlg (blk x 1)) = pi0 (toAlg a) * p + pi0 (toAlg b) * q)
    (hpi0_z1 : ∃ p q t : AddMonoidAlgebra F2 V4,
      pi0 (toAlg (blk x 2)) = pi0 (toAlg c) * p + pi0 (toAlg b) * t ∧
      pi0 (toAlg (0 : V4Z3 → F2)) = pi0 (toAlg c) * q + pi0 (toAlg a) * t ∧
      pi0 (toAlg (blk x 0)) = pi0 (toAlg a) * p + pi0 (toAlg b) * q)
    (hpi0_z2' : ∃ p q t : AddMonoidAlgebra F2 V4,
      pi0 (toAlg (blk x 1)) = pi0 (toAlg c) * p + pi0 (toAlg b) * t ∧
      pi0 (toAlg (blk x 0)) = pi0 (toAlg c) * q + pi0 (toAlg a) * t ∧
      (0 : AddMonoidAlgebra F2 V4) = pi0 (toAlg a) * p + pi0 (toAlg b) * q)
    (hr0 : augHom r ≠ 0) :
    (groupCode a b c).zDistance ≤ 4 := by
  have hc1_z : pi1 (toAlg c) = 0 := by
    have hw1' : pi1 (toAlg c) * r = 0 := by rw [← hw1, hww0, map_zero, map_zero]
    calc pi1 (toAlg c) = pi1 (toAlg c) * (r * (augHom r • r)) := by
          rw [mul_inv_v4_f4 hr0, mul_one]
      _ = (pi1 (toAlg c) * r) * (augHom r • r) := by ring
      _ = 0 := by rw [hw1', zero_mul]
  by_cases hu0z : pi0 (toAlg (blk x 0)) = 0
  · by_cases hv0z : pi0 (toAlg (blk x 1)) = 0
    · exfalso; apply hxNot
      rw [groupCode, code, CSSCode.ofCheck_C_X, mem_ofGenerator_hX_iff]
      let μ : V4Z3 → F2 := fun p => (combineAlg 0 r).coeff p
      have hμ : toAlg μ = combineAlg 0 r := by ext p; rw [coeff_toAlg]
      refine ⟨μ, ?_, ?_, ?_⟩
      · apply toAlg.injective; rw [toAlg_circMatrix_mulVec, hμ]
        apply eq_of_pi0_eq_of_pi1_eq
        · rw [map_mul, pi0_combineAlg, mul_zero]; exact hu0z
        · rw [map_mul, pi1_combineAlg]; exact hu1
      · apply toAlg.injective; rw [toAlg_circMatrix_mulVec, hμ]
        apply eq_of_pi0_eq_of_pi1_eq
        · rw [map_mul, pi0_combineAlg, mul_zero]; exact hv0z
        · rw [map_mul, pi1_combineAlg]; exact hv1
      · apply toAlg.injective; rw [toAlg_circMatrix_mulVec, hμ]
        apply eq_of_pi0_eq_of_pi1_eq
        · rw [map_mul, pi0_combineAlg, mul_zero]; rw [hww0, map_zero, map_zero]
        · rw [map_mul, pi1_combineAlg]; exact hw1
    · exfalso
      obtain ⟨hv0_aug, hcv_ne⟩ := hammingNorm_two_pi0_coord hwv2 hv0z
      rw [hu0z, mul_zero, zero_add] at hbu0
      rw [hu0z] at hpi0_z2'
      exact contradiction_of_pi0_u_zero ha0 hb0 hc0 hdet0 hv0_aug hcv_ne hbu0 hcv0
        hpi0_z0' hpi0_z2'
  · by_cases hv0z : pi0 (toAlg (blk x 1)) = 0
    · exfalso
      obtain ⟨hu0_aug, hcu_ne⟩ := hammingNorm_two_pi0_coord hwu2 hu0z
      rw [hv0z, mul_zero, add_zero] at hbu0
      have hpi0_z1' : ∃ p q t : AddMonoidAlgebra F2 V4,
          (0 : AddMonoidAlgebra F2 V4) = pi0 (toAlg c) * p + pi0 (toAlg a) * t ∧
          (0 : AddMonoidAlgebra F2 V4) = pi0 (toAlg c) * q + pi0 (toAlg b) * t ∧
          pi0 (toAlg (blk x 0)) = pi0 (toAlg b) * p + pi0 (toAlg a) * q := by
        obtain ⟨p, q, t, h0, h1, h2⟩ := hpi0_z1
        simp only [hww0, map_zero] at h0 h1
        exact ⟨q, p, t, h1, h0, by rw [add_comm]; exact h2⟩
      have hpi0_z2'' : ∃ p q t : AddMonoidAlgebra F2 V4,
          pi0 (toAlg (blk x 0)) = pi0 (toAlg c) * p + pi0 (toAlg a) * t ∧
          (0 : AddMonoidAlgebra F2 V4) = pi0 (toAlg c) * q + pi0 (toAlg b) * t ∧
          (0 : AddMonoidAlgebra F2 V4) = pi0 (toAlg b) * p + pi0 (toAlg a) * q := by
        obtain ⟨p, q, t, h0, h1, h2⟩ := hpi0_z2'
        rw [hv0z] at h0
        exact ⟨q, p, t, h1, h0, by rw [add_comm]; exact h2⟩
      have hdet0' : det2 (coordV4 (pi0 (toAlg b))) (coordV4 (pi0 (toAlg a))) ≠ 0 ∨
          det2 (coordV4 (pi0 (toAlg b))) (coordV4 (pi0 (toAlg c))) ≠ 0 ∨
          det2 (coordV4 (pi0 (toAlg a))) (coordV4 (pi0 (toAlg c))) ≠ 0 := by
        rcases hdet0 with h | h | h
        · exact Or.inl (by rw [det2_comm]; exact h)
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl h)
      exact contradiction_of_pi0_u_zero hb0 ha0 hc0 hdet0' hu0_aug hcu_ne hbu0 hcu0
        hpi0_z1' hpi0_z2''
    · exact zDistance_le_four_of_unit_r_v4z3 ha0 hb0 hc0 hdet0 hc1_z hr0 hu1 hv1
        hwu2 hwv2 hu0z hv0z hpi0_z2'

/-- Weight-`4` `X`-logical branch of Theorem B2 when all three `zOfX x j` lie in `C_Z`. -/
private theorem zDistance_le_four_of_weight_four_xLogical_units_pi1_ab {a b c : V4Z3 → F2}
    {x : Fin 3 × V4Z3 → F2}
    (ha0 : augHom (pi0 (toAlg a)) = 0) (hb0 : augHom (pi0 (toAlg b)) = 0)
    (hc0 : augHom (pi0 (toAlg c)) = 0)
    (hdet0 : det2 (coordV4 (pi0 (toAlg a))) (coordV4 (pi0 (toAlg b))) ≠ 0 ∨
      det2 (coordV4 (pi0 (toAlg a))) (coordV4 (pi0 (toAlg c))) ≠ 0 ∨
      det2 (coordV4 (pi0 (toAlg b))) (coordV4 (pi0 (toAlg c))) ≠ 0)
    (ha1 : augHom (pi1 (toAlg a)) ≠ 0) (hb1 : augHom (pi1 (toAlg b)) ≠ 0)
    (hxZ' : hZ (circMatrix a) (circMatrix b) (circMatrix c) *ᵥ x = 0)
    (hxNot : x ∉ (groupCode a b c).C_X) (hwx : hammingNorm x = 4)
    (hz0_mem : zOfX x 0 ∈ (groupCode a b c).C_Z)
    (hz1_mem : zOfX x 1 ∈ (groupCode a b c).C_Z)
    (hz2_mem : zOfX x 2 ∈ (groupCode a b c).C_Z) :
    (groupCode a b c).zDistance ≤ 4 := by
  let u := blk x 0; let v := blk x 1; let w := blk x 2
  have hz0_eq : zOfX x 0 = ofBlks (rev 0) (rev w) (rev v) := by
    ext ⟨j, g⟩; fin_cases j <;> simp [zOfX, ofBlks, blk, v, w]
  have hz1_eq : zOfX x 1 = ofBlks (rev w) (rev 0) (rev u) := by
    ext ⟨j, g⟩; fin_cases j <;> simp [zOfX, ofBlks, blk, u, w]
  have hz2_eq : zOfX x 2 = ofBlks (rev v) (rev u) (rev 0) := by
    ext ⟨j, g⟩; fin_cases j <;> simp [zOfX, ofBlks, blk, u, v]
  rw [hz0_eq] at hz0_mem; rw [hz1_eq] at hz1_mem; rw [hz2_eq] at hz2_mem
  have hpi0_z0 := mem_im_hZ_pi0_of_mem_C_Z hz0_mem
  have hpi0_z1 := mem_im_hZ_pi0_of_mem_C_Z hz1_mem
  have hpi0_z2 := mem_im_hZ_pi0_of_mem_C_Z hz2_mem
  -- Every block u, v, w has EVEN weight!
  have hu_ev : Even (hammingNorm u) := by
    by_contra h; rw [Nat.not_even_iff_odd, odd_hammingNorm_iff_augV4_pi0] at h
    have haug := augV4_eq_zero_of_im_hZ_v4 ha0 hb0 hc0 hpi0_z2
    rw [h] at haug; exact one_ne_zero haug.2.1
  have hv_ev : Even (hammingNorm v) := by
    by_contra h; rw [Nat.not_even_iff_odd, odd_hammingNorm_iff_augV4_pi0] at h
    have haug := augV4_eq_zero_of_im_hZ_v4 ha0 hb0 hc0 hpi0_z2
    rw [h] at haug; exact one_ne_zero haug.1
  have hw_ev : Even (hammingNorm w) := by
    by_contra h; rw [Nat.not_even_iff_odd, odd_hammingNorm_iff_augV4_pi0] at h
    have haug := augV4_eq_zero_of_im_hZ_v4 ha0 hb0 hc0 hpi0_z0
    rw [h] at haug; exact one_ne_zero haug.2.1
  -- Algebraic H_Z x = 0 equations!
  rw [hZ_mulVec_eq_zero_iff] at hxZ'
  have hcu : toAlg c * toAlg u + toAlg a * toAlg w = 0 := by
    have := congrArg toAlg hxZ'.1
    simpa only [map_add, map_zero, toAlg_circMatrix_mulVec] using this
  have hcv : toAlg c * toAlg v + toAlg b * toAlg w = 0 := by
    have := congrArg toAlg hxZ'.2.1
    simpa only [map_add, map_zero, toAlg_circMatrix_mulVec] using this
  have hbu : toAlg b * toAlg u + toAlg a * toAlg v = 0 := by
    have := congrArg toAlg hxZ'.2.2
    simpa only [map_add, map_zero, toAlg_circMatrix_mulVec] using this
  -- Since pi1 a is a unit, pi1 x = (pi1 a * r, pi1 b * r, pi1 c * r)!
  let a1_inv : AddMonoidAlgebra GF4 V4 := augHom (pi1 (toAlg a)) • pi1 (toAlg a)
  have ha1_inv : pi1 (toAlg a) * a1_inv = 1 := mul_inv_v4_f4 ha1
  let r : AddMonoidAlgebra GF4 V4 := a1_inv * pi1 (toAlg u)
  have hu1 : pi1 (toAlg u) = pi1 (toAlg a) * r := by
    dsimp only [r]; rw [← mul_assoc, ha1_inv, one_mul]
  have hv1 : pi1 (toAlg v) = pi1 (toAlg b) * r := by
    have h := congrArg pi1 hbu; simp only [map_add, map_mul, map_zero] at h
    have h' : pi1 (toAlg a) * pi1 (toAlg v) = pi1 (toAlg b) * pi1 (toAlg u) := by
      calc pi1 (toAlg a) * pi1 (toAlg v)
          = (pi1 (toAlg b) * pi1 (toAlg u) + pi1 (toAlg b) * pi1 (toAlg u)) +
              pi1 (toAlg a) * pi1 (toAlg v) := by
            have h2 : ∀ z : AddMonoidAlgebra GF4 V4, z + z = 0 := fun z => by
              ext1
              exact Finsupp.ext fun g => CharTwo.add_self_eq_zero _
            rw [h2, zero_add]
        _ = pi1 (toAlg b) * pi1 (toAlg u) +
            (pi1 (toAlg b) * pi1 (toAlg u) + pi1 (toAlg a) * pi1 (toAlg v)) := by abel
        _ = pi1 (toAlg b) * pi1 (toAlg u) := by rw [h, add_zero]
    dsimp only [r]
    grind
  have hw1 : pi1 (toAlg w) = pi1 (toAlg c) * r := by
    have h := congrArg pi1 hcu; simp only [map_add, map_mul, map_zero] at h
    have h' : pi1 (toAlg a) * pi1 (toAlg w) = pi1 (toAlg c) * pi1 (toAlg u) := by
      calc pi1 (toAlg a) * pi1 (toAlg w)
          = (pi1 (toAlg c) * pi1 (toAlg u) + pi1 (toAlg c) * pi1 (toAlg u)) +
              pi1 (toAlg a) * pi1 (toAlg w) := by
            have h2 : ∀ z : AddMonoidAlgebra GF4 V4, z + z = 0 := fun z => by
              ext1
              exact Finsupp.ext fun g => CharTwo.add_self_eq_zero _
            rw [h2, zero_add]
        _ = pi1 (toAlg c) * pi1 (toAlg u) +
            (pi1 (toAlg c) * pi1 (toAlg u) + pi1 (toAlg a) * pi1 (toAlg w)) := by abel
        _ = pi1 (toAlg c) * pi1 (toAlg u) := by rw [h, add_zero]
    dsimp only [r]
    grind
  -- r ≠ 0 (else 3 ∣ hammingNorm x = 4!).
  have hsum_wt : hammingNorm u + hammingNorm v + hammingNorm w = 4 := by
    have hs := hammingNorm_eq_sum_blk x; rw [hwx] at hs; exact hs.symm
  have hr_ne : r ≠ 0 := by
    intro hr0
    rw [hr0, mul_zero] at hu1 hv1 hw1
    have d1 := three_dvd_hammingNorm_of_pi1_eq_zero hu1
    have d2 := three_dvd_hammingNorm_of_pi1_eq_zero hv1
    have d3 := three_dvd_hammingNorm_of_pi1_eq_zero hw1
    have dsum : 3 ∣ 4 := by rw [← hsum_wt]; exact dvd_add (dvd_add d1 d2) d3
    exact (by decide : ¬ (3 ∣ 4)) dsum
  have hu_ne : u ≠ 0 := fun h => hr_ne (by
    have h' : pi1 (toAlg a) * r = 0 := by rw [← hu1, h, map_zero, map_zero]
    calc r = (pi1 (toAlg a) * a1_inv) * r := by rw [ha1_inv, one_mul]
      _ = a1_inv * (pi1 (toAlg a) * r) := by ring
      _ = 0 := by rw [h', mul_zero])
  have hv_ne : v ≠ 0 := fun h => hr_ne (by
    let b1_inv : AddMonoidAlgebra GF4 V4 := augHom (pi1 (toAlg b)) • pi1 (toAlg b)
    have hb1_inv : pi1 (toAlg b) * b1_inv = 1 := mul_inv_v4_f4 hb1
    have h' : pi1 (toAlg b) * r = 0 := by rw [← hv1, h, map_zero, map_zero]
    calc r = (pi1 (toAlg b) * b1_inv) * r := by rw [hb1_inv, one_mul]
      _ = b1_inv * (pi1 (toAlg b) * r) := by ring
      _ = 0 := by rw [h', mul_zero])
  have hwu_pos : 0 < hammingNorm u :=
    Nat.pos_of_ne_zero (fun h => hu_ne (hammingNorm_eq_zero.1 h))
  have hwv_pos : 0 < hammingNorm v :=
    Nat.pos_of_ne_zero (fun h => hv_ne (hammingNorm_eq_zero.1 h))
  obtain ⟨mu, hmu⟩ := hu_ev; obtain ⟨mv, hmv⟩ := hv_ev; obtain ⟨mw, hmw⟩ := hw_ev
  have hwu2 : hammingNorm u = 2 := by omega
  have hwv2 : hammingNorm v = 2 := by omega
  have hww0 : w = 0 := hammingNorm_eq_zero.1 (by omega)
  have hcu0 : pi0 (toAlg c) * pi0 (toAlg u) = 0 := by
    have h := congrArg pi0 hcu
    simpa only [hww0, map_zero, map_add, map_mul, mul_zero, add_zero] using h
  have hcv0 : pi0 (toAlg c) * pi0 (toAlg v) = 0 := by
    have h := congrArg pi0 hcv
    simpa only [hww0, map_zero, map_add, map_mul, mul_zero, add_zero] using h
  have hbu0 : pi0 (toAlg b) * pi0 (toAlg u) + pi0 (toAlg a) * pi0 (toAlg v) = 0 := by
    have h := congrArg pi0 hbu
    simpa only [map_zero, map_add, map_mul] using h
  have hpi0_z0' : ∃ p q t : AddMonoidAlgebra F2 V4,
      (0 : AddMonoidAlgebra F2 V4) = pi0 (toAlg c) * p + pi0 (toAlg b) * t ∧
      (0 : AddMonoidAlgebra F2 V4) = pi0 (toAlg c) * q + pi0 (toAlg a) * t ∧
      pi0 (toAlg v) = pi0 (toAlg a) * p + pi0 (toAlg b) * q := by
    simpa only [hww0, map_zero] using hpi0_z0
  have hpi0_z2' : ∃ p q t : AddMonoidAlgebra F2 V4,
      pi0 (toAlg v) = pi0 (toAlg c) * p + pi0 (toAlg b) * t ∧
      pi0 (toAlg u) = pi0 (toAlg c) * q + pi0 (toAlg a) * t ∧
      (0 : AddMonoidAlgebra F2 V4) = pi0 (toAlg a) * p + pi0 (toAlg b) * q := by
    simpa only [map_zero] using hpi0_z2
  by_cases hr0 : augHom r = 0
  · exfalso
    exact contradiction_of_aug_r_zero_v4z3 ha0 hb0 hc0 hdet0 hb1 ha1_inv hu1 hv1
      hwu2 hwv2 hcu0 hbu0 hpi0_z0' hpi0_z2' hr0
  · exact zDistance_le_four_of_aug_r_ne_zero_v4z3 ha0 hb0 hc0 hdet0 hxNot hu1 hv1 hw1
      hwu2 hwv2 hww0 hcu0 hcv0 hbu0 hpi0_z0' hpi0_z1 hpi0_z2' hr0

/-- Theorem B2 (`e₀`-non-principal and `a₁, b₁` units ⇒ `d_Z ≤ d_X`): on `V₄ × ℤ₃`, whenever
the `𝔽₂[V₄]` projection is non-principal and `pi1 a, pi1 b` are units in `𝔽₄[V₄]`,
`(groupCode a b c).zDistance ≤ (groupCode a b c).xDistance`. -/
private theorem zDistance_le_xDistance_of_not_isPrincipalTriple_pi0_of_units_pi1_ab
    {a b c : V4Z3 → F2}
    (hnotP0 : ¬ IsPrincipalTriple (pi0 (toAlg a)) (pi0 (toAlg b)) (pi0 (toAlg c)))
    (ha1 : augHom (pi1 (toAlg a)) ≠ 0) (hb1 : augHom (pi1 (toAlg b)) ≠ 0) :
    (groupCode a b c).zDistance ≤ (groupCode a b c).xDistance := by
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
  cases hd : (groupCode a b c).xDistance with
  | top => exact le_top
  | coe d =>
    by_cases h3 : d ≤ 3
    · rw [← hd]
      exact zDistance_le_xDistance_of_xDistance_le_three (by rw [hd]; exact_mod_cast h3)
    by_cases hodd : Odd d
    · rw [← hd]
      exact zDistance_le_xDistance_of_aug_eq_zero_of_xDistance_odd
        (by rw [augAlg_eq_augV4_pi0, ha0]) (by rw [augAlg_eq_augV4_pi0, hb0])
        (by rw [augAlg_eq_augV4_pi0, hc0]) hd hodd
    by_cases h6 : 6 ≤ d
    · have hdz6 : (groupCode a b c).zDistance ≤ (Fintype.card V4Z3 / 2 : ℕ) := by
        have hnotP_proj : ¬ IsPrincipalTriple (toAlg (projOdd a)) (toAlg (projOdd b))
            (toAlg (projOdd c)) := by
          simpa only [pi0_toAlg_eq_toAlg_projOdd] using hnotP0
        exact zDistance_le_half_card_of_elemProdCyclic_prod_odd_of_proj_not_isPrincipalTriple
          (E := ZMod 2) (C := ZMod 2) (G₂ := ZMod 3)
          (fun x => by revert x; decide) (e := 1) (fun y => by revert y; decide)
          (by decide) hnotP_proj
      have hcard6 : Fintype.card V4Z3 / 2 = 6 := by decide
      rw [hcard6] at hdz6
      exact hdz6.trans (by exact_mod_cast h6)
    -- Remaining case: d = 4!
    have hd4 : d = 4 := by
      have hev : Even d := Nat.not_odd_iff_even.1 hodd
      obtain ⟨m, hm⟩ := hev
      omega
    subst hd4
    -- Extract a weight-4 X-logical x ∈ C_Z^⊥ \ C_X.
    have hex : ∃ x : Fin 3 × V4Z3 → F2,
        x ∈ (groupCode a b c).C_Z.dual ∧ x ∉ (groupCode a b c).C_X ∧ hammingNorm x = 4 := by
      by_contra hnone; push Not at hnone
      have hge : ((5 : ℕ) : ℕ∞) ≤ (groupCode a b c).xDistance := by
        rw [CSSCode.xDistance, le_iInf_iff]
        rintro ⟨x, hx, hnot⟩
        have hle := CSSCode.xDistance_le hx hnot
        rw [hd] at hle
        have h4 : 4 ≤ hammingNorm x := by exact_mod_cast hle
        have hne : hammingNorm x ≠ 4 := hnone x hx hnot
        exact_mod_cast (by omega : 5 ≤ hammingNorm x)
      rw [hd] at hge
      have : 5 ≤ 4 := by exact_mod_cast hge
      omega
    obtain ⟨x, hxZ, hxNot, hwx⟩ := hex
    have hxZ' : hZ (circMatrix a) (circMatrix b) (circMatrix c) *ᵥ x = 0 := by
      simpa [groupCode, code, CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator,
        LinearCode.mem_ofCheck] using hxZ
    have hmemX : ∀ j : Fin 3, zOfX x j ∈ (groupCode a b c).C_X.dual := fun j => by
      rw [groupCode, code, CSSCode.ofCheck_C_X, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
      exact hX_mulVec_zOfX a b c hxZ' j
    by_cases hallZ : zOfX x 0 ∈ (groupCode a b c).C_Z ∧ zOfX x 1 ∈ (groupCode a b c).C_Z ∧
        zOfX x 2 ∈ (groupCode a b c).C_Z
    · rcases hallZ with ⟨hz0_mem, hz1_mem, hz2_mem⟩
      exact zDistance_le_four_of_weight_four_xLogical_units_pi1_ab ha0 hb0 hc0 hdet0 ha1 hb1
        hxZ' hxNot hwx hz0_mem hz1_mem hz2_mem
    · push Not at hallZ
      have hbound : ∀ j : Fin 3, zOfX x j ∉ (groupCode a b c).C_Z →
          (groupCode a b c).zDistance ≤ 4 := fun j hjnot => by
        have hle := CSSCode.zDistance_le (hmemX j) hjnot
        have hw := hammingNorm_zOfX_add x j
        have hwle : hammingNorm (zOfX x j) ≤ 4 := by omega
        exact hle.trans (by exact_mod_cast hwle)
      by_cases h0 : zOfX x 0 ∈ (groupCode a b c).C_Z
      · by_cases h1 : zOfX x 1 ∈ (groupCode a b c).C_Z
        · exact hbound 2 (hallZ h0 h1)
        · exact hbound 1 h1
      · exact hbound 0 h0

/-- Menon et al. (arXiv:2508.10714v2) Theorem `thm::dzdx` (`d_Z ≤ d_X`) on
`V₄ × ℤ₃ = (ℤ₂ × ℤ₂) × ℤ₃` (`|G| = 12`, `36` qubits). -/
theorem zDistance_le_xDistance_v4z3 (a b c : (ZMod 2 × ZMod 2) × ZMod 3 → F2) :
    (groupCode a b c).zDistance ≤ (groupCode a b c).xDistance := by
  by_cases h3 : (groupCode a b c).xDistance ≤ 3
  · exact zDistance_le_xDistance_of_xDistance_le_three h3
  have h4le : (4 : ℕ∞) ≤ (groupCode a b c).xDistance := by
    cases hd : (groupCode a b c).xDistance with
    | top => exact le_top
    | coe d =>
      rw [hd] at h3
      have : ¬ d ≤ 3 := fun h => h3 (by exact_mod_cast h)
      exact_mod_cast (by omega : 4 ≤ d)
  by_cases hP1 : IsPrincipalTriple (pi1 (toAlg a)) (pi1 (toAlg b)) (pi1 (toAlg c))
  · by_cases hP0 : IsPrincipalTriple (pi0 (toAlg a)) (pi0 (toAlg b)) (pi0 (toAlg c))
    · exact zDistance_le_xDistance_of_isPrincipalTriple (isPrincipalTriple_of_pi0_of_pi1 hP0 hP1)
    · -- e0 non-principal: split by how many of {pi1 a, pi1 b, pi1 c} lie in m1!
      by_cases ha1 : augHom (pi1 (toAlg a)) = 0
      · by_cases hb1 : augHom (pi1 (toAlg b)) = 0
        · rw [← zDistance_groupCode_swap12, ← zDistance_groupCode_swap01,
            ← xDistance_groupCode_swap12, ← xDistance_groupCode_swap01]
          have hP0' : ¬ IsPrincipalTriple (pi0 (toAlg c)) (pi0 (toAlg a)) (pi0 (toAlg b)) := by
            rintro ⟨g, c', a', b', w, u, v, hc', ha', hb', hbez⟩
            exact hP0 ⟨g, a', b', c', u, v, w, ha', hb', hc', by rw [← hbez]; ring⟩
          have h4le' : (4 : ℕ∞) ≤ (groupCode c a b).xDistance := by
            rw [xDistance_groupCode_swap01, xDistance_groupCode_swap12]; exact h4le
          exact (zDistance_le_four_of_not_isPrincipalTriple_pi0_of_aug_pi1_bc hP0' ha1 hb1).trans
            h4le'
        · by_cases hc1 : augHom (pi1 (toAlg c)) = 0
          · rw [← zDistance_groupCode_swap01, ← xDistance_groupCode_swap01]
            have hP0' : ¬ IsPrincipalTriple (pi0 (toAlg b)) (pi0 (toAlg a)) (pi0 (toAlg c)) := by
              rintro ⟨g, b', a', c', v, u, w, hb', ha', hc', hbez⟩
              exact hP0 ⟨g, a', b', c', u, v, w, ha', hb', hc', by rw [← hbez]; ring⟩
            have h4le' : (4 : ℕ∞) ≤ (groupCode b a c).xDistance := by
              rw [xDistance_groupCode_swap01]; exact h4le
            exact (zDistance_le_four_of_not_isPrincipalTriple_pi0_of_aug_pi1_bc hP0' ha1 hc1).trans
              h4le'
          · -- pi1 b, pi1 c are units!
            rw [← zDistance_groupCode_swap01, ← zDistance_groupCode_swap12,
              ← xDistance_groupCode_swap01, ← xDistance_groupCode_swap12]
            have hP0' : ¬ IsPrincipalTriple (pi0 (toAlg b)) (pi0 (toAlg c)) (pi0 (toAlg a)) := by
              rintro ⟨g, b', c', a', v, w, u, hb', hc', ha', hbez⟩
              exact hP0 ⟨g, a', b', c', u, v, w, ha', hb', hc', by rw [← hbez]; ring⟩
            exact zDistance_le_xDistance_of_not_isPrincipalTriple_pi0_of_units_pi1_ab hP0' hb1 hc1
      · by_cases hb1 : augHom (pi1 (toAlg b)) = 0
        · by_cases hc1 : augHom (pi1 (toAlg c)) = 0
          · exact (zDistance_le_four_of_not_isPrincipalTriple_pi0_of_aug_pi1_bc hP0 hb1 hc1).trans
              h4le
          · -- pi1 a, pi1 c are units!
            rw [← zDistance_groupCode_swap12, ← xDistance_groupCode_swap12]
            have hP0' : ¬ IsPrincipalTriple (pi0 (toAlg a)) (pi0 (toAlg c)) (pi0 (toAlg b)) := by
              rintro ⟨g, a', c', b', u, w, v, ha', hc', hb', hbez⟩
              exact hP0 ⟨g, a', b', c', u, v, w, ha', hb', hc', by rw [← hbez]; ring⟩
            exact zDistance_le_xDistance_of_not_isPrincipalTriple_pi0_of_units_pi1_ab hP0' ha1 hc1
        · exact zDistance_le_xDistance_of_not_isPrincipalTriple_pi0_of_units_pi1_ab hP0 ha1 hb1
  · exact (zDistance_le_four_of_not_isPrincipalTriple_pi1 hP1).trans h4le

/-- On `V₄ × ℤ₃ = (ℤ₂ × ℤ₂) × ℤ₃`, the overall distance of every tricycle code equals `d_Z`. -/
theorem distance_toStabCode_eq_zDistance_v4z3 (a b c : (ZMod 2 × ZMod 2) × ZMod 3 → F2) :
    (groupCode a b c).toStabCode.distance = (groupCode a b c).zDistance := by
  rw [CSSCode.distance_toStabCode, min_eq_right (zDistance_le_xDistance_v4z3 a b c)]

/-- `d_Z ≤ d_X` on `ℤ₂ × ℤ₂ × ℤ₃` (right-associated product). -/
theorem zDistance_le_xDistance_z2_z2_z3 (a b c : ZMod 2 × ZMod 2 × ZMod 3 → F2) :
    (groupCode a b c).zDistance ≤ (groupCode a b c).xDistance := by
  let e : (ZMod 2 × ZMod 2) × ZMod 3 ≃+ ZMod 2 × ZMod 2 × ZMod 3 :=
    { toFun := fun ⟨⟨x, y⟩, z⟩ => (x, y, z)
      invFun := fun ⟨x, y, z⟩ => ((x, y), z)
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl
      map_add' := fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ => rfl }
  exact zDistance_le_xDistance_of_addEquiv e a b c
    (zDistance_le_xDistance_v4z3 (a ∘ e) (b ∘ e) (c ∘ e))

/-- On `ℤ₂ × ℤ₂ × ℤ₃`, the overall distance of every tricycle code equals `d_Z`. -/
theorem distance_toStabCode_eq_zDistance_z2_z2_z3 (a b c : ZMod 2 × ZMod 2 × ZMod 3 → F2) :
    (groupCode a b c).toStabCode.distance = (groupCode a b c).zDistance := by
  rw [CSSCode.distance_toStabCode, min_eq_right (zDistance_le_xDistance_z2_z2_z3 a b c)]

end TheoremB2

end Tricycle
