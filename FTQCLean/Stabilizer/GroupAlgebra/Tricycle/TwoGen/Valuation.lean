/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.GroupAlgebra.Tricycle.TwoGen.Basis

/-!
# Valuations in the two cyclic quotients

A weighted-order argument comparing the valuations of an element in the two cyclic quotients of
`𝔽₂[ℤ_{2^r} × ℤ_{2^s}]`.
-/

open Finset Matrix

namespace Tricycle

section TwoGenTwoGroup

/-- Newton-weight valuation theorem: on `ZMod (2 ^ r) × ZMod (2 ^ s)` (`r, s ≥ 1`), if
`f (0, 0) = 0` (`augAlg = 0`) and `uvEquiv r s f * uvEquiv r s g = normSnd r s`, then
`valSnd f * 2 ^ r < valFst f * 2 ^ s`. -/
theorem valSnd_mul_lt_valFst_mul_of_normSnd_mem_ideal {r s : ℕ}
    [NeZero (2 ^ r)] [NeZero (2 ^ s)] (hr : 1 ≤ r) (hs : 1 ≤ s)
    {f g : Fin (2 ^ r) × Fin (2 ^ s) → F2}
    (hf0 : f (⟨0, Nat.pow_pos (by omega)⟩, ⟨0, Nat.pow_pos (by omega)⟩) = 0)
    (hmul : uvEquiv r s f * uvEquiv r s g = normSnd r s) :
    valSnd f * 2 ^ r < valFst f * 2 ^ s := by
  let M := 2 ^ r
  let N := 2 ^ s
  have hMpos : 0 < M := Nat.pow_pos (by omega)
  have hNpos : 0 < N := Nat.pow_pos (by omega)
  have hN2 : 2 ≤ N := by
    have : 2 ^ 1 ≤ 2 ^ s := Nat.pow_le_pow_right (by omega) hs
    simpa [N] using this
  have hcoeff : ∀ p : Fin M × Fin N,
      (∑ q : Fin M × Fin N,
        if h : q.1.val ≤ p.1.val ∧ q.2.val ≤ p.2.val then
          f q * g (⟨p.1.val - q.1.val, by omega⟩, ⟨p.2.val - q.2.val, by omega⟩)
        else 0) = if p.1.val = 0 ∧ p.2.val = N - 1 then 1 else 0 := by
    intro p
    rw [uvEquiv_mul_eq, normSnd_eq_uvEquiv] at hmul
    exact congrFun ((uvEquiv r s).injective hmul) p
  let wt : Fin M × Fin N → ℕ := fun p => N * p.1.val + M * p.2.val
  let fstVal : Fin M × Fin N → ℕ := fun p => p.1.val
  let Sf := Finset.univ.filter fun p : Fin M × Fin N => f p ≠ 0
  let Sg := Finset.univ.filter fun p : Fin M × Fin N => g p ≠ 0
  have htop := hcoeff (⟨0, hMpos⟩, ⟨N - 1, by omega⟩)
  simp only [true_and, ↓reduceIte] at htop
  have hex_top : ∃ q : Fin M × Fin N,
      q.1.val ≤ 0 ∧ q.2.val ≤ N - 1 ∧
      f q * g (⟨0 - q.1.val, by omega⟩, ⟨N - 1 - q.2.val, by omega⟩) ≠ 0 := by
    by_contra hall; push Not at hall
    have h0 : (∑ q : Fin M × Fin N,
        if h : q.1.val ≤ 0 ∧ q.2.val ≤ N - 1 then
          f q * g (⟨0 - q.1.val, by omega⟩, ⟨N - 1 - q.2.val, by omega⟩)
        else 0) = 0 := Finset.sum_eq_zero fun q _ => by
      split_ifs with h
      · exact hall q h.1 h.2
      · rfl
    rw [h0] at htop; exact zero_ne_one htop
  obtain ⟨q1, hq1_1, hq1_2, hprod1⟩ := hex_top
  let q2 : Fin M × Fin N := (⟨0 - q1.1.val, by omega⟩, ⟨N - 1 - q1.2.val, by omega⟩)
  have hq1Sf : q1 ∈ Sf := Finset.mem_filter.2 ⟨Finset.mem_univ _, left_ne_zero_of_mul hprod1⟩
  have hq2Sg : q2 ∈ Sg := Finset.mem_filter.2 ⟨Finset.mem_univ _, right_ne_zero_of_mul hprod1⟩
  have hSf_ne : Sf.Nonempty := ⟨q1, hq1Sf⟩
  have hSg_ne : Sg.Nonempty := ⟨q2, hq2Sg⟩
  let df := (Sf.image wt).min' (hSf_ne.image wt)
  let dg := (Sg.image wt).min' (hSg_ne.image wt)
  have hdf_le : ∀ p ∈ Sf, df ≤ wt p := fun p hp =>
    Finset.min'_le _ _ (Finset.mem_image_of_mem wt hp)
  have hdg_le : ∀ p ∈ Sg, dg ≤ wt p := fun p hp =>
    Finset.min'_le _ _ (Finset.mem_image_of_mem wt hp)
  have hsum_lt : df + dg < M * N := by
    have h1 := hdf_le q1 hq1Sf
    have h2 := hdg_le q2 hq2Sg
    have hw12 : wt q1 + wt q2 = M * (N - 1) := by
      dsimp only [wt, q2]
      have hq10 : q1.1.val = 0 := by omega
      rw [hq10]; simp only [mul_zero, zero_add, Nat.sub_zero]
      rw [← mul_add, Nat.add_sub_of_le hq1_2]
    have hlt : M * (N - 1) < M * N := Nat.mul_lt_mul_of_pos_left (by omega) hMpos
    omega
  let Mf := Sf.filter fun p => wt p = df
  let Mg := Sg.filter fun p => wt p = dg
  have hMf_ne : Mf.Nonempty := by
    obtain ⟨p, hp, hwp⟩ := Finset.mem_image.1 (Finset.min'_mem _ (hSf_ne.image wt))
    exact ⟨p, Finset.mem_filter.2 ⟨hp, hwp⟩⟩
  have hMg_ne : Mg.Nonempty := by
    obtain ⟨p, hp, hwp⟩ := Finset.mem_image.1 (Finset.min'_mem _ (hSg_ne.image wt))
    exact ⟨p, Finset.mem_filter.2 ⟨hp, hwp⟩⟩
  obtain ⟨pA, hpA_Mf, hpA_i⟩ := Finset.mem_image.1
    (Finset.max'_mem (Mf.image fstVal) (hMf_ne.image fstVal))
  obtain ⟨pB, hpB_Mg, hpB_i⟩ := Finset.mem_image.1
    (Finset.max'_mem (Mg.image fstVal) (hMg_ne.image fstVal))
  have hpA_Sf : pA ∈ Sf := (Finset.mem_filter.1 hpA_Mf).1
  have hpA_wt : wt pA = df := (Finset.mem_filter.1 hpA_Mf).2
  have hpB_Sg : pB ∈ Sg := (Finset.mem_filter.1 hpB_Mg).1
  have hpB_wt : wt pB = dg := (Finset.mem_filter.1 hpB_Mg).2
  have hpA_max : ∀ p ∈ Mf, p.1.val ≤ pA.1.val := fun p hp => by
    change fstVal p ≤ fstVal pA
    rw [hpA_i]; exact Finset.le_max' _ _ (Finset.mem_image_of_mem fstVal hp)
  have hpB_max : ∀ p ∈ Mg, p.1.val ≤ pB.1.val := fun p hp => by
    change fstVal p ≤ fstVal pB
    rw [hpB_i]; exact Finset.le_max' _ _ (Finset.mem_image_of_mem fstVal hp)
  have hiAB : pA.1.val + pB.1.val < M := by
    have hmul_lt : N * (pA.1.val + pB.1.val) < N * M := by
      have : N * (pA.1.val + pB.1.val) ≤ wt pA + wt pB := by dsimp only [wt]; ring_nf; omega
      rw [hpA_wt, hpB_wt] at this
      have hcomm : N * M = M * N := mul_comm N M
      omega
    exact Nat.lt_of_mul_lt_mul_left hmul_lt
  have hjAB : pA.2.val + pB.2.val < N := by
    have hmul_lt : M * (pA.2.val + pB.2.val) < M * N := by
      have : M * (pA.2.val + pB.2.val) ≤ wt pA + wt pB := by dsimp only [wt]; ring_nf; omega
      rw [hpA_wt, hpB_wt] at this; omega
    exact Nat.lt_of_mul_lt_mul_left hmul_lt
  let p0 : Fin M × Fin N := (⟨pA.1.val + pB.1.val, hiAB⟩, ⟨pA.2.val + pB.2.val, hjAB⟩)
  have hp0_eq := hcoeff p0
  have hlhs_one : (∑ q : Fin M × Fin N,
      if h : q.1.val ≤ p0.1.val ∧ q.2.val ≤ p0.2.val then
        f q * g (⟨p0.1.val - q.1.val, by omega⟩, ⟨p0.2.val - q.2.val, by omega⟩)
      else 0) = 1 := by
    rw [Finset.sum_eq_single pA]
    · have hcond : pA.1.val ≤ p0.1.val ∧ pA.2.val ≤ p0.2.val :=
        ⟨by dsimp [p0]; omega, by dsimp [p0]; omega⟩
      split_ifs
      have hsub : (⟨p0.1.val - pA.1.val, by omega⟩, ⟨p0.2.val - pA.2.val, by omega⟩) = pB := by
        ext <;> dsimp [p0] <;> omega
      rw [hsub]
      have hf1 : f pA = 1 := (F2.eq_zero_or_eq_one _).resolve_left (Finset.mem_filter.1 hpA_Sf).2
      have hg1 : g pB = 1 := (F2.eq_zero_or_eq_one _).resolve_left (Finset.mem_filter.1 hpB_Sg).2
      rw [hf1, hg1, mul_one]
    · intro q _ hqne
      split_ifs with h
      · by_contra hnz
        let q' : Fin M × Fin N := (⟨p0.1.val - q.1.val, by omega⟩, ⟨p0.2.val - q.2.val, by omega⟩)
        have hqSf : q ∈ Sf := Finset.mem_filter.2 ⟨Finset.mem_univ _, left_ne_zero_of_mul hnz⟩
        have hq'Sg : q' ∈ Sg := Finset.mem_filter.2 ⟨Finset.mem_univ _, right_ne_zero_of_mul hnz⟩
        have hwt_sum : wt q + wt q' = df + dg := by
          rw [← hpA_wt, ← hpB_wt]
          dsimp only [p0] at h
          dsimp only [wt, q', p0]
          have h1 : q.1.val + (pA.1.val + pB.1.val - q.1.val) = pA.1.val + pB.1.val := by omega
          have h2 : q.2.val + (pA.2.val + pB.2.val - q.2.val) = pA.2.val + pB.2.val := by omega
          grind
        have hq_df : wt q = df := by have := hdf_le q hqSf; have := hdg_le q' hq'Sg; omega
        have hq'_dg : wt q' = dg := by have := hdf_le q hqSf; have := hdg_le q' hq'Sg; omega
        have hq1_le : q.1.val ≤ pA.1.val := hpA_max q (Finset.mem_filter.2 ⟨hqSf, hq_df⟩)
        have hq'1_le : q'.1.val ≤ pB.1.val := hpB_max q' (Finset.mem_filter.2 ⟨hq'Sg, hq'_dg⟩)
        have hq1_eq : q.1.val = pA.1.val := by dsimp [q', p0] at hq'1_le; omega
        have hq2_eq : q.2.val = pA.2.val := by
          have hmul_eq : M * q.2.val = M * pA.2.val := by
            have := hq_df.trans hpA_wt.symm
            dsimp only [wt] at this; rw [hq1_eq] at this; omega
          exact Nat.eq_of_mul_eq_mul_left hMpos hmul_eq
        exact hqne (Prod.ext (Fin.ext hq1_eq) (Fin.ext hq2_eq))
      · rfl
    · simp
  rw [hlhs_one] at hp0_eq
  have hp0_is_top : p0.1.val = 0 ∧ p0.2.val = N - 1 := by
    by_contra hnot; simp only [hnot, ↓reduceIte] at hp0_eq; exact one_ne_zero hp0_eq
  have hpA1 : pA.1.val = 0 := by dsimp [p0] at hp0_is_top; omega
  have hpA_fst : pA.1 = ⟨0, hMpos⟩ := Fin.ext hpA1
  have hvs_le : valSnd f ≤ pA.2.val := by
    apply valSnd_le_of_ne_zero
    rw [← hpA_fst]
    exact (Finset.mem_filter.1 hpA_Sf).2
  have hdf_eq : df = M * pA.2.val := by rw [← hpA_wt]; dsimp only [wt]; rw [hpA1]; simp
  have _ := hr
  by_cases hvf : valFst f < M
  · let pF : Fin M × Fin N := (⟨valFst f, hvf⟩, ⟨0, hNpos⟩)
    have hpF_nz : f pF ≠ 0 := valFst_spec hvf
    have hpF_Sf : pF ∈ Sf := Finset.mem_filter.2 ⟨Finset.mem_univ _, hpF_nz⟩
    have hvf_pos : 1 ≤ valFst f := by
      by_contra h0
      have hvf0 : valFst f = 0 := by omega
      have hpF0 : pF = (⟨0, hMpos⟩, ⟨0, hNpos⟩) := Prod.ext (Fin.ext hvf0) rfl
      rw [hpF0, hf0] at hpF_nz; exact hpF_nz rfl
    have hdf_le_pF : df ≤ N * valFst f := by
      have := hdf_le pF hpF_Sf; simpa [wt, pF] using this
    by_contra hge
    change ¬ valSnd f * M < valFst f * N at hge
    have hwt_pF : wt pF = df := by
      have h1 : valSnd f * M ≤ pA.2.val * M := Nat.mul_le_mul_right M hvs_le
      have h2 : pA.2.val * M = df := by rw [hdf_eq, mul_comm]
      have h3 : wt pF = valFst f * N := by dsimp [wt, pF]; ring
      have h4 : N * valFst f = valFst f * N := mul_comm _ _
      omega
    have hpF_le := hpA_max pF (Finset.mem_filter.2 ⟨hpF_Sf, hwt_pF⟩)
    dsimp only [pF] at hpF_le
    omega
  · have hvf_eq : valFst f = M := by have := valFst_le f; omega
    rw [hvf_eq]
    have hvs_lt : valSnd f < N := lt_of_le_of_lt hvs_le pA.2.isLt
    change valSnd f * M < M * N
    rw [mul_comm M N]
    exact Nat.mul_lt_mul_of_pos_right hvs_lt hMpos

theorem valFst_le_implies_piFst_dvd {r s : ℕ} [NeZero (2 ^ r)] [NeZero (2 ^ s)]
    {f g : Fin (2 ^ r) × Fin (2 ^ s) → F2} (hle : valFst f ≤ valFst g) :
    let π := AddMonoidAlgebra.mapDomainRingHom F2
      (AddMonoidHom.fst (ZMod (2 ^ r)) (ZMod (2 ^ s)))
    ∃ q : AddMonoidAlgebra F2 (ZMod (2 ^ r)), π (uvEquiv r s g) = π (uvEquiv r s f) * q := by
  intro π
  let uC : AddMonoidAlgebra F2 (ZMod (2 ^ r)) := 1 + AddMonoidAlgebra.single (1 : ZMod (2 ^ r)) 1
  have hπu : π (uGen F2 r s) = uC := by
    dsimp only [π, uGen, uC]
    rw [map_add, map_one, AddMonoidAlgebra.mapDomainRingHom_apply,
      AddMonoidAlgebra.mapDomain_single]
    rfl
  have hπv : π (vGen F2 r s) = 0 := by
    dsimp only [π, vGen]
    rw [map_add, map_one, AddMonoidAlgebra.mapDomainRingHom_apply,
      AddMonoidAlgebra.mapDomain_single]
    change 1 + AddMonoidAlgebra.single (0 : ZMod (2 ^ r)) (1 : F2) = 0
    rw [← AddMonoidAlgebra.one_def]
    exact add_self_addMonoidAlgebra _
  have hπ_smul : ∀ (c : F2) (z : AddMonoidAlgebra F2 (Pab r s)), π (c • z) = c • π z :=
    fun c z => by
    rcases F2.eq_zero_or_eq_one c with rfl | rfl <;> simp
  have hπ_eval : ∀ h : Fin (2 ^ r) × Fin (2 ^ s) → F2,
      π (uvEquiv r s h) = ∑ i : Fin (2 ^ r),
        h (i, ⟨0, Nat.pow_pos (by omega)⟩) • uC ^ i.val := fun h => by
    change π (∑ p : Fin (2 ^ r) × Fin (2 ^ s),
      h p • ((uGen F2 r s) ^ p.1.val * (vGen F2 r s) ^ p.2.val)) = _
    rw [map_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single (⟨0, Nat.pow_pos (by omega)⟩ : Fin (2 ^ s))]
    · rw [hπ_smul, map_mul, map_pow, map_pow, hπu, hπv, pow_zero, mul_one]
    · intro j _ hj
      have hj0 : j.val ≠ 0 := fun h0 => hj (Fin.ext h0)
      rw [hπ_smul, map_mul, map_pow, map_pow, hπv, zero_pow hj0, mul_zero, smul_zero]
    · simp
  rw [hπ_eval f, hπ_eval g]
  by_cases hlt : valFst f < 2 ^ r
  · let k := valFst f
    have hfactor : ∀ h : Fin (2 ^ r) × Fin (2 ^ s) → F2, k ≤ valFst h →
        ∑ i : Fin (2 ^ r), h (i, ⟨0, Nat.pow_pos (by omega)⟩) • uC ^ i.val =
          uC ^ k * ∑ i : Fin (2 ^ r),
            if k ≤ i.val then h (i, ⟨0, Nat.pow_pos (by omega)⟩) • uC ^ (i.val - k) else 0 := by
      intro h hk
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with hi
      · rw [mul_smul_comm, ← pow_add, Nat.add_sub_of_le hi]
      · have hzero : h (i, ⟨0, Nat.pow_pos (by omega)⟩) = 0 :=
          coeff_zero_of_lt_valFst h (by omega)
        rw [hzero, zero_smul, mul_zero]
    let uf : AddMonoidAlgebra F2 (ZMod (2 ^ r)) :=
      ∑ i : Fin (2 ^ r),
        if k ≤ i.val then f (i, ⟨0, Nat.pow_pos (by omega)⟩) • uC ^ (i.val - k) else 0
    let ug : AddMonoidAlgebra F2 (ZMod (2 ^ r)) :=
      ∑ i : Fin (2 ^ r),
        if k ≤ i.val then g (i, ⟨0, Nat.pow_pos (by omega)⟩) • uC ^ (i.val - k) else 0
    have haug_uC : augAlg uC = 0 := by
      dsimp only [uC]; rw [augAlg_add, augAlg_one, augAlg_single]; decide
    have haug_uf : augAlg uf = 1 := by
      dsimp only [uf]
      rw [augAlg_sum, Finset.sum_eq_single (⟨k, hlt⟩ : Fin (2 ^ r))]
      · simp only [le_refl, ↓reduceIte, Nat.sub_self, pow_zero]
        have hf1 : f (⟨k, hlt⟩, ⟨0, Nat.pow_pos (by omega)⟩) = 1 :=
          (F2.eq_zero_or_eq_one _).resolve_left (valFst_spec hlt)
        rw [hf1, one_smul, augAlg_one]
      · intro i _ hi
        split_ifs with hki
        · have hne : i.val - k ≠ 0 := fun h0 => hi (Fin.ext (show i.val = k by omega))
          rw [augAlg_smul, augAlg_pow, haug_uC, zero_pow hne, mul_zero]
        · rw [augAlg_zero]
      · simp
    have hexp : ∀ x : ZMod (2 ^ r), (2 ^ r) • x = 0 := fun x => by
      rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    obtain ⟨ui, hui⟩ := isUnit_iff_exists_inv.1 (isUnit_of_augAlg_eq_one_twoGroup hexp haug_uf)
    refine ⟨ui * ug, ?_⟩
    rw [hfactor f le_rfl, hfactor g hle]
    calc uC ^ k * ug = uC ^ k * ((uf * ui) * ug) := by rw [hui, one_mul]
      _ = uC ^ k * uf * (ui * ug) := by ring
  · have hfg : valFst g = 2 ^ r := by have := valFst_le g; omega
    refine ⟨0, ?_⟩
    rw [mul_zero]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [coeff_zero_of_lt_valFst g (by rw [hfg]; exact i.isLt), zero_smul]

theorem normSnd_mul_eq_zero_iff_piFst_eq_zero {r s : ℕ}
    [NeZero (2 ^ r)] [NeZero (2 ^ s)] (q : Pab r s → F2) :
    let π := AddMonoidAlgebra.mapDomainRingHom F2
      (AddMonoidHom.fst (ZMod (2 ^ r)) (ZMod (2 ^ s)))
    normSnd r s * toAlg q = 0 ↔ π (toAlg q) = 0 := by
  intro π
  have hcoeff : ∀ (x : ZMod (2 ^ r)) (y : ZMod (2 ^ s)),
      (normSnd r s * toAlg q).coeff (x, y) = (π (toAlg q)).coeff x := by
    intro x y
    dsimp only [normSnd]
    rw [Finset.sum_mul, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    have hterm : ∀ t : ZMod (2 ^ s),
        (AddMonoidAlgebra.single ((0 : ZMod (2 ^ r)), t) (1 : F2) * toAlg q).coeff (x, y) =
          q (x, y - t) := fun t => by
      have hq := AddMonoidAlgebra.sum_coeff_single (toAlg q)
      rw [Finsupp.sum_fintype _ _ (fun _ => by simp)] at hq
      conv_lhs =>
        rw [← hq, Finset.mul_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      rw [Finset.sum_eq_single (x, y - t)]
      · rw [AddMonoidAlgebra.single_mul_single, one_mul, coeff_toAlg]
        have hsum : ((0 : ZMod (2 ^ r)), t) + (x, y - t) = (x, y) := by ext <;> simp
        rw [hsum, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
      · intro p _ hp
        rw [AddMonoidAlgebra.single_mul_single, one_mul, AddMonoidAlgebra.coeff_single]
        have hne : ((0 : ZMod (2 ^ r)), t) + p ≠ (x, y) := fun h => hp (by
          ext
          · have := congrArg Prod.fst h; simpa using this
          · have := congrArg Prod.snd h; dsimp at this; exact eq_sub_of_add_eq' this)
        exact Finsupp.single_eq_of_ne hne.symm
      · simp
    simp_rw [hterm]
    have hπ : (π (toAlg q)).coeff x = ∑ t : ZMod (2 ^ s), q (x, t) := by
      have hq := AddMonoidAlgebra.sum_coeff_single (toAlg q)
      rw [Finsupp.sum_fintype _ _ (fun _ => by simp)] at hq
      conv_lhs =>
        rw [← hq, map_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
          Fintype.sum_prod_type]
      rw [Finset.sum_eq_single x]
      · refine Finset.sum_congr rfl fun t _ => ?_
        dsimp only [π]
        rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single,
          AddMonoidAlgebra.coeff_single, coeff_toAlg]
        exact Finsupp.single_eq_same
      · intro x' _ hx'
        refine Finset.sum_eq_zero fun t _ => ?_
        dsimp only [π]
        rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single,
          AddMonoidAlgebra.coeff_single]
        exact Finsupp.single_eq_of_ne hx'.symm
      · simp
    rw [hπ]
    exact Fintype.sum_equiv (Equiv.subLeft y) (fun t => q (x, y - t)) (fun t => q (x, t))
      (fun _ => rfl)
  constructor
  · intro h0; ext x
    rw [← hcoeff x 0, h0, AddMonoidAlgebra.coeff_zero, AddMonoidAlgebra.coeff_zero]; rfl
  · intro h0; ext ⟨x, y⟩
    rw [hcoeff x y, h0, AddMonoidAlgebra.coeff_zero, AddMonoidAlgebra.coeff_zero]; rfl

theorem piFst_socleAlg_zero {r s : ℕ} [NeZero (2 ^ r)] [NeZero (2 ^ s)] (hs : 1 ≤ s) :
    AddMonoidAlgebra.mapDomainRingHom F2 (AddMonoidHom.fst (ZMod (2 ^ r)) (ZMod (2 ^ s)))
      (socleAlg (Pab r s)) = 0 := by
  have hsoc : socleAlg (Pab r s) = ∑ g : Pab r s, AddMonoidAlgebra.single g (1 : F2) := by
    have h := AddMonoidAlgebra.sum_coeff_single (socleAlg (Pab r s))
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp)] at h
    conv_lhs => rw [← h]
    exact Finset.sum_congr rfl fun g _ => by rw [coeff_socleAlg]
  rw [hsoc, map_sum, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun x _ => ?_
  simp only [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]
  change (∑ _y : ZMod (2 ^ s), AddMonoidAlgebra.single x (1 : F2)) = 0
  rw [Finset.sum_const, Finset.card_univ, ZMod.card]
  have hpow : 2 ^ s = 2 ^ (s - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel hs]
  rw [hpow, mul_nsmul', two_nsmul, add_self_addMonoidAlgebra, smul_zero]

end TwoGenTwoGroup

end Tricycle
