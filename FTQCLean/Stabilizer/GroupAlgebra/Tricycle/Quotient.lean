/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.GroupAlgebra.Tricycle.OrderEight
import FTQCLean.Stabilizer.GroupAlgebra.Tricycle.WeightThree

/-!
# A quotient criterion for `Z`-logicals of tricycle codes

## Main statements

* `Tricycle.not_mem_im_hZTranspose_of_ringHom_dvd`, `Tricycle.zDistance_le_of_ringHom_dvd`: let
  `π : 𝔽₂[G] → S` be a ring homomorphism with `π a ∣ π b` and `π a ∣ π c`. If `a q = 0` and
  `π q ≠ 0`, then `(rev q, 0, 0)` is a nontrivial `Z`-logical.
* `Tricycle.zDistance_le_half_card_of_elemProdCyclic_of_not_isPrincipalTriple`: `d_Z ≤ |G| / 2`
  for non-principal triples on `E × C`, with `E` an elementary abelian 2-group and `C` a cyclic
  2-group.
* `Tricycle.zDistance_le_card_mul_zDistance_projOdd`,
  `Tricycle.xDistance_le_card_mul_xDistance_projOdd`: summing over an odd-order factor `G₂`
  gives `d(G₁ × G₂) ≤ |G₂| · d(G₁)`.
-/

open Finset Matrix

namespace Tricycle

/-! ### Part 1: Quotient `Z`-logical criterion -/

section QuotientCriterion

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Quotient `Z`-logical criterion (block 0): for any ring homomorphism
`π : AddMonoidAlgebra F2 G →+* S` into a characteristic-2 commutative ring `S`, if `π (toAlg a)`
divides `π (toAlg b)` and `π (toAlg c)` in `S` and `π (toAlg q) ≠ 0`, then
`ofBlks (rev q) 0 0 ∉ (groupCode a b c).C_Z`. -/
theorem not_mem_im_hZTranspose_of_ringHom_dvd [DecidableEq G] {S : Type*} [CommRing S]
    (h2S : (2 : S) = 0) (π : AddMonoidAlgebra F2 G →+* S) {a b c q : G → F2}
    {b' c' : S} (hb : π (toAlg b) = π (toAlg a) * b') (hc : π (toAlg c) = π (toAlg a) * c')
    (hq : π (toAlg q) ≠ 0) :
    ofBlks (rev q) 0 0 ∉ (groupCode a b c).C_Z := by
  intro hmem
  have hmem' : ofBlks (rev q) (rev 0) (rev 0) ∈ (groupCode a b c).C_Z := by
    simpa [rev_zero] using hmem
  obtain ⟨u, v, w, h0, h1, h2⟩ := (ofBlks_rev_mem_C_Z a b c).1 hmem'
  have hp0 : π (toAlg q) = π (toAlg a) * c' * π u + π (toAlg a) * b' * π w := by
    have := congrArg π h0
    simpa [map_add, map_mul, hb, hc] using this
  have hp1 : (0 : S) = π (toAlg a) * c' * π v + π (toAlg a) * π w := by
    have := congrArg π h1
    simpa [map_zero, map_add, map_mul, hc] using this
  have hp2 : (0 : S) = π (toAlg a) * π u + π (toAlg a) * b' * π v := by
    have := congrArg π h2
    simpa [map_zero, map_add, map_mul, hb] using this
  apply hq
  grind

/-- Quotient `Z`-distance bound (block 0): under a characteristic-2 ring hom `π`
where `π (toAlg a)` divides `π (toAlg b)` and `π (toAlg c)`, any `q : G → F2` with
`toAlg a * toAlg q = 0` and `π (toAlg q) ≠ 0` satisfies `(groupCode a b c).zDistance ≤ wt(q)`. -/
theorem zDistance_le_of_ringHom_dvd [DecidableEq G] {S : Type*} [CommRing S] (h2S : (2 : S) = 0)
    (π : AddMonoidAlgebra F2 G →+* S) {a b c q : G → F2}
    {b' c' : S} (hb : π (toAlg b) = π (toAlg a) * b') (hc : π (toAlg c) = π (toAlg a) * c')
    (haq : toAlg a * toAlg q = 0) (hq : π (toAlg q) ≠ 0) :
    (groupCode a b c).zDistance ≤ hammingNorm q := by
  have hzX : ofBlks (rev q) 0 0 ∈ (groupCode a b c).C_X.dual := ofBlks_mem_C_X_dual_zero a b c haq
  have hzNot : ofBlks (rev q) 0 0 ∉ (groupCode a b c).C_Z :=
    not_mem_im_hZTranspose_of_ringHom_dvd h2S π hb hc hq
  have hwt : hammingNorm (ofBlks (rev q) 0 0) = hammingNorm q := by
    rw [hammingNorm_eq_sum_blk, blk_ofBlks_zero, blk_ofBlks_one, blk_ofBlks_two,
      hammingNorm_zero, add_zero, add_zero, hammingNorm_rev]
  rw [← hwt]
  exact CSSCode.zDistance_le hzX hzNot

/-- Quotient `Z`-distance bound (block 1): symmetric version when `π (toAlg b)`
divides `π (toAlg a)` and `π (toAlg c)`. -/
theorem zDistance_le_of_ringHom_dvd_one [DecidableEq G] {S : Type*} [CommRing S]
    (h2S : (2 : S) = 0) (π : AddMonoidAlgebra F2 G →+* S) {a b c q : G → F2}
    {a' c' : S} (ha : π (toAlg a) = π (toAlg b) * a') (hc : π (toAlg c) = π (toAlg b) * c')
    (hbq : toAlg b * toAlg q = 0) (hq : π (toAlg q) ≠ 0) :
    (groupCode a b c).zDistance ≤ hammingNorm q := by
  rw [← zDistance_groupCode_swap01 a b c]
  exact zDistance_le_of_ringHom_dvd h2S π ha hc hbq hq

/-- Quotient `Z`-distance bound (block 2): symmetric version when `π (toAlg c)`
divides `π (toAlg a)` and `π (toAlg b)`. -/
theorem zDistance_le_of_ringHom_dvd_two [DecidableEq G] {S : Type*} [CommRing S]
    (h2S : (2 : S) = 0) (π : AddMonoidAlgebra F2 G →+* S) {a b c q : G → F2}
    {a' b' : S} (ha : π (toAlg a) = π (toAlg c) * a') (hb : π (toAlg b) = π (toAlg c) * b')
    (hcq : toAlg c * toAlg q = 0) (hq : π (toAlg q) ≠ 0) :
    (groupCode a b c).zDistance ≤ hammingNorm q := by
  rw [← zDistance_groupCode_swap12 a b c, ← zDistance_groupCode_swap01 a c b]
  exact zDistance_le_of_ringHom_dvd h2S π ha hb hcq hq

end QuotientCriterion

/-! ### Part 2: Half-order `Z`-distance bound on `E × C` (`ℤ₂^m × ℤ_{2^k}`) -/

section ElemProdCyclic

private theorem exists_min_dvd_three {S : Type*} [CommRing S] (hchain : IsChainRing S)
    (x y z : S) :
    ((∃ y', y = x * y') ∧ (∃ z', z = x * z')) ∨
    ((∃ x', x = y * x') ∧ (∃ z', z = y * z')) ∨
    ((∃ x', x = z * x') ∧ (∃ y', y = z * y')) := by
  rcases hchain x y with ⟨y', hy'⟩ | ⟨x', hx'⟩
  · rcases hchain x z with ⟨z', hz'⟩ | ⟨x', hx'⟩
    · exact Or.inl ⟨⟨y', hy'⟩, ⟨z', hz'⟩⟩
    · exact Or.inr (Or.inr ⟨⟨x', hx'⟩, ⟨x' * y', by rw [hy', hx']; ring⟩⟩)
  · rcases hchain y z with ⟨z', hz'⟩ | ⟨y', hy'⟩
    · exact Or.inr (Or.inl ⟨⟨x', hx'⟩, ⟨z', hz'⟩⟩)
    · exact Or.inr (Or.inr ⟨⟨y' * x', by rw [hx', hy']; ring⟩, ⟨y', hy'⟩⟩)

private theorem sq_eq_mapDomain_inr_snd {E C : Type*} [AddCommGroup E] [Finite E]
    [AddCommGroup C] [Finite C] (helem : ∀ x : E, x + x = 0)
    (r : AddMonoidAlgebra F2 (E × C)) :
    let π := AddMonoidAlgebra.mapDomainRingHom F2 (AddMonoidHom.snd E C)
    let ι := AddMonoidAlgebra.mapDomainRingHom F2 (AddMonoidHom.inr E C)
    r * r = ι (π r * π r) := by
  classical
  have := Fintype.ofFinite E
  have := Fintype.ofFinite C
  intro π ι
  have hsq_sum : ∀ (s : Finset (E × C)) (f : E × C → AddMonoidAlgebra F2 (E × C)),
      (∑ m ∈ s, f m) * (∑ m ∈ s, f m) = ∑ m ∈ s, f m * f m := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have h2 : (2 : AddMonoidAlgebra F2 (E × C)) = 0 := two_eq_zero_addMonoidAlgebra
      grind
  have hr : r = ∑ g : E × C, AddMonoidAlgebra.single g (r.coeff g) := by
    have h := AddMonoidAlgebra.sum_coeff_single r
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp)] at h
    exact h.symm
  rw [← map_mul (f := π)]
  conv_lhs => rw [hr, hsq_sum]
  conv_rhs => rw [hr, hsq_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [AddMonoidAlgebra.single_mul_single]
  dsimp only [π, ι]
  simp only [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]
  congr 1
  ext
  · change g.1 + g.1 = 0; exact helem g.1
  · rfl

private theorem mapDomain_snd_inr {E C : Type*} [AddCommGroup E] [AddCommGroup C] [Finite C]
    (s : AddMonoidAlgebra F2 C) :
    AddMonoidAlgebra.mapDomainRingHom F2 (AddMonoidHom.snd E C)
      (AddMonoidAlgebra.mapDomainRingHom F2 (AddMonoidHom.inr E C) s) = s := by
  classical
  have := Fintype.ofFinite C
  have hs : s = ∑ c : C, AddMonoidAlgebra.single c (s.coeff c) := by
    have h := AddMonoidAlgebra.sum_coeff_single s
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp)] at h
    exact h.symm
  conv_lhs => rw [hs, map_sum, map_sum]
  conv_rhs => rw [hs]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]
  rfl

private theorem mapDomain_snd_socleAlg_zero {E C : Type*} [AddCommGroup E] [Fintype E]
    [AddCommGroup C] [Fintype C] (heven : Even (Fintype.card E)) :
    AddMonoidAlgebra.mapDomainRingHom F2 (AddMonoidHom.snd E C) (socleAlg (E × C)) = 0 := by
  classical
  have hsoc : socleAlg (E × C) = ∑ g : E × C, AddMonoidAlgebra.single g (1 : F2) := by
    have h := AddMonoidAlgebra.sum_coeff_single (socleAlg (E × C))
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp)] at h
    conv_lhs => rw [← h]
    refine Finset.sum_congr rfl fun g _ => by rw [coeff_socleAlg]
  rw [hsoc, map_sum]
  simp only [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_eq_zero fun c _ => ?_
  change (∑ _e : E, AddMonoidAlgebra.single c (1 : F2)) = 0
  rw [Finset.sum_const, Finset.card_univ]
  obtain ⟨m, hm⟩ := heven
  rw [hm, ← two_mul, mul_nsmul', two_nsmul]
  exact add_self_of_two_eq_zero two_eq_zero_addMonoidAlgebra _

private theorem even_card_of_elemTwoGroup_of_not_isPrincipalTriple
    {E C : Type*} [AddCommGroup E] [Fintype E] [AddCommGroup C] [Fintype C] [IsAddCyclic C]
    (helem : ∀ x : E, x + x = 0) {a b c : E × C → F2}
    (hnotP : ¬ IsPrincipalTriple (toAlg a) (toAlg b) (toAlg c)) :
    Even (Fintype.card E) := by
  by_cases h1 : Fintype.card E ≤ 1
  · exfalso
    have hsub : Subsingleton E := Fintype.card_le_one_iff_subsingleton.1 h1
    let eqEC : E × C ≃+ C :=
      { toFun := Prod.snd
        invFun := fun y => (0, y)
        left_inv := fun ⟨x, y⟩ => Prod.ext (Subsingleton.elim 0 x) rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl }
    have hcyc : IsAddCyclic (E × C) := by
      obtain ⟨g, hg⟩ := IsAddCyclic.exists_zsmul_surjective (G := C)
      refine ⟨⟨eqEC.symm g, fun p => ?_⟩⟩
      obtain ⟨k, hk⟩ := hg (eqEC p)
      exact ⟨k, by apply eqEC.injective; rw [map_zsmul, eqEC.apply_symm_apply]; exact hk⟩
    have hpir : IsPrincipalIdealRing (AddMonoidAlgebra F2 (E × C)) :=
      isPrincipalIdealRing_addMonoidAlgebra_of_isAddCyclic
    exact hnotP (isPrincipalTriple_of_isPrincipalIdealRing _ _ _)
  · have hnt : Nontrivial E := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
    obtain ⟨x, hx0⟩ := exists_ne (0 : E)
    have h2x : (2 : ℕ) • x = 0 := by rw [two_nsmul]; exact helem x
    have hord_dvd : addOrderOf x ∣ 2 := addOrderOf_dvd_of_nsmul_eq_zero h2x
    have hord_ne1 : addOrderOf x ≠ 1 := fun h1 =>
      hx0 (by simpa [h1] using addOrderOf_nsmul_eq_zero x)
    have hord_pos : 0 < addOrderOf x := addOrderOf_pos_iff.2 (isOfFinAddOrder_of_finite x)
    have hord : addOrderOf x = 2 := by
      have hle : addOrderOf x ≤ 2 := Nat.le_of_dvd (by omega) hord_dvd
      omega
    have h2dvd : 2 ∣ Fintype.card E := by
      rw [← hord]; exact addOrderOf_dvd_card (x := x)
    obtain ⟨m, hm⟩ := h2dvd
    exact ⟨m, by omega⟩

private theorem exists_nilp_witness_of_sq_ne_zero {S : Type*} [CommRing S] {x : S}
    (hsq : x * x ≠ 0) {N : ℕ} (hnil : x ^ N = 0) :
    ∃ y : S, x * x * y = 0 ∧ x * y ≠ 0 := by
  classical
  have hex : ∃ k : ℕ, x ^ (k + 1) = 0 := by
    cases N with
    | zero => exfalso; rw [pow_zero] at hnil; exact hsq (by
        have hsub : Subsingleton S := subsingleton_of_zero_eq_one hnil.symm
        exact Subsingleton.elim _ _)
    | succ N => exact ⟨N, hnil⟩
  let k := Nat.find hex
  have hk0 : x ^ (k + 1) = 0 := Nat.find_spec hex
  have hk_ge2 : 2 ≤ k := by
    by_contra hlt
    have hk_le1 : k ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hk_le1 with h0 | h1
    · rw [h0, zero_add, pow_one] at hk0; rw [hk0, zero_mul] at hsq; exact hsq rfl
    · rw [h1] at hk0; rw [pow_two] at hk0; exact hsq hk0
  have hkne : x ^ k ≠ 0 := Nat.find_min hex (by omega : k - 1 < k) |> fun h => by
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)] at h
  refine ⟨x ^ (k - 1), ?_, ?_⟩
  · calc
      x * x * x ^ (k - 1) = x ^ 2 * x ^ (k - 1) := by rw [pow_two]
      _ = x ^ (2 + (k - 1)) := (pow_add x 2 (k - 1)).symm
      _ = x ^ (k + 1) := by congr 1; omega
      _ = 0 := hk0
  · calc
      x * x ^ (k - 1) = x ^ (1 + (k - 1)) := by rw [pow_add, pow_one]
      _ = x ^ k := by congr 1; omega
      _ ≠ 0 := hkne

/-- Half-order `Z`-distance bound for `E × C` (`ℤ₂^m × ℤ_{2^k}`):
for every finite elementary abelian 2-group `E` (`∀ x : E, x + x = 0`), *every* finite cyclic
2-group `C`, and every non-principal triple `(a, b, c)` over `𝔽₂[E × C]`,
`(groupCode a b c).zDistance ≤ |E × C| / 2`. -/
theorem zDistance_le_half_card_of_elemProdCyclic_of_not_isPrincipalTriple
    {E C : Type*} [AddCommGroup E] [Fintype E] [DecidableEq E]
    [AddCommGroup C] [Fintype C] [DecidableEq C] [IsAddCyclic C]
    (helem : ∀ x : E, x + x = 0) {e : ℕ} (hexpC : ∀ y : C, (2 ^ e) • y = 0)
    {a b c : E × C → F2}
    (hnotP : ¬ IsPrincipalTriple (toAlg a) (toAlg b) (toAlg c)) :
    (groupCode a b c).zDistance ≤ (Fintype.card (E × C) / 2 : ℕ) := by
  have he : ∀ g : E × C, (2 ^ (max 1 e)) • g = 0 := fun ⟨x, y⟩ => by
    ext
    · change (2 ^ max 1 e) • x = 0
      have h1 : 1 ≤ max 1 e := le_max_left 1 e
      have hpow : 2 ^ max 1 e = 2 ^ (max 1 e - 1) * 2 := by
        rw [← pow_succ, Nat.sub_add_cancel h1]
      rw [hpow, mul_nsmul', two_nsmul, helem x, smul_zero]
    · change (2 ^ max 1 e) • y = 0
      have h2 : e ≤ max 1 e := le_max_right 1 e
      have hpow : 2 ^ max 1 e = 2 ^ (max 1 e - e) * 2 ^ e := by
        rw [← pow_add, Nat.sub_add_cancel h2]
      rw [hpow, mul_nsmul', hexpC y, smul_zero]
  by_cases hsq : toAlg a * toAlg a = 0 ∧ toAlg b * toAlg b = 0 ∧ toAlg c * toAlg c = 0
  · exact single_block_zLogical_of_sq_zero_twoGroup he hnotP hsq.1 hsq.2.1 hsq.2.2
  · have haugA : augAlg (toAlg a) = 0 := by
      by_contra h1
      have hu : IsUnit (toAlg a) :=
        isUnit_of_augAlg_eq_one_twoGroup he ((F2.eq_zero_or_eq_one _).resolve_left h1)
      obtain ⟨ai, hai⟩ := isUnit_iff_exists_inv.1 hu
      exact hnotP ⟨toAlg a, 1, toAlg b * ai, toAlg c * ai, 1, 0, 0, by ring,
        by calc toAlg b = toAlg b * (toAlg a * ai) := by rw [hai, mul_one]
                _ = toAlg a * (toAlg b * ai) := by ring,
        by calc toAlg c = toAlg c * (toAlg a * ai) := by rw [hai, mul_one]
                _ = toAlg a * (toAlg c * ai) := by ring, by ring⟩
    have haugB : augAlg (toAlg b) = 0 := by
      by_contra h1
      have hu : IsUnit (toAlg b) :=
        isUnit_of_augAlg_eq_one_twoGroup he ((F2.eq_zero_or_eq_one _).resolve_left h1)
      obtain ⟨bi, hbi⟩ := isUnit_iff_exists_inv.1 hu
      exact hnotP ⟨toAlg b, toAlg a * bi, 1, toAlg c * bi, 0, 1, 0,
        by calc toAlg a = toAlg a * (toAlg b * bi) := by rw [hbi, mul_one]
                _ = toAlg b * (toAlg a * bi) := by ring, by ring,
        by calc toAlg c = toAlg c * (toAlg b * bi) := by rw [hbi, mul_one]
                _ = toAlg b * (toAlg c * bi) := by ring, by ring⟩
    have haugC : augAlg (toAlg c) = 0 := by
      by_contra h1
      have hu : IsUnit (toAlg c) :=
        isUnit_of_augAlg_eq_one_twoGroup he ((F2.eq_zero_or_eq_one _).resolve_left h1)
      obtain ⟨ci, hci⟩ := isUnit_iff_exists_inv.1 hu
      exact hnotP ⟨toAlg c, toAlg a * ci, toAlg b * ci, 1, 0, 0, 1,
        by calc toAlg a = toAlg a * (toAlg c * ci) := by rw [hci, mul_one]
                _ = toAlg c * (toAlg a * ci) := by ring,
        by calc toAlg b = toAlg b * (toAlg c * ci) := by rw [hci, mul_one]
                _ = toAlg c * (toAlg b * ci) := by ring, by ring, by ring⟩
    have hevenE : Even (Fintype.card E) :=
      even_card_of_elemTwoGroup_of_not_isPrincipalTriple helem hnotP
    let π : AddMonoidAlgebra F2 (E × C) →+* AddMonoidAlgebra F2 C :=
      AddMonoidAlgebra.mapDomainRingHom F2 (AddMonoidHom.snd E C)
    let ι : AddMonoidAlgebra F2 C →+* AddMonoidAlgebra F2 (E × C) :=
      AddMonoidAlgebra.mapDomainRingHom F2 (AddMonoidHom.inr E C)
    have hπJ : π (socleAlg (E × C)) = 0 := mapDomain_snd_socleAlg_zero hevenE
    have hchain : IsChainRing (AddMonoidAlgebra F2 C) :=
      isChainRing_addMonoidAlgebra_of_charTwo_field_twoPower_cyclic (by decide : (2 : F2) = 0) hexpC
    have h2S : (2 : AddMonoidAlgebra F2 C) = 0 := two_eq_zero_addMonoidAlgebra
    have hnil_of : ∀ f : E × C → F2, augAlg (toAlg f) = 0 →
        (π (toAlg f)) ^ (2 ^ max 1 e) = 0 := fun f haugf => by
      rw [← map_pow, pow_two_pow_eq_zero_of_augAlg_eq_zero he haugf, map_zero]
    have hne_sq : π (toAlg a) * π (toAlg a) ≠ 0 ∨ π (toAlg b) * π (toAlg b) ≠ 0 ∨
        π (toAlg c) * π (toAlg c) ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hsq
      refine ⟨?_, ?_, ?_⟩
      · rw [sq_eq_mapDomain_inr_snd helem, hall.1, map_zero]
      · rw [sq_eq_mapDomain_inr_snd helem, hall.2.1, map_zero]
      · rw [sq_eq_mapDomain_inr_snd helem, hall.2.2, map_zero]
    have hbuild : ∀ (f : E × C → F2), augAlg (toAlg f) = 0 →
        π (toAlg f) * π (toAlg f) ≠ 0 →
        ∃ q' : E × C → F2,
          toAlg f * toAlg q' = 0 ∧ π (toAlg q') ≠ 0 ∧
          hammingNorm q' ≤ Fintype.card (E × C) / 2 := fun f haugf hfsq => by
      obtain ⟨y, hy0, hyne⟩ := exists_nilp_witness_of_sq_ne_zero hfsq (hnil_of f haugf)
      let q : E × C → F2 := toAlg.symm (toAlg f * ι y)
      have hqAlg : toAlg q = toAlg f * ι y := toAlg.apply_symm_apply _
      obtain ⟨ε, hε⟩ := toAlg_trimVec q
      refine ⟨trimVec q, ?_, ?_, hammingNorm_trimVec_le q⟩
      · rw [hε, mul_add, hqAlg, ← mul_assoc, sq_eq_mapDomain_inr_snd helem, ← map_mul, hy0,
          map_zero, zero_add, mul_smul_comm, mul_socleAlg, haugf, zero_smul, smul_zero]
      · rw [hε, map_add, hqAlg, map_mul, mapDomain_snd_inr]
        rcases F2.eq_zero_or_eq_one ε with rfl | rfl
        · simpa using hyne
        · simpa [hπJ] using hyne
    rcases exists_min_dvd_three hchain (π (toAlg a)) (π (toAlg b)) (π (toAlg c)) with
        ⟨⟨b', hb'⟩, ⟨c', hc'⟩⟩ | ⟨⟨a', ha'⟩, ⟨c', hc'⟩⟩ | ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩
    · have hasq : π (toAlg a) * π (toAlg a) ≠ 0 := by
        intro h0
        rcases hne_sq with h | h | h
        · exact h h0
        · rw [hb'] at h
          exact h (by calc π (toAlg a) * b' * (π (toAlg a) * b') =
              (π (toAlg a) * π (toAlg a)) * (b' * b') := by ring
            _ = 0 := by rw [h0, zero_mul])
        · rw [hc'] at h
          exact h (by calc π (toAlg a) * c' * (π (toAlg a) * c') =
              (π (toAlg a) * π (toAlg a)) * (c' * c') := by ring
            _ = 0 := by rw [h0, zero_mul])
      obtain ⟨q', haq', hπq', hwt⟩ := hbuild a haugA hasq
      exact (zDistance_le_of_ringHom_dvd h2S π hb' hc' haq' hπq').trans (by exact_mod_cast hwt)
    · have hbsq : π (toAlg b) * π (toAlg b) ≠ 0 := by
        intro h0
        rcases hne_sq with h | h | h
        · rw [ha'] at h
          exact h (by calc π (toAlg b) * a' * (π (toAlg b) * a') =
              (π (toAlg b) * π (toAlg b)) * (a' * a') := by ring
            _ = 0 := by rw [h0, zero_mul])
        · exact h h0
        · rw [hc'] at h
          exact h (by calc π (toAlg b) * c' * (π (toAlg b) * c') =
              (π (toAlg b) * π (toAlg b)) * (c' * c') := by ring
            _ = 0 := by rw [h0, zero_mul])
      obtain ⟨q', hbq', hπq', hwt⟩ := hbuild b haugB hbsq
      exact (zDistance_le_of_ringHom_dvd_one h2S π ha' hc' hbq' hπq').trans (by exact_mod_cast hwt)
    · have hcsq : π (toAlg c) * π (toAlg c) ≠ 0 := by
        intro h0
        rcases hne_sq with h | h | h
        · rw [ha'] at h
          exact h (by calc π (toAlg c) * a' * (π (toAlg c) * a') =
              (π (toAlg c) * π (toAlg c)) * (a' * a') := by ring
            _ = 0 := by rw [h0, zero_mul])
        · rw [hb'] at h
          exact h (by calc π (toAlg c) * b' * (π (toAlg c) * b') =
              (π (toAlg c) * π (toAlg c)) * (b' * b') := by ring
            _ = 0 := by rw [h0, zero_mul])
        · exact h h0
      obtain ⟨q', hcq', hπq', hwt⟩ := hbuild c haugC hcsq
      exact (zDistance_le_of_ringHom_dvd_two h2S π ha' hb' hcq' hπq').trans (by exact_mod_cast hwt)

/-- Specialization to `E × ZMod (2 ^ k)` (`ℤ₂^m × ℤ_{2^k}` for any `k : ℕ`). -/
theorem zDistance_le_half_card_of_elemTwoGroup_prod_zmodTwoPow
    {E : Type*} [AddCommGroup E] [Fintype E] [DecidableEq E]
    (helem : ∀ x : E, x + x = 0) (k : ℕ) [NeZero (2 ^ k)]
    {a b c : E × ZMod (2 ^ k) → F2}
    (hnotP : ¬ IsPrincipalTriple (toAlg a) (toAlg b) (toAlg c)) :
    (groupCode a b c).zDistance ≤ (Fintype.card (E × ZMod (2 ^ k)) / 2 : ℕ) := by
  have hexpC : ∀ y : ZMod (2 ^ k), (2 ^ k) • y = 0 := fun y => by
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  exact zDistance_le_half_card_of_elemProdCyclic_of_not_isPrincipalTriple helem hexpC hnotP

/-- Specialization to `ZMod 2 × ZMod (2 ^ k)` (`ℤ₂ × ℤ_{2^k}` for every `k : ℕ`, giving
`d_Z ≤ 2 ^ k` for every non-principal triple). -/
theorem zDistance_le_half_card_of_zmodTwo_prod_zmodTwoPow (k : ℕ) [NeZero (2 ^ k)]
    {a b c : ZMod 2 × ZMod (2 ^ k) → F2}
    (hnotP : ¬ IsPrincipalTriple (toAlg a) (toAlg b) (toAlg c)) :
    (groupCode a b c).zDistance ≤ (2 ^ k : ℕ) := by
  have helem : ∀ x : ZMod 2, x + x = 0 := by decide
  have h := zDistance_le_half_card_of_elemTwoGroup_prod_zmodTwoPow helem k hnotP
  have hcard : Fintype.card (ZMod 2 × ZMod (2 ^ k)) / 2 = 2 ^ k := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card]; omega
  simpa [hcard] using h

end ElemProdCyclic

/-! ### Part 3: Odd-factor quotient lifting -/

section OddFactorLifting

variable {G₁ G₂ : Type*} [AddCommGroup G₁] [Fintype G₁] [AddCommGroup G₂] [Fintype G₂]

/-- Projection `𝔽₂[G₁ × G₂] → 𝔽₂[G₁]` obtained by summing over the second factor `G₂`. -/
def projOdd (f : G₁ × G₂ → F2) : G₁ → F2 :=
  fun g => ∑ t : G₂, f (g, t)

private def liftOdd (v : Fin 3 × G₁ → F2) : Fin 3 × (G₁ × G₂) → F2 :=
  fun p => v (p.1, p.2.1)

omit [AddCommGroup G₁] [AddCommGroup G₂] in
private theorem hammingNorm_liftOdd (v : Fin 3 × G₁ → F2) :
    hammingNorm (liftOdd (G₂ := G₂) v) = Fintype.card G₂ * hammingNorm v := by
  dsimp only [hammingNorm]
  let S : Finset (Fin 3 × G₁) := Finset.univ.filter fun p => v p ≠ 0
  have hcard : (Finset.univ.filter fun p : Fin 3 × (G₁ × G₂) => liftOdd v p ≠ 0).card =
      (S ×ˢ (Finset.univ : Finset G₂)).card := by
    refine Finset.card_bij (fun p _ => ((p.1, p.2.1), p.2.2)) ?_ ?_ ?_
    · intro p hp
      have hv : v (p.1, p.2.1) ≠ 0 := (Finset.mem_filter.1 hp).2
      exact Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩, Finset.mem_univ _⟩
    · intro ⟨j₁, g₁, t₁⟩ _ ⟨j₂, g₂, t₂⟩ _ h
      cases h; rfl
    · intro ⟨⟨j, g⟩, t⟩ hq
      have hv : v (j, g) ≠ 0 := (Finset.mem_filter.1 (Finset.mem_product.1 hq).1).2
      exact ⟨(j, (g, t)), Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩, rfl⟩
  rw [hcard, Finset.card_product, Finset.card_univ, mul_comm]

private theorem circMatrix_mulVec_liftOdd (f : G₁ × G₂ → F2) (w : G₁ → F2) (g : G₁) (t : G₂) :
    (circMatrix f *ᵥ (fun p : G₁ × G₂ => w p.1)) (g, t) =
      (circMatrix (projOdd f) *ᵥ w) g := by
  simp only [Matrix.mulVec, dotProduct, circMatrix, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun g' _ => ?_
  rw [← Finset.sum_mul]
  congr 1
  dsimp only [projOdd]
  exact Fintype.sum_equiv (Equiv.subLeft t) (fun t' => f (g - g', t - t'))
    (fun s => f (g - g', s)) (fun _ => rfl)

private theorem circMatrix_transpose_mulVec_liftOdd (f : G₁ × G₂ → F2) (w : G₁ → F2)
    (g : G₁) (t : G₂) :
    ((circMatrix f)ᵀ *ᵥ (fun p : G₁ × G₂ => w p.1)) (g, t) =
      ((circMatrix (projOdd f))ᵀ *ᵥ w) g := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, circMatrix, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun g' _ => ?_
  rw [← Finset.sum_mul]
  congr 1
  dsimp only [projOdd]
  exact Fintype.sum_equiv (Equiv.subRight t) (fun t' => f (g' - g, t' - t))
    (fun s => f (g' - g, s)) (fun _ => rfl)

private theorem projOdd_circMatrix_mulVec (f u : G₁ × G₂ → F2) (g : G₁) :
    projOdd (circMatrix f *ᵥ u) g = (circMatrix (projOdd f) *ᵥ projOdd u) g := by
  dsimp only [projOdd]
  simp only [Matrix.mulVec, dotProduct, circMatrix]
  calc
    ∑ t : G₂, ∑ p : G₁ × G₂, f ((g, t) - p) * u p
        = ∑ p : G₁ × G₂, ∑ t : G₂, f (g - p.1, t - p.2) * u p := Finset.sum_comm
    _ = ∑ g' : G₁, ∑ t' : G₂, (∑ t : G₂, f (g - g', t - t')) * u (g', t') := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun g' _ => Finset.sum_congr rfl fun t' _ => ?_
          rw [Finset.sum_mul]
    _ = ∑ g' : G₁, (∑ s : G₂, f (g - g', s)) * ∑ t' : G₂, u (g', t') := by
          refine Finset.sum_congr rfl fun g' _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t' _ => ?_
          congr 1
          exact Fintype.sum_equiv (Equiv.subRight t') (fun t => f (g - g', t - t'))
            (fun s => f (g - g', s)) (fun _ => rfl)

private theorem projOdd_circMatrix_transpose_mulVec (f u : G₁ × G₂ → F2) (g : G₁) :
    projOdd ((circMatrix f)ᵀ *ᵥ u) g = ((circMatrix (projOdd f))ᵀ *ᵥ projOdd u) g := by
  dsimp only [projOdd]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, circMatrix]
  calc
    ∑ t : G₂, ∑ p : G₁ × G₂, f (p - (g, t)) * u p
        = ∑ p : G₁ × G₂, ∑ t : G₂, f (p.1 - g, p.2 - t) * u p := Finset.sum_comm
    _ = ∑ g' : G₁, ∑ t' : G₂, (∑ t : G₂, f (g' - g, t' - t)) * u (g', t') := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun g' _ => Finset.sum_congr rfl fun t' _ => ?_
          rw [Finset.sum_mul]
    _ = ∑ g' : G₁, (∑ s : G₂, f (g' - g, s)) * ∑ t' : G₂, u (g', t') := by
          refine Finset.sum_congr rfl fun g' _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t' _ => ?_
          congr 1
          exact Fintype.sum_equiv (Equiv.subLeft t') (fun t => f (g' - g, t' - t))
            (fun s => f (g' - g, s)) (fun _ => rfl)

private theorem card_cast_eq_one_of_odd {α : Type*} [Fintype α] (hodd : Odd (Fintype.card α)) :
    (Fintype.card α : F2) = 1 := by
  obtain ⟨m, hm⟩ := hodd
  rw [hm, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have h2 : (2 : F2) = 0 := by decide
  rw [h2, zero_mul, zero_add]

/-- Odd-factor `Z`-distance lifting: for any finite abelian group `G₁` and any
odd-order finite abelian group `G₂`,
`(groupCode a b c).zDistance ≤ |G₂| * (groupCode (projOdd a) (projOdd b) (projOdd c)).zDistance`. -/
theorem zDistance_le_card_mul_zDistance_projOdd [DecidableEq G₁] [DecidableEq G₂]
    (hodd : Odd (Fintype.card G₂)) (a b c : G₁ × G₂ → F2) :
    (groupCode a b c).zDistance ≤
      (Fintype.card G₂ : ℕ∞) *
        (groupCode (projOdd a) (projOdd b) (projOdd c)).zDistance := by
  cases hd : (groupCode (projOdd a) (projOdd b) (projOdd c)).zDistance with
  | top =>
    have hpos : (Fintype.card G₂ : ℕ∞) ≠ 0 := by
      have : 0 < Fintype.card G₂ := Fintype.card_pos
      exact_mod_cast (by omega : Fintype.card G₂ ≠ 0)
    rw [show (Fintype.card G₂ : ℕ∞) * ⊤ = ⊤ from WithTop.mul_top hpos]; exact le_top
  | coe d =>
    have hex : ∃ z₁ : Fin 3 × G₁ → F2,
        z₁ ∈ (groupCode (projOdd a) (projOdd b) (projOdd c)).C_X.dual ∧
        z₁ ∉ (groupCode (projOdd a) (projOdd b) (projOdd c)).C_Z ∧
        hammingNorm z₁ = d := by
      by_contra hnone
      push Not at hnone
      have hge : ((d + 1 : ℕ) : ℕ∞) ≤
          (groupCode (projOdd a) (projOdd b) (projOdd c)).zDistance := by
        rw [CSSCode.zDistance, le_iInf_iff]
        rintro ⟨z₁, hz1, hnot1⟩
        have hle := CSSCode.zDistance_le hz1 hnot1
        rw [hd] at hle
        have hdle : d ≤ hammingNorm z₁ := by exact_mod_cast hle
        have hne : hammingNorm z₁ ≠ d := hnone z₁ hz1 hnot1
        exact_mod_cast (by omega : d + 1 ≤ hammingNorm z₁)
      rw [hd] at hge
      have : d + 1 ≤ d := by exact_mod_cast hge
      omega
    obtain ⟨z₁, hz1X, hz1Not, hwt1⟩ := hex
    let z : Fin 3 × (G₁ × G₂) → F2 := liftOdd z₁
    have hzX : z ∈ (groupCode a b c).C_X.dual := by
      rw [groupCode, code, CSSCode.ofCheck_C_X, LinearCode.dual_ofGenerator,
        LinearCode.mem_ofCheck, hX_mulVec_eq_zero_iff] at hz1X ⊢
      ext ⟨g, t⟩
      change ((circMatrix a)ᵀ *ᵥ (fun p => blk z₁ 0 p.1)) (g, t) +
        ((circMatrix b)ᵀ *ᵥ (fun p => blk z₁ 1 p.1)) (g, t) +
        ((circMatrix c)ᵀ *ᵥ (fun p => blk z₁ 2 p.1)) (g, t) = 0
      rw [circMatrix_transpose_mulVec_liftOdd, circMatrix_transpose_mulVec_liftOdd,
        circMatrix_transpose_mulVec_liftOdd]
      exact congrFun hz1X g
    have hzNot : z ∉ (groupCode a b c).C_Z := by
      intro hmem
      apply hz1Not
      rw [groupCode, code, CSSCode.ofCheck_C_Z, mem_ofGenerator_hZ_iff] at hmem ⊢
      obtain ⟨u, v, w, h0, h1, h2⟩ := hmem
      refine ⟨projOdd u, projOdd v, projOdd w, ?_, ?_, ?_⟩
      · ext g
        have hp := congrFun (congrArg projOdd h0) g
        have hl : projOdd (blk z 0) g = blk z₁ 0 g := by
          dsimp only [projOdd, blk, z, liftOdd]
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_cast_eq_one_of_odd hodd,
            one_mul]
        have hr : projOdd ((circMatrix c)ᵀ *ᵥ u + (circMatrix b)ᵀ *ᵥ w) g =
            ((circMatrix (projOdd c))ᵀ *ᵥ projOdd u +
              (circMatrix (projOdd b))ᵀ *ᵥ projOdd w) g := by
          change ∑ t : G₂, (((circMatrix c)ᵀ *ᵥ u) (g, t) + ((circMatrix b)ᵀ *ᵥ w) (g, t)) = _
          rw [Finset.sum_add_distrib]
          exact congrArg₂ (· + ·) (projOdd_circMatrix_transpose_mulVec c u g)
            (projOdd_circMatrix_transpose_mulVec b w g)
        rw [hl, hr] at hp; exact hp
      · ext g
        have hp := congrFun (congrArg projOdd h1) g
        have hl : projOdd (blk z 1) g = blk z₁ 1 g := by
          dsimp only [projOdd, blk, z, liftOdd]
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_cast_eq_one_of_odd hodd,
            one_mul]
        have hr : projOdd ((circMatrix c)ᵀ *ᵥ v + (circMatrix a)ᵀ *ᵥ w) g =
            ((circMatrix (projOdd c))ᵀ *ᵥ projOdd v +
              (circMatrix (projOdd a))ᵀ *ᵥ projOdd w) g := by
          change ∑ t : G₂, (((circMatrix c)ᵀ *ᵥ v) (g, t) + ((circMatrix a)ᵀ *ᵥ w) (g, t)) = _
          rw [Finset.sum_add_distrib]
          exact congrArg₂ (· + ·) (projOdd_circMatrix_transpose_mulVec c v g)
            (projOdd_circMatrix_transpose_mulVec a w g)
        rw [hl, hr] at hp; exact hp
      · ext g
        have hp := congrFun (congrArg projOdd h2) g
        have hl : projOdd (blk z 2) g = blk z₁ 2 g := by
          dsimp only [projOdd, blk, z, liftOdd]
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_cast_eq_one_of_odd hodd,
            one_mul]
        have hr : projOdd ((circMatrix a)ᵀ *ᵥ u + (circMatrix b)ᵀ *ᵥ v) g =
            ((circMatrix (projOdd a))ᵀ *ᵥ projOdd u +
              (circMatrix (projOdd b))ᵀ *ᵥ projOdd v) g := by
          change ∑ t : G₂, (((circMatrix a)ᵀ *ᵥ u) (g, t) + ((circMatrix b)ᵀ *ᵥ v) (g, t)) = _
          rw [Finset.sum_add_distrib]
          exact congrArg₂ (· + ·) (projOdd_circMatrix_transpose_mulVec a u g)
            (projOdd_circMatrix_transpose_mulVec b v g)
        rw [hl, hr] at hp; exact hp
    have hle := CSSCode.zDistance_le hzX hzNot
    have hwt : hammingNorm z = Fintype.card G₂ * d := by
      rw [hammingNorm_liftOdd, hwt1]
    rw [hwt] at hle
    exact_mod_cast hle

/-- Odd-factor `X`-distance lifting: for any finite abelian group `G₁` and any
odd-order finite abelian group `G₂`,
`(groupCode a b c).xDistance ≤ |G₂| * (groupCode (projOdd a) (projOdd b) (projOdd c)).xDistance`. -/
theorem xDistance_le_card_mul_xDistance_projOdd [DecidableEq G₁] [DecidableEq G₂]
    (hodd : Odd (Fintype.card G₂)) (a b c : G₁ × G₂ → F2) :
    (groupCode a b c).xDistance ≤
      (Fintype.card G₂ : ℕ∞) *
        (groupCode (projOdd a) (projOdd b) (projOdd c)).xDistance := by
  cases hd : (groupCode (projOdd a) (projOdd b) (projOdd c)).xDistance with
  | top =>
    have hpos : (Fintype.card G₂ : ℕ∞) ≠ 0 := by
      have : 0 < Fintype.card G₂ := Fintype.card_pos
      exact_mod_cast (by omega : Fintype.card G₂ ≠ 0)
    rw [show (Fintype.card G₂ : ℕ∞) * ⊤ = ⊤ from WithTop.mul_top hpos]; exact le_top
  | coe d =>
    have hex : ∃ x₁ : Fin 3 × G₁ → F2,
        x₁ ∈ (groupCode (projOdd a) (projOdd b) (projOdd c)).C_Z.dual ∧
        x₁ ∉ (groupCode (projOdd a) (projOdd b) (projOdd c)).C_X ∧
        hammingNorm x₁ = d := by
      by_contra hnone
      push Not at hnone
      have hge : ((d + 1 : ℕ) : ℕ∞) ≤
          (groupCode (projOdd a) (projOdd b) (projOdd c)).xDistance := by
        rw [CSSCode.xDistance, le_iInf_iff]
        rintro ⟨x₁, hx1, hnot1⟩
        have hle := CSSCode.xDistance_le hx1 hnot1
        rw [hd] at hle
        have hdle : d ≤ hammingNorm x₁ := by exact_mod_cast hle
        have hne : hammingNorm x₁ ≠ d := hnone x₁ hx1 hnot1
        exact_mod_cast (by omega : d + 1 ≤ hammingNorm x₁)
      rw [hd] at hge
      have : d + 1 ≤ d := by exact_mod_cast hge
      omega
    obtain ⟨x₁, hx1Z, hx1Not, hwt1⟩ := hex
    let x : Fin 3 × (G₁ × G₂) → F2 := liftOdd x₁
    have hxZ : x ∈ (groupCode a b c).C_Z.dual := by
      rw [groupCode, code, CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator,
        LinearCode.mem_ofCheck, hZ_mulVec_eq_zero_iff] at hx1Z ⊢
      refine ⟨?_, ?_, ?_⟩
      · ext ⟨g, t⟩
        change (circMatrix c *ᵥ (fun p => blk x₁ 0 p.1)) (g, t) +
          (circMatrix a *ᵥ (fun p => blk x₁ 2 p.1)) (g, t) = 0
        rw [circMatrix_mulVec_liftOdd, circMatrix_mulVec_liftOdd]
        exact congrFun hx1Z.1 g
      · ext ⟨g, t⟩
        change (circMatrix c *ᵥ (fun p => blk x₁ 1 p.1)) (g, t) +
          (circMatrix b *ᵥ (fun p => blk x₁ 2 p.1)) (g, t) = 0
        rw [circMatrix_mulVec_liftOdd, circMatrix_mulVec_liftOdd]
        exact congrFun hx1Z.2.1 g
      · ext ⟨g, t⟩
        change (circMatrix b *ᵥ (fun p => blk x₁ 0 p.1)) (g, t) +
          (circMatrix a *ᵥ (fun p => blk x₁ 1 p.1)) (g, t) = 0
        rw [circMatrix_mulVec_liftOdd, circMatrix_mulVec_liftOdd]
        exact congrFun hx1Z.2.2 g
    have hxNot : x ∉ (groupCode a b c).C_X := by
      intro hmem
      apply hx1Not
      rw [groupCode, code, CSSCode.ofCheck_C_X, mem_ofGenerator_hX_iff] at hmem ⊢
      obtain ⟨μ, h0, h1, h2⟩ := hmem
      refine ⟨projOdd μ, ?_, ?_, ?_⟩
      · ext g
        have hp := congrFun (congrArg projOdd h0) g
        have hl : projOdd (blk x 0) g = blk x₁ 0 g := by
          dsimp only [projOdd, blk, x, liftOdd]
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_cast_eq_one_of_odd hodd,
            one_mul]
        rw [hl, projOdd_circMatrix_mulVec] at hp; exact hp
      · ext g
        have hp := congrFun (congrArg projOdd h1) g
        have hl : projOdd (blk x 1) g = blk x₁ 1 g := by
          dsimp only [projOdd, blk, x, liftOdd]
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_cast_eq_one_of_odd hodd,
            one_mul]
        rw [hl, projOdd_circMatrix_mulVec] at hp; exact hp
      · ext g
        have hp := congrFun (congrArg projOdd h2) g
        have hl : projOdd (blk x 2) g = blk x₁ 2 g := by
          dsimp only [projOdd, blk, x, liftOdd]
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_cast_eq_one_of_odd hodd,
            one_mul]
        rw [hl, projOdd_circMatrix_mulVec] at hp; exact hp
    have hle := CSSCode.xDistance_le hxZ hxNot
    have hwt : hammingNorm x = Fintype.card G₂ * d := by
      rw [hammingNorm_liftOdd, hwt1]
    rw [hwt] at hle
    exact_mod_cast hle

/-- Half-order `Z`-distance bound on `(E × C) × G_odd`: whenever `E` is elementary abelian
(`x + x = 0`), `C` is a finite cyclic 2-group, `|G₂|` is odd, and the `(E × C)`-projection of
`(a, b, c)` is non-principal, `(groupCode a b c).zDistance ≤ |(E × C) × G₂| / 2`.
In particular, on `V₄ × ℤ₃` (`|G| = 12`), any triple with non-principal `V₄`-projection satisfies
`d_Z ≤ 6`. -/
theorem zDistance_le_half_card_of_elemProdCyclic_prod_odd_of_proj_not_isPrincipalTriple
    {E C G₂ : Type*} [AddCommGroup E] [Fintype E] [DecidableEq E]
    [AddCommGroup C] [Fintype C] [DecidableEq C] [IsAddCyclic C]
    [AddCommGroup G₂] [Fintype G₂] [DecidableEq G₂]
    (helem : ∀ x : E, x + x = 0) {e : ℕ} (hexpC : ∀ y : C, (2 ^ e) • y = 0)
    (hodd : Odd (Fintype.card G₂)) {a b c : (E × C) × G₂ → F2}
    (hnotP : ¬ IsPrincipalTriple (toAlg (projOdd a)) (toAlg (projOdd b)) (toAlg (projOdd c))) :
    (groupCode a b c).zDistance ≤ (Fintype.card ((E × C) × G₂) / 2 : ℕ) := by
  have h1 := zDistance_le_card_mul_zDistance_projOdd hodd a b c
  have h2 := zDistance_le_half_card_of_elemProdCyclic_of_not_isPrincipalTriple helem hexpC hnotP
  have hmul : (Fintype.card G₂ : ℕ∞) *
      (groupCode (projOdd a) (projOdd b) (projOdd c)).zDistance ≤
      (Fintype.card G₂ : ℕ∞) * (Fintype.card (E × C) / 2 : ℕ) := by
    gcongr
  have hevenE : Even (Fintype.card E) :=
    even_card_of_elemTwoGroup_of_not_isPrincipalTriple helem hnotP
  obtain ⟨m, hm⟩ := hevenE
  have hcard : Fintype.card G₂ * (Fintype.card (E × C) / 2) =
      Fintype.card ((E × C) × G₂) / 2 := by
    simp only [Fintype.card_prod, hm]
    have h2m : (m + m) * Fintype.card C = 2 * (m * Fintype.card C) := by ring
    rw [h2m, Nat.mul_div_cancel_left _ (by omega)]
    have h2g : 2 * (m * Fintype.card C) * Fintype.card G₂ =
        2 * (Fintype.card G₂ * (m * Fintype.card C)) := by ring
    rw [h2g, Nat.mul_div_cancel_left _ (by omega)]
  refine (h1.trans hmul).trans ?_
  exact_mod_cast le_of_eq hcard

end OddFactorLifting

end Tricycle
