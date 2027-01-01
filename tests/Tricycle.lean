/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.GroupAlgebra.Tricycle.CharTwo
import FTQCLean.Stabilizer.GroupAlgebra.Tricycle.OrderEight
import FTQCLean.Stabilizer.GroupAlgebra.Tricycle.WeightThree
import FTQCLean.Stabilizer.GroupAlgebra.Tricycle.Quotient
import FTQCLean.Stabilizer.GroupAlgebra.Tricycle.OrderTwelve
import FTQCLean.Stabilizer.GroupAlgebra.Tricycle.TwoGen

open Tricycle

/-! ### Exact 2-torsion classification of Menon et al.'s distributivity lemma -/

example : HasTricycleDistributivity.{0, 0, 0} (AddMonoidAlgebra F2 (ZMod 2)) :=
  (distributivity_addMonoidAlgebra_iff_twoTorsion_le_two (N := ZMod 2)).2
    twoTorsion_le_two_of_isAddCyclic

example : HasTricycleDistributivity.{0, 0, 0} (AddMonoidAlgebra F2 (ZMod 4)) :=
  (distributivity_addMonoidAlgebra_iff_isPrincipalIdealRing (N := ZMod 4)).2
    (isPrincipalIdealRing_addMonoidAlgebra_zmod 4)

example : ¬ HasTricycleDistributivity.{0, 0, 0} (AddMonoidAlgebra F2 Counterexample.V4) := by
  rw [distributivity_addMonoidAlgebra_iff_twoTorsion_le_two]
  decide

example : ¬ HasTricycleDistributivity.{0, 0, 0} (AddMonoidAlgebra F2 Counterexample.V8) := by
  rw [distributivity_addMonoidAlgebra_iff_twoTorsion_le_two]
  decide

/-! ### Principal ideal ring characterization across finite abelian groups -/

example : IsPrincipalIdealRing (AddMonoidAlgebra F2 (ZMod 4)) :=
  isPrincipalIdealRing_addMonoidAlgebra_zmod 4

example : IsPrincipalIdealRing (AddMonoidAlgebra F2 (ZMod 6)) :=
  isPrincipalIdealRing_addMonoidAlgebra_zmod 6

example : ¬ IsPrincipalIdealRing (AddMonoidAlgebra F2 Counterexample.V4) := by
  rw [isPrincipalIdealRing_addMonoidAlgebra_iff_twoTorsion_le_two]
  decide

example : ¬ IsPrincipalIdealRing (AddMonoidAlgebra F2 Counterexample.V8) := by
  rw [isPrincipalIdealRing_addMonoidAlgebra_iff_twoTorsion_le_two]
  decide

/-! ### Unconditional Theorem `thm::dzdx`, `k`, and metacheck homology on even cyclic groups -/

example (a b c : ZMod 4 → F2) :
    (groupCode a b c).zDistance ≤ (groupCode a b c).xDistance :=
  zDistance_le_xDistance_zmod 4 a b c

example (a b c : ZMod 6 → F2) :
    (groupCode a b c).toStabCode.distance = (groupCode a b c).zDistance :=
  distance_toStabCode_eq_zDistance_of_twoTorsion_le_two
    twoTorsion_le_two_of_isAddCyclic a b c

example (a b c : ZMod 4 → F2) :
    (groupCode a b c).toStabCode.numLogical = 3 * Module.finrank F2 (commonKer a b c) :=
  numLogical_groupCode_of_twoTorsion_le_two twoTorsion_le_two_of_isAddCyclic a b c

example (a b c : ZMod 4 → F2) :
    Module.finrank F2
        (LinearMap.ker (hMeta (circMatrix a) (circMatrix b) (circMatrix c)).mulVecLin) =
      Module.finrank F2
          (LinearMap.range (hZ (circMatrix a) (circMatrix b) (circMatrix c)).mulVecLin) +
        (groupCode a b c).toStabCode.numLogical :=
  finrank_ker_hMeta_of_twoTorsion_le_two twoTorsion_le_two_of_isAddCyclic a b c

/-! ### Sharp `zOfX` dichotomy and concrete refutations -/

example :
    (∀ (a b c : ZMod 4 → F2) (x : Fin 3 × ZMod 4 → F2),
      x ∈ (groupCode a b c).C_Z.dual → x ∉ (groupCode a b c).C_X →
      ∃ j : Fin 3, zOfX x j ∉ (groupCode a b c).C_Z) :=
  (exists_zOfX_nontrivial_iff_twoTorsion_le_two (G := ZMod 4)).2
    twoTorsion_le_two_of_isAddCyclic

example :
    ¬ (∀ (a b c : Counterexample.V4 → F2) (x : Fin 3 × Counterexample.V4 → F2),
      x ∈ (groupCode a b c).C_Z.dual → x ∉ (groupCode a b c).C_X →
      ∃ j : Fin 3, zOfX x j ∉ (groupCode a b c).C_Z) := by
  rw [exists_zOfX_nontrivial_iff_twoTorsion_le_two]
  decide

example :
    Counterexample.commutingCode4.xDistance = 1 ∧
    Counterexample.commutingCode4.zDistance = 2 ∧
    ¬ Counterexample.commutingCode4.zDistance ≤ Counterexample.commutingCode4.xDistance :=
  ⟨Counterexample.commutingCode4_xDistance, Counterexample.commutingCode4_zDistance,
    Counterexample.commuting_not_zDistance_le_xDistance.2⟩

example :
    (groupCode Counterexample.aV8 Counterexample.bV8 Counterexample.cV8).toStabCode.numLogical =
      14 ∧
    Module.finrank F2 (commonKer Counterexample.aV8 Counterexample.bV8 Counterexample.cV8) = 4 ∧
    (groupCode Counterexample.aV8 Counterexample.bV8 Counterexample.cV8).toStabCode.numLogical ≠
      3 * Module.finrank F2 (commonKer Counterexample.aV8 Counterexample.bV8 Counterexample.cV8) :=
  Counterexample.nonprincipal_numLogical_ne_three_mul_commonKer

/-! ### Characteristic-2 fields `K`, unit-block criterion, and `ℤ₂ × ℤ₂` / `|G| ≤ 7` -/

example (K : Type*) [Field K] [CharP K 2] :
    HasTricycleDistributivity.{0, 0, 0} (AddMonoidAlgebra K (ZMod 4)) :=
  (distributivity_addMonoidAlgebra_charTwo_iff_twoTorsion_le_two (K := K) (N := ZMod 4)).2
    twoTorsion_le_two_of_isAddCyclic

example (K : Type*) [Field K] [CharP K 2] :
    ¬ HasTricycleDistributivity.{0, 0, 0} (AddMonoidAlgebra K Counterexample.V4) := by
  rw [distributivity_addMonoidAlgebra_charTwo_iff_twoTorsion_le_two]
  decide

example (K : Type*) [Field K] [CharP K 2] :
    ¬ IsPrincipalIdealRing (AddMonoidAlgebra K Counterexample.V4) := by
  rw [isPrincipalIdealRing_addMonoidAlgebra_charTwo_iff_twoTorsion_le_two]
  decide

example (a b c : Counterexample.V4 → F2) :
    (groupCode a b c).zDistance ≤ (groupCode a b c).xDistance :=
  zDistance_le_xDistance_v4 a b c

example (a b c : Counterexample.V4 → F2) :
    (groupCode a b c).toStabCode.distance = (groupCode a b c).zDistance :=
  distance_toStabCode_eq_zDistance_v4 a b c

example {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hcard : Fintype.card G ≤ 7) (a b c : G → F2) :
    (groupCode a b c).zDistance ≤ (groupCode a b c).xDistance :=
  zDistance_le_xDistance_of_card_le_seven hcard a b c

example {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {a b c : G → F2} (hx1 : (groupCode a b c).xDistance = 1) :
    (groupCode a b c).zDistance ≤ (groupCode a b c).xDistance :=
  zDistance_le_xDistance_of_xDistance_eq_one hx1

example {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {a b c : G → F2} (hxle : (groupCode a b c).xDistance ≤ 2) :
    (groupCode a b c).zDistance ≤ (groupCode a b c).xDistance :=
  zDistance_le_xDistance_of_xDistance_le_two hxle

example {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {a b c : G → F2} (hlt : (groupCode a b c).xDistance < (groupCode a b c).zDistance) :
    (3 : ℕ∞) ≤ (groupCode a b c).xDistance :=
  three_le_xDistance_of_xDistance_lt_zDistance hlt

example {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {e : ℕ}
    (hexp : ∀ g : G, (2 ^ e) • g = 0) {a b c : G → F2}
    (hxle : (groupCode a b c).xDistance ≤ 3) :
    (groupCode a b c).zDistance ≤ (groupCode a b c).xDistance :=
  zDistance_le_xDistance_of_twoGroup_of_xDistance_le_three hexp hxle

example {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {e : ℕ}
    (hexp : ∀ g : G, (2 ^ e) • g = 0) {a b c : G → F2}
    (hlt : (groupCode a b c).xDistance < (groupCode a b c).zDistance) :
    (4 : ℕ∞) ≤ (groupCode a b c).xDistance ∧
      ∀ d : ℕ, (groupCode a b c).xDistance = d → Even d :=
  four_le_xDistance_of_twoGroup_of_xDistance_lt_zDistance hexp hlt

/-! ### 2-group socle, `ℤ₂^m` bound, `ℤ₂³`, `ℤ₂ × ℤ₄`, and `|G| ≤ 11` -/

example {G : Type*} [AddCommGroup G] [Fintype G] {e : ℕ}
    (hexp : ∀ g : G, (2 ^ e) • g = 0) {r : AddMonoidAlgebra F2 G} (hr : r ≠ 0) :
    ∃ q : AddMonoidAlgebra F2 G, r * q = socleAlg G :=
  socleAlg_mem_ideal_of_ne_zero hexp hr

example {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (helem : ∀ g : G, g + g = 0) {a b c : G → F2}
    (hnotP : ¬ IsPrincipalTriple (toAlg a) (toAlg b) (toAlg c)) :
    (groupCode a b c).zDistance ≤ (Fintype.card G / 2 : ℕ) :=
  zDistance_le_half_card_of_elemTwoGroup_of_not_isPrincipalTriple helem hnotP

example (a b c : ZMod 2 × ZMod 2 × ZMod 2 → F2) :
    (groupCode a b c).zDistance ≤ (groupCode a b c).xDistance :=
  zDistance_le_xDistance_z2Cube a b c

example (a b c : ZMod 2 × ZMod 2 × ZMod 2 → F2) :
    (groupCode a b c).toStabCode.distance = (groupCode a b c).zDistance :=
  distance_toStabCode_eq_zDistance_z2Cube a b c

example (a b c : ZMod 2 × ZMod 4 → F2) :
    (groupCode a b c).zDistance ≤ (groupCode a b c).xDistance :=
  zDistance_le_xDistance_z2z4 a b c

example (a b c : ZMod 2 × ZMod 4 → F2) :
    (groupCode a b c).toStabCode.distance = (groupCode a b c).zDistance :=
  distance_toStabCode_eq_zDistance_z2z4 a b c

example {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hcard : Fintype.card G ≤ 11) (a b c : G → F2) :
    (groupCode a b c).zDistance ≤ (groupCode a b c).xDistance :=
  zDistance_le_xDistance_of_card_le_eleven hcard a b c

example {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hcard : Fintype.card G ≤ 11) (a b c : G → F2) :
    (groupCode a b c).toStabCode.distance = (groupCode a b c).zDistance :=
  distance_toStabCode_eq_zDistance_of_card_le_eleven hcard a b c

/-! ### Universal weight-3 `zOfX` theorem, `d_X ≤ 3 ⇒ d_Z ≤ d_X`, and odd-`d_X` reduction -/

example {H : Type*} [AddCommGroup H] [Finite H] {e : ℕ}
    (hexp : ∀ h : H, (2 ^ e) • h = 0)
    {s t : H} (hgen : ∀ h : H, ∃ n₁ n₂ : ℕ, h = n₁ • s + n₂ • t) :
    ∃ a b : ℕ, Nonempty (ZMod (2 ^ a) × ZMod (2 ^ b) ≃+ H) :=
  exists_addEquiv_zmod_prod_of_twoGen_twoGroup hexp hgen

example {K G₂ : Type*} [Field K] (h2K : (2 : K) = 0) [AddCommGroup G₂] [Finite G₂] {e : ℕ}
    (hexp : ∀ g : G₂, (2 ^ e) • g = 0) (s t : G₂) (α β : K) :
    let u : AddMonoidAlgebra K G₂ :=
      1 + AddMonoidAlgebra.single s α + AddMonoidAlgebra.single t β
    ∃ q : AddMonoidAlgebra K G₂,
      q * u = 0 ∧ (q * q = q ∨ q * q = 0) ∧
      (∀ y, y * u = 0 → ∃ y', y = q * y') ∧
      (∀ y, y * q = 0 → ∃ y', y = u * y') :=
  exists_periodic_ann_threeTerm_twoGroup h2K hexp s t α β

example {G : Type*} [AddCommGroup G] [Fintype G] {v : G → F2} (hw : hammingNorm v = 3) :
    HasSingleBlockReduction (AddMonoidAlgebra F2 G) (toAlg v) :=
  mem_im_hXTranspose_single_weight_three hw

example {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {a b c : G → F2} {x : Fin 3 × G → F2}
    (hx : x ∈ (groupCode a b c).C_Z.dual) (hxNot : x ∉ (groupCode a b c).C_X)
    (hsingle : (hammingNorm (blk x 0) = 3 ∧ blk x 1 = 0 ∧ blk x 2 = 0) ∨
      (blk x 0 = 0 ∧ hammingNorm (blk x 1) = 3 ∧ blk x 2 = 0) ∨
      (blk x 0 = 0 ∧ blk x 1 = 0 ∧ hammingNorm (blk x 2) = 3)) :
    ∃ j : Fin 3, zOfX x j ∈ (groupCode a b c).C_X.dual ∧
      zOfX x j ∉ (groupCode a b c).C_Z ∧
      hammingNorm (zOfX x j) + hammingNorm (blk x j) = hammingNorm x :=
  exists_zLogical_of_single_block_weight_three hx hxNot hsingle

example {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {a b c : G → F2} (hxle : (groupCode a b c).xDistance ≤ 3) :
    (groupCode a b c).zDistance ≤ (groupCode a b c).xDistance :=
  zDistance_le_xDistance_of_xDistance_le_three hxle

example {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {a b c : G → F2} (hxle : (groupCode a b c).xDistance ≤ 3) :
    (groupCode a b c).toStabCode.distance = (groupCode a b c).zDistance :=
  distance_toStabCode_eq_zDistance_of_xDistance_le_three hxle

example {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {a b c : G → F2} (hlt : (groupCode a b c).xDistance < (groupCode a b c).zDistance) :
    (4 : ℕ∞) ≤ (groupCode a b c).xDistance :=
  four_le_xDistance_of_xDistance_lt_zDistance hlt

example {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {a b c : G → F2}
    (ha : augAlg (toAlg a) = 0) (hb : augAlg (toAlg b) = 0) (hc : augAlg (toAlg c) = 0)
    {d : ℕ} (hd : (groupCode a b c).xDistance = d) (hodd : Odd d) :
    (groupCode a b c).zDistance ≤ (groupCode a b c).xDistance :=
  zDistance_le_xDistance_of_aug_eq_zero_of_xDistance_odd ha hb hc hd hodd

/-! ### Universal quotient `Z`-logical criterion, `ℤ₂^m × ℤ_{2^k}` bound, and odd lifting -/

example {G S : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [CommRing S]
    (h2S : (2 : S) = 0) (π : AddMonoidAlgebra F2 G →+* S) {a b c q : G → F2}
    {b' c' : S} (hb : π (toAlg b) = π (toAlg a) * b') (hc : π (toAlg c) = π (toAlg a) * c')
    (haq : toAlg a * toAlg q = 0) (hq : π (toAlg q) ≠ 0) :
    (groupCode a b c).zDistance ≤ hammingNorm q :=
  zDistance_le_of_ringHom_dvd h2S π hb hc haq hq

example {E C : Type*} [AddCommGroup E] [Fintype E] [DecidableEq E]
    [AddCommGroup C] [Fintype C] [DecidableEq C] [IsAddCyclic C]
    (helem : ∀ x : E, x + x = 0) {e : ℕ} (hexpC : ∀ y : C, (2 ^ e) • y = 0)
    {a b c : E × C → F2}
    (hnotP : ¬ IsPrincipalTriple (toAlg a) (toAlg b) (toAlg c)) :
    (groupCode a b c).zDistance ≤ (Fintype.card (E × C) / 2 : ℕ) :=
  zDistance_le_half_card_of_elemProdCyclic_of_not_isPrincipalTriple helem hexpC hnotP

example (k : ℕ) [NeZero (2 ^ k)] {a b c : ZMod 2 × ZMod (2 ^ k) → F2}
    (hnotP : ¬ IsPrincipalTriple (toAlg a) (toAlg b) (toAlg c)) :
    (groupCode a b c).zDistance ≤ (2 ^ k : ℕ) :=
  zDistance_le_half_card_of_zmodTwo_prod_zmodTwoPow k hnotP

example {G₁ G₂ : Type*} [AddCommGroup G₁] [Fintype G₁] [DecidableEq G₁]
    [AddCommGroup G₂] [Fintype G₂] [DecidableEq G₂]
    (hodd : Odd (Fintype.card G₂)) (a b c : G₁ × G₂ → F2) :
    (groupCode a b c).zDistance ≤
      (Fintype.card G₂ : ℕ∞) *
        (groupCode (projOdd a) (projOdd b) (projOdd c)).zDistance :=
  zDistance_le_card_mul_zDistance_projOdd hodd a b c

example {E C G₂ : Type*} [AddCommGroup E] [Fintype E] [DecidableEq E]
    [AddCommGroup C] [Fintype C] [DecidableEq C] [IsAddCyclic C]
    [AddCommGroup G₂] [Fintype G₂] [DecidableEq G₂]
    (helem : ∀ x : E, x + x = 0) {e : ℕ} (hexpC : ∀ y : C, (2 ^ e) • y = 0)
    (hodd : Odd (Fintype.card G₂)) {a b c : (E × C) × G₂ → F2}
    (hnotP : ¬ IsPrincipalTriple (toAlg (projOdd a)) (toAlg (projOdd b)) (toAlg (projOdd c))) :
    (groupCode a b c).zDistance ≤ (Fintype.card ((E × C) × G₂) / 2 : ℕ) :=
  zDistance_le_half_card_of_elemProdCyclic_prod_odd_of_proj_not_isPrincipalTriple
    helem hexpC hodd hnotP

/-! ### Unconditional `d_Z ≤ d_X` on `V₄ × ℤ₃` and every finite abelian group of order `≤ 15` -/

example (a b c : (ZMod 2 × ZMod 2) × ZMod 3 → F2) :
    (groupCode a b c).zDistance ≤ (groupCode a b c).xDistance :=
  zDistance_le_xDistance_v4z3 a b c

example (a b c : (ZMod 2 × ZMod 2) × ZMod 3 → F2) :
    (groupCode a b c).toStabCode.distance = (groupCode a b c).zDistance :=
  distance_toStabCode_eq_zDistance_v4z3 a b c

example (a b c : ZMod 2 × ZMod 2 × ZMod 3 → F2) :
    (groupCode a b c).zDistance ≤ (groupCode a b c).xDistance :=
  zDistance_le_xDistance_z2_z2_z3 a b c

example (a b c : ZMod 2 × ZMod 2 × ZMod 3 → F2) :
    (groupCode a b c).toStabCode.distance = (groupCode a b c).zDistance :=
  distance_toStabCode_eq_zDistance_z2_z2_z3 a b c

example {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hcard : Fintype.card G ≤ 15) (a b c : G → F2) :
    (groupCode a b c).zDistance ≤ (groupCode a b c).xDistance :=
  zDistance_le_xDistance_of_card_le_fifteen hcard a b c

example {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hcard : Fintype.card G ≤ 15) (a b c : G → F2) :
    (groupCode a b c).toStabCode.distance = (groupCode a b c).zDistance :=
  distance_toStabCode_eq_zDistance_of_card_le_fifteen hcard a b c

example {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {a b c : G → F2} (hlt : (groupCode a b c).xDistance < (groupCode a b c).zDistance) :
    16 ≤ Fintype.card G :=
  sixteen_le_card_of_xDistance_lt_zDistance hlt

/-! ### Annihilator duality, single-block/2-gen bounds, `ℤ_{2^r} × ℤ_{2^s}`, and `|G| ≤ 16` -/

example {G : Type*} [AddCommGroup G] [Fintype G] {a n : G → F2}
    (hndvd : ¬ ∃ r : AddMonoidAlgebra F2 G, toAlg a * r = toAlg n) :
    ∃ q : G → F2, toAlg a * toAlg q = 0 ∧ toAlg n * toAlg q ≠ 0 :=
  exists_ann_mul_ne_zero_of_not_dvd hndvd

example {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {e : ℕ}
    (he : ∀ g : G, (2 ^ e) • g = 0) {a b c : G → F2}
    (hnotP : ¬ IsPrincipalTriple (toAlg a) (toAlg b) (toAlg c))
    (hsingle :
      (∃ q : G → F2, toAlg a * toAlg q = 0 ∧ ofBlks (rev q) 0 0 ∉ (groupCode a b c).C_Z) ∨
      (∃ q : G → F2, toAlg b * toAlg q = 0 ∧ ofBlks 0 (rev q) 0 ∉ (groupCode a b c).C_Z) ∨
      (∃ q : G → F2, toAlg c * toAlg q = 0 ∧ ofBlks 0 0 (rev q) ∉ (groupCode a b c).C_Z)) :
    (groupCode a b c).zDistance ≤ (Fintype.card G / 2 : ℕ) :=
  zDistance_le_half_card_of_exists_single_block_twoGroup he hnotP hsingle

example {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {e : ℕ}
    (he : ∀ g : G, (2 ^ e) • g = 0) {a b c : G → F2}
    (hnotP : ¬ IsPrincipalTriple (toAlg a) (toAlg b) (toAlg c))
    (hmem2 :
      (∃ r s : AddMonoidAlgebra F2 G, toAlg c = r * toAlg a + s * toAlg b) ∨
      (∃ r s : AddMonoidAlgebra F2 G, toAlg b = r * toAlg a + s * toAlg c) ∨
      (∃ r s : AddMonoidAlgebra F2 G, toAlg a = r * toAlg b + s * toAlg c)) :
    (groupCode a b c).zDistance ≤ (Fintype.card G / 2 : ℕ) :=
  zDistance_le_half_card_of_mem_ideal_two_twoGroup he hnotP hmem2

example {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H] (e : H ≃+ G) (a b c : G → F2) :
    (groupCode (a ∘ e) (b ∘ e) (c ∘ e)).zDistance = (groupCode a b c).zDistance :=
  zDistance_eq_of_addEquiv e a b c

example (r s : ℕ) [NeZero (2 ^ r)] [NeZero (2 ^ s)]
    {a b c : ZMod (2 ^ r) × ZMod (2 ^ s) → F2}
    (hnotP : ¬ IsPrincipalTriple (toAlg a) (toAlg b) (toAlg c)) :
    (groupCode a b c).zDistance ≤ (Fintype.card (ZMod (2 ^ r) × ZMod (2 ^ s)) / 2 : ℕ) :=
  zDistance_le_half_card_zmodTwoPow_prod r s hnotP

example {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {e : ℕ} (he : ∀ g : G, (2 ^ e) • g = 0)
    {x y : G} (hgen : ∀ g : G, ∃ m n : ℤ, g = m • x + n • y)
    {a b c : G → F2} (hnotP : ¬ IsPrincipalTriple (toAlg a) (toAlg b) (toAlg c)) :
    (groupCode a b c).zDistance ≤ (Fintype.card G / 2 : ℕ) :=
  zDistance_le_half_card_of_twoGen_twoGroup_of_not_isPrincipalTriple he hgen hnotP

example {a b c : ZMod 4 × ZMod 4 → F2}
    (hnotP : ¬ IsPrincipalTriple (toAlg a) (toAlg b) (toAlg c)) :
    (groupCode a b c).zDistance ≤ 8 :=
  zDistance_le_eight_z4_prod_z4_of_not_isPrincipalTriple hnotP

example {G₁ G₂ : Type*} [AddCommGroup G₁] [Fintype G₁] [DecidableEq G₁]
    [AddCommGroup G₂] [Fintype G₂] [DecidableEq G₂]
    {e : ℕ} (he : ∀ g : G₁, (2 ^ e) • g = 0)
    {x y : G₁} (hgen : ∀ g : G₁, ∃ m n : ℤ, g = m • x + n • y)
    (hodd : Odd (Fintype.card G₂)) {a b c : G₁ × G₂ → F2}
    (hnotP : ¬ IsPrincipalTriple (toAlg (projOdd a)) (toAlg (projOdd b)) (toAlg (projOdd c))) :
    (groupCode a b c).zDistance ≤ (Fintype.card (G₁ × G₂) / 2 : ℕ) :=
  zDistance_le_half_card_of_twoGen_twoGroup_prod_odd_of_proj_not_isPrincipalTriple
    he hgen hodd hnotP

example {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {e : ℕ} (he : ∀ g : G, (2 ^ e) • g = 0) (hcard : Fintype.card G ≤ 16)
    {a b c : G → F2} (hnotP : ¬ IsPrincipalTriple (toAlg a) (toAlg b) (toAlg c)) :
    (groupCode a b c).zDistance ≤ (Fintype.card G / 2 : ℕ) :=
  zDistance_le_half_card_of_twoGroup_card_le_sixteen_of_not_isPrincipalTriple he hcard hnotP
