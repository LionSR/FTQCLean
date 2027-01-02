/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.GroupAlgebra.Tricycle.WeightThree.Annihilator

/-!
# `d_X ≤ 3` implies `d_Z ≤ d_X` for tricycle codes on abelian groups

Menon et al., *Magic tricycles*, arXiv:2508.10714v2, Thm. `thm::dzdx`; see
`docs/paper-gaps/menon25_tricycle_codes_scope.tex`.

## Main statements

* `Tricycle.exists_addEquiv_zmod_prod_of_twoGen_twoGroup`: a two-generated finite abelian
  2-group is a product of two cyclic groups.
* `Tricycle.exists_periodic_ann_threeTerm_twoGroup`: in characteristic two, `1 + α δ_s + β δ_t`
  has a 2-periodic annihilator.
* `Tricycle.exists_zLogical_of_single_block_weight_three`: a single-block `X`-logical of weight
  three induces a `Z`-logical of weight three.
* `Tricycle.zDistance_le_xDistance_of_xDistance_le_three`,
  `Tricycle.distance_toStabCode_eq_zDistance_of_xDistance_le_three`: if `d_X ≤ 3`, then
  `d_Z ≤ d_X` and `d = d_Z`.
* `Tricycle.zDistance_le_xDistance_of_aug_eq_zero_of_xDistance_odd`: the same for even-weight
  triples with `d_X` odd.
-/

open Finset Matrix Module

namespace Tricycle

/-! ### Part 3: Single-block weight-3 `zOfX` theorem and `d_X ≤ 3 ⇒ d_Z ≤ d_X` -/

section WeightThreeReduction

/-- Ring-level single-block `zOfX` reduction property at a distinguished element `u ∈ R`. -/
def HasSingleBlockReduction (R : Type*) [CommRing R] (u : R) : Prop :=
  ∀ a b c : R, b * u = 0 → c * u = 0 →
    (∃ u₁ v₁ w₁ : R,
      0 = c * u₁ + b * w₁ ∧ 0 = c * v₁ + a * w₁ ∧ u = a * u₁ + b * v₁) →
    (∃ u₂ v₂ w₂ : R,
      0 = c * u₂ + b * w₂ ∧ u = c * v₂ + a * w₂ ∧ 0 = a * u₂ + b * v₂) →
    ∃ μ : R, u = a * μ ∧ 0 = b * μ ∧ 0 = c * μ

private theorem hasSingleBlockReduction_equiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) {u : R} (h : HasSingleBlockReduction R u) :
    HasSingleBlockReduction S (e u) := by
  intro a b c hbu hcu ⟨u₁, v₁, w₁, h10, h11, h12⟩ ⟨u₂, v₂, w₂, h20, h21, h22⟩
  have hbu' : e.symm b * u = 0 := by
    apply e.injective; rw [map_mul, e.apply_symm_apply, map_zero]; exact hbu
  have hcu' : e.symm c * u = 0 := by
    apply e.injective; rw [map_mul, e.apply_symm_apply, map_zero]; exact hcu
  have hz1' : ∃ u₁' v₁' w₁' : R, 0 = e.symm c * u₁' + e.symm b * w₁' ∧
      0 = e.symm c * v₁' + e.symm a * w₁' ∧ u = e.symm a * u₁' + e.symm b * v₁' := by
    refine ⟨e.symm u₁, e.symm v₁, e.symm w₁, ?_, ?_, ?_⟩
    · apply e.injective; simp [h10]
    · apply e.injective; simp [h11]
    · apply e.injective; simp [h12]
  have hz2' : ∃ u₂' v₂' w₂' : R, 0 = e.symm c * u₂' + e.symm b * w₂' ∧
      u = e.symm c * v₂' + e.symm a * w₂' ∧ 0 = e.symm a * u₂' + e.symm b * v₂' := by
    refine ⟨e.symm u₂, e.symm v₂, e.symm w₂, ?_, ?_, ?_⟩
    · apply e.injective; simp [h20]
    · apply e.injective; simp [h21]
    · apply e.injective; simp [h22]
  obtain ⟨μ, hμ0, hμ1, hμ2⟩ := h (e.symm a) (e.symm b) (e.symm c) hbu' hcu' hz1' hz2'
  refine ⟨e μ, ?_, ?_, ?_⟩
  · have := congrArg e hμ0; simpa using this
  · have := congrArg e hμ1; simpa using this
  · have := congrArg e hμ2; simpa using this

private theorem hasSingleBlockReduction_prod {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    {u₁ : R₁} {u₂ : R₂} (h₁ : HasSingleBlockReduction R₁ u₁)
    (h₂ : HasSingleBlockReduction R₂ u₂) :
    HasSingleBlockReduction (R₁ × R₂) (u₁, u₂) := by
  intro a b c hbu hcu ⟨x₁, y₁, z₁, h10, h11, h12⟩ ⟨x₂, y₂, z₂, h20, h21, h22⟩
  obtain ⟨μ₁, ha1, hb1, hc1⟩ :=
    h₁ a.1 b.1 c.1 (congrArg Prod.fst hbu) (congrArg Prod.fst hcu)
      ⟨x₁.1, y₁.1, z₁.1, congrArg Prod.fst h10,
        congrArg Prod.fst h11, congrArg Prod.fst h12⟩
      ⟨x₂.1, y₂.1, z₂.1, congrArg Prod.fst h20,
        congrArg Prod.fst h21, congrArg Prod.fst h22⟩
  obtain ⟨μ₂, ha2, hb2, hc2⟩ :=
    h₂ a.2 b.2 c.2 (congrArg Prod.snd hbu) (congrArg Prod.snd hcu)
      ⟨x₁.2, y₁.2, z₁.2, congrArg Prod.snd h10,
        congrArg Prod.snd h11, congrArg Prod.snd h12⟩
      ⟨x₂.2, y₂.2, z₂.2, congrArg Prod.snd h20,
        congrArg Prod.snd h21, congrArg Prod.snd h22⟩
  exact ⟨(μ₁, μ₂), Prod.ext ha1 ha2, Prod.ext hb1 hb2, Prod.ext hc1 hc2⟩

/-- The single-block reduction for `1 + α δ_s + β δ_t` over an Artinian von Neumann regular
ring of characteristic two, from the case of fields. -/
private theorem hasSingleBlockReduction_of_vnRegular_charTwo_aux.{u}
    {G₂ : Type u} [AddCommGroup G₂] [Finite G₂] {e : ℕ}
    (hexp : ∀ g : G₂, (2 ^ e) • g = 0) (s t : G₂)
    (A : Type u) [CommRing A] [IsArtinianRing A] (h2A : (2 : A) = 0)
    (hvn : ∀ a : A, IsVNRegular a) (α β : A) :
    HasSingleBlockReduction (AddMonoidAlgebra A G₂)
      (1 + AddMonoidAlgebra.single s α + AddMonoidAlgebra.single t β) := by
  classical
  have : Fintype G₂ := Fintype.ofFinite G₂
  refine prop_of_isArtinian_of_isVNRegular
    (fun R _ => ∀ α β : R, HasSingleBlockReduction (AddMonoidAlgebra R G₂)
      (1 + AddMonoidAlgebra.single s α + AddMonoidAlgebra.single t β))
    ?_ ?_ ?_ A h2A hvn ?_ α β
  · intro R S _ _ f h α β
    have hs : ∀ (g : G₂) (c : R), addMonoidAlgebraCoeffEquiv f (AddMonoidAlgebra.single g c) =
        AddMonoidAlgebra.single g (f c) := fun g c => by
      ext x; by_cases hx : g = x <;>
        simp [addMonoidAlgebraCoeffEquiv, AddMonoidAlgebra.coeff_sum,
          AddMonoidAlgebra.coeff_single, Finsupp.single_apply, hx]
    have := hasSingleBlockReduction_equiv (addMonoidAlgebraCoeffEquiv f) (h (f.symm α) (f.symm β))
    simpa only [map_add, map_one, hs, f.apply_symm_apply] using this
  · intro R S _ _ hR hS α β
    let f : AddMonoidAlgebra (R × S) G₂ ≃+* AddMonoidAlgebra R G₂ × AddMonoidAlgebra S G₂ :=
      addMonoidAlgebraProdCoeffEquiv
    have hs : ∀ (g : G₂) (c : R × S), f (AddMonoidAlgebra.single g c) =
        (AddMonoidAlgebra.single g c.1, AddMonoidAlgebra.single g c.2) := fun g c => by
      apply Prod.ext <;>
        (ext x; by_cases hx : g = x <;>
          simp [f, addMonoidAlgebraProdCoeffEquiv, AddMonoidAlgebra.coeff_sum,
            AddMonoidAlgebra.coeff_single, Finsupp.single_apply, hx])
    have := hasSingleBlockReduction_equiv f.symm
      (hasSingleBlockReduction_prod (hR α.1 β.1) (hS α.2 β.2))
    have hmap : f (1 + AddMonoidAlgebra.single s α + AddMonoidAlgebra.single t β) =
        (1 + AddMonoidAlgebra.single s α.1 + AddMonoidAlgebra.single t β.1,
          1 + AddMonoidAlgebra.single s α.2 + AddMonoidAlgebra.single t β.2) := by
      rw [map_add, map_add, map_one, hs, hs]; rfl
    rwa [← hmap, f.symm_apply_apply] at this
  · intro R _ _ α β _ _ _ _ _ _ _
    have : Subsingleton (AddMonoidAlgebra R G₂) :=
      ⟨fun x y => by ext m; exact Subsingleton.elim _ _⟩
    exact ⟨0, Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  · intro K _ h2K α β
    obtain ⟨q, hqu, hqq, hAnn_u, hAnn_q⟩ :=
      exists_periodic_ann_threeTerm_twoGroup h2K hexp s t α β
    have h2R : (2 : AddMonoidAlgebra K G₂) = 0 := by
      rw [← one_add_one_eq_two, AddMonoidAlgebra.one_def, ← AddMonoidAlgebra.single_add,
        one_add_one_eq_two, h2K]
      simp
    intro a b c hbu hcu hz1 hz2
    exact mem_im_hXTranspose_single_of_periodic_ann h2R hqu hqq hAnn_u hAnn_q hbu hcu hz1 hz2

/-- Single-block weight-3 algebraic Koszul reduction (all finite abelian groups `G`):
if `v : G → F2` has Hamming weight `3`, then any single-block Koszul cycle `(v, 0, 0)` whose
`zOfX` images `(0, 0, v)` and `(0, v, 0)` both lie in `im H_Zᵀ` already lies in `im H_Xᵀ`. -/
theorem mem_im_hXTranspose_single_weight_three {G : Type*} [AddCommGroup G] [Fintype G]
    {v : G → F2} (hw : hammingNorm v = 3) :
    HasSingleBlockReduction (AddMonoidAlgebra F2 G) (toAlg v) := by
  classical
  have hcard : (Finset.univ.filter fun g : G => v g ≠ 0).card = 3 := hw
  obtain ⟨g₀, g₁, g₂, h01, h02, h12, hsupp⟩ := Finset.card_eq_three.1 hcard
  have hv_eq : toAlg v = AddMonoidAlgebra.single g₀ (1 : F2) +
      AddMonoidAlgebra.single g₁ (1 : F2) + AddMonoidAlgebra.single g₂ (1 : F2) := by
    ext x
    rw [coeff_toAlg]
    change v x = (AddMonoidAlgebra.single g₀ (1 : F2)).coeff x +
      (AddMonoidAlgebra.single g₁ (1 : F2)).coeff x +
      (AddMonoidAlgebra.single g₂ (1 : F2)).coeff x
    have hmem : v x ≠ 0 ↔ x ∈ ({g₀, g₁, g₂} : Finset G) := by
      rw [← hsupp, Finset.mem_filter]; simp
    by_cases hx0 : x = g₀
    · rw [hx0] at hmem ⊢
      have hv1 : v g₀ = 1 := by
        have hne : v g₀ ≠ 0 := hmem.2 (by simp)
        rcases (by decide : ∀ c : F2, c = 0 ∨ c = 1) (v g₀) with h | h
        · exact absurd h hne
        · exact h
      rw [hv1, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
        AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne h01, Finsupp.single_eq_of_ne h02, add_zero, add_zero]
    · by_cases hx1 : x = g₁
      · rw [hx1] at hmem ⊢
        have hv1 : v g₁ = 1 := by
          have hne : v g₁ ≠ 0 := hmem.2 (by simp)
          rcases (by decide : ∀ c : F2, c = 0 ∨ c = 1) (v g₁) with h | h
          · exact absurd h hne
          · exact h
        rw [hv1, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
          AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne (Ne.symm h01),
          Finsupp.single_eq_same, Finsupp.single_eq_of_ne h12, zero_add, add_zero]
      · by_cases hx2 : x = g₂
        · rw [hx2] at hmem ⊢
          have hv1 : v g₂ = 1 := by
            have hne : v g₂ ≠ 0 := hmem.2 (by simp)
            rcases (by decide : ∀ c : F2, c = 0 ∨ c = 1) (v g₂) with h | h
            · exact absurd h hne
            · exact h
          rw [hv1, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
            AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne (Ne.symm h02),
            Finsupp.single_eq_of_ne (Ne.symm h12), Finsupp.single_eq_same, add_zero, zero_add]
        · have hv0 : v x = 0 := by
            by_contra hne
            have := hmem.1 hne
            simp [hx0, hx1, hx2] at this
          rw [hv0, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
            AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hx0,
            Finsupp.single_eq_of_ne hx1, Finsupp.single_eq_of_ne hx2, add_zero, add_zero]
  let s := g₁ - g₀
  let t := g₂ - g₀
  let e0 : AddMonoidAlgebra F2 G := AddMonoidAlgebra.single g₀ 1
  let e0i : AddMonoidAlgebra F2 G := AddMonoidAlgebra.single (-g₀) 1
  have he0_inv : e0i * e0 = 1 := by
    dsimp only [e0i, e0]
    rw [AddMonoidAlgebra.single_mul_single, neg_add_cancel, one_mul, AddMonoidAlgebra.one_def]
  have hshift : toAlg v = e0 * (1 + AddMonoidAlgebra.single s 1 + AddMonoidAlgebra.single t 1) := by
    rw [hv_eq, mul_add, mul_add, mul_one]
    dsimp only [e0, s, t]
    rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, one_mul]
    have h1 : g₀ + (g₁ - g₀) = g₁ := by abel
    have h2 : g₀ + (g₂ - g₀) = g₂ := by abel
    rw [h1, h2]
  have hred_shift : HasSingleBlockReduction (AddMonoidAlgebra F2 G)
      (1 + AddMonoidAlgebra.single s (1 : F2) + AddMonoidAlgebra.single t (1 : F2)) := by
    obtain ⟨e, G2, Godd, ⟨eqG⟩, hexp, hodd⟩ := exists_twoPart_oddPart_equiv G
    rw [Nat.card_eq_fintype_card] at hodd
    have hvn : ∀ a : AddMonoidAlgebra F2 Godd, IsVNRegular a :=
      exists_isVNRegular_addMonoidAlgebra_of_odd hodd
    have : Finite (AddMonoidAlgebra F2 Godd) := Finite.of_equiv (Godd → F2) toAlg.toEquiv
    let eqFull : AddMonoidAlgebra (AddMonoidAlgebra F2 Godd) G2 ≃+* AddMonoidAlgebra F2 G :=
      addMonoidAlgebraProdGroupEquiv.symm.trans
        (AddMonoidAlgebra.domCongr F2 F2 eqG.symm).toRingEquiv
    let p_s := eqG s
    let p_t := eqG t
    have hred := hasSingleBlockReduction_of_vnRegular_charTwo_aux hexp p_s.1 p_t.1
      (AddMonoidAlgebra F2 Godd) two_eq_zero_addMonoidAlgebra hvn
      (AddMonoidAlgebra.single p_s.2 (1 : F2)) (AddMonoidAlgebra.single p_t.2 (1 : F2))
    have hmap : eqFull (1 + AddMonoidAlgebra.single p_s.1 (AddMonoidAlgebra.single p_s.2 (1 : F2)) +
        AddMonoidAlgebra.single p_t.1 (AddMonoidAlgebra.single p_t.2 (1 : F2))) =
        1 + AddMonoidAlgebra.single s (1 : F2) + AddMonoidAlgebra.single t (1 : F2) := by
      have hs1 : ∀ (x : G),
          eqFull (AddMonoidAlgebra.single (eqG x).1 (AddMonoidAlgebra.single (eqG x).2 (1 : F2))) =
            AddMonoidAlgebra.single x (1 : F2) := fun x => by
        dsimp only [eqFull]
        change (AddMonoidAlgebra.domCongr F2 F2 eqG.symm).toRingEquiv
          (addMonoidAlgebraProdGroupEquiv.symm
            (AddMonoidAlgebra.single (eqG x).1 (AddMonoidAlgebra.single (eqG x).2 (1 : F2)))) = _
        have hstep1 : addMonoidAlgebraProdGroupEquiv.symm
            (AddMonoidAlgebra.single (eqG x).1 (AddMonoidAlgebra.single (eqG x).2 (1 : F2))) =
            AddMonoidAlgebra.single (eqG x) (1 : F2) := by
          apply addMonoidAlgebraProdGroupEquiv.injective
          rw [addMonoidAlgebraProdGroupEquiv.apply_symm_apply]
          ext g₂ gₒ
          simp [addMonoidAlgebraProdGroupEquiv, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
          by_cases h1 : (eqG x).1 = g₂
          · subst h1
            by_cases h2 : (eqG x).2 = gₒ
            · subst h2; simp
            · simp [h2, Prod.ext_iff]
          · simp [h1, Prod.ext_iff]
        rw [hstep1, domCongr_single, eqG.symm_apply_apply]
      rw [map_add, map_add, map_one, hs1 s, hs1 t]
    have htr := hasSingleBlockReduction_equiv eqFull hred
    rwa [hmap] at htr
  intro a b c hbu hcu ⟨u₁, v₁, w₁, h10, h11, h12⟩ ⟨u₂, v₂, w₂, h20, h21, h22⟩
  let u₀ := 1 + AddMonoidAlgebra.single s (1 : F2) + AddMonoidAlgebra.single t (1 : F2)
  have hbu' : b * u₀ = 0 := by
    grind
  have hcu' : c * u₀ = 0 := by
    grind
  have hz1' : ∃ u₁' v₁' w₁', 0 = c * u₁' + b * w₁' ∧ 0 = c * v₁' + a * w₁' ∧
      u₀ = a * u₁' + b * v₁' :=
    ⟨e0i * u₁, e0i * v₁, e0i * w₁,
      by calc 0 = e0i * (c * u₁ + b * w₁) := by rw [← h10, mul_zero]
        _ = c * (e0i * u₁) + b * (e0i * w₁) := by ring,
      by calc 0 = e0i * (c * v₁ + a * w₁) := by rw [← h11, mul_zero]
        _ = c * (e0i * v₁) + a * (e0i * w₁) := by ring,
      by calc u₀ = (e0i * e0) * u₀ := by rw [he0_inv, one_mul]
        _ = e0i * toAlg v := by rw [hshift, mul_assoc]
        _ = e0i * (a * u₁ + b * v₁) := by rw [h12]
        _ = a * (e0i * u₁) + b * (e0i * v₁) := by ring⟩
  have hz2' : ∃ u₂' v₂' w₂', 0 = c * u₂' + b * w₂' ∧ u₀ = c * v₂' + a * w₂' ∧
      0 = a * u₂' + b * v₂' :=
    ⟨e0i * u₂, e0i * v₂, e0i * w₂,
      by calc 0 = e0i * (c * u₂ + b * w₂) := by rw [← h20, mul_zero]
        _ = c * (e0i * u₂) + b * (e0i * w₂) := by ring,
      by calc u₀ = (e0i * e0) * u₀ := by rw [he0_inv, one_mul]
        _ = e0i * toAlg v := by rw [hshift, mul_assoc]
        _ = e0i * (c * v₂ + a * w₂) := by rw [h21]
        _ = c * (e0i * v₂) + a * (e0i * w₂) := by ring,
      by calc 0 = e0i * (a * u₂ + b * v₂) := by rw [← h22, mul_zero]
        _ = a * (e0i * u₂) + b * (e0i * v₂) := by ring⟩
  obtain ⟨μ₀, hμa, hμb, hμc⟩ := hred_shift a b c hbu' hcu' hz1' hz2'
  exact ⟨e0 * μ₀, by rw [hshift, hμa]; ring,
    by calc 0 = e0 * (b * μ₀) := by rw [← hμb, mul_zero]
      _ = b * (e0 * μ₀) := by ring,
    by calc 0 = e0 * (c * μ₀) := by rw [← hμc, mul_zero]
      _ = c * (e0 * μ₀) := by ring⟩

/-- Single-block weight-`3` `zOfX` theorem (all finite abelian groups `G`):
if `x ∈ C_Z.dual \ C_X` has total Hamming weight `3` concentrated in a single sector (the other
two sectors are zero), then at least one of its three `zOfX` images is a nontrivial `Z`-logical
of Hamming weight `≤ 3`. -/
theorem exists_zLogical_of_single_block_weight_three {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {a b c : G → F2} {x : Fin 3 × G → F2}
    (hx : x ∈ (groupCode a b c).C_Z.dual) (hnot : x ∉ (groupCode a b c).C_X)
    (hsingle : (hammingNorm (blk x 0) = 3 ∧ blk x 1 = 0 ∧ blk x 2 = 0) ∨
      (blk x 0 = 0 ∧ hammingNorm (blk x 1) = 3 ∧ blk x 2 = 0) ∨
      (blk x 0 = 0 ∧ blk x 1 = 0 ∧ hammingNorm (blk x 2) = 3)) :
    ∃ j : Fin 3,
      zOfX x j ∈ (groupCode a b c).C_X.dual ∧
      zOfX x j ∉ (groupCode a b c).C_Z ∧
      hammingNorm (zOfX x j) + hammingNorm (blk x j) = hammingNorm x := by
  have hxZ : hZ (circMatrix a) (circMatrix b) (circMatrix c) *ᵥ x = 0 := by
    simpa [groupCode, code, CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator,
      LinearCode.mem_ofCheck] using hx
  have hker := (hZ_mulVec_eq_zero_iff (circMatrix a) (circMatrix b) (circMatrix c) x).1 hxZ
  by_contra hnone
  push Not at hnone
  have hall : ∀ j : Fin 3, zOfX x j ∈ (groupCode a b c).C_Z := fun j => by
    have hmemX : zOfX x j ∈ (groupCode a b c).C_X.dual := by
      rw [groupCode, code, CSSCode.ofCheck_C_X, LinearCode.dual_ofGenerator,
        LinearCode.mem_ofCheck]
      exact hX_mulVec_zOfX a b c hxZ j
    by_contra hjnot
    exact hnone j hmemX hjnot (hammingNorm_zOfX_add x j)
  have hconv : ∀ (j : Fin 3),
      ∃ u v w : AddMonoidAlgebra F2 G,
        toAlg (rev (blk (zOfX x j) 0)) = toAlg c * u + toAlg b * w ∧
        toAlg (rev (blk (zOfX x j) 1)) = toAlg c * v + toAlg a * w ∧
        toAlg (rev (blk (zOfX x j) 2)) = toAlg a * u + toAlg b * v := fun j => by
    have hj := hall j
    rw [groupCode, code, CSSCode.ofCheck_C_Z, mem_ofGenerator_hZ_iff] at hj
    obtain ⟨u, v, w, h0, h1, h2⟩ := hj
    refine ⟨toAlg (rev u), toAlg (rev v), toAlg (rev w), ?_, ?_, ?_⟩
    · have := congrArg (fun t => toAlg (rev t)) h0
      simpa [rev_add, rev_circMatrix_transpose_mulVec, toAlg_circMatrix_mulVec] using this
    · have := congrArg (fun t => toAlg (rev t)) h1
      simpa [rev_add, rev_circMatrix_transpose_mulVec, toAlg_circMatrix_mulVec] using this
    · have := congrArg (fun t => toAlg (rev t)) h2
      simpa [rev_add, rev_circMatrix_transpose_mulVec, toAlg_circMatrix_mulVec] using this
  have hfinish : (∃ μ : AddMonoidAlgebra F2 G,
      toAlg (blk x 0) = toAlg a * μ ∧
      toAlg (blk x 1) = toAlg b * μ ∧
      toAlg (blk x 2) = toAlg c * μ) → False := by
    rintro ⟨μ, hμ0, hμ1, hμ2⟩
    apply hnot
    rw [groupCode, code, CSSCode.ofCheck_C_X, mem_ofGenerator_hX_iff]
    refine ⟨toAlg.symm μ, ?_, ?_, ?_⟩
    · apply toAlg.injective
      rw [toAlg_circMatrix_mulVec, LinearEquiv.apply_symm_apply]; exact hμ0
    · apply toAlg.injective
      rw [toAlg_circMatrix_mulVec, LinearEquiv.apply_symm_apply]; exact hμ1
    · apply toAlg.injective
      rw [toAlg_circMatrix_mulVec, LinearEquiv.apply_symm_apply]; exact hμ2
  rcases hsingle with ⟨hw0, hx1, hx2⟩ | ⟨hx0, hw1, hx2⟩ | ⟨hx0, hx1, hw2⟩
  · have hcx0 : toAlg c * toAlg (blk x 0) = 0 := by
      have h := congrArg toAlg hker.1
      simpa [hx2, toAlg_circMatrix_mulVec] using h
    have hbx0 : toAlg b * toAlg (blk x 0) = 0 := by
      have h := congrArg toAlg hker.2.2
      simpa [hx1, toAlg_circMatrix_mulVec] using h
    have hz1 : ∃ u₁ v₁ w₁ : AddMonoidAlgebra F2 G,
        0 = toAlg c * u₁ + toAlg b * w₁ ∧
        0 = toAlg c * v₁ + toAlg a * w₁ ∧
        toAlg (blk x 0) = toAlg a * u₁ + toAlg b * v₁ := by
      simpa [zOfX, hx2] using hconv 1
    have hz2 : ∃ u₂ v₂ w₂ : AddMonoidAlgebra F2 G,
        0 = toAlg c * u₂ + toAlg b * w₂ ∧
        toAlg (blk x 0) = toAlg c * v₂ + toAlg a * w₂ ∧
        0 = toAlg a * u₂ + toAlg b * v₂ := by
      simpa [zOfX, hx1] using hconv 2
    obtain ⟨μ, h0, h1, h2⟩ :=
      mem_im_hXTranspose_single_weight_three hw0 (toAlg a) (toAlg b) (toAlg c) hbx0 hcx0 hz1 hz2
    exact hfinish ⟨μ, h0, by rw [hx1, map_zero]; exact h1, by rw [hx2, map_zero]; exact h2⟩
  · have hcx1 : toAlg c * toAlg (blk x 1) = 0 := by
      have h := congrArg toAlg hker.2.1
      simpa [hx2, toAlg_circMatrix_mulVec] using h
    have hax1 : toAlg a * toAlg (blk x 1) = 0 := by
      have h := congrArg toAlg hker.2.2
      simpa [hx0, toAlg_circMatrix_mulVec] using h
    have hz1 : ∃ u₁ v₁ w₁ : AddMonoidAlgebra F2 G,
        0 = toAlg c * u₁ + toAlg a * w₁ ∧
        0 = toAlg c * v₁ + toAlg b * w₁ ∧
        toAlg (blk x 1) = toAlg b * u₁ + toAlg a * v₁ := by
      obtain ⟨u₀, v₀, w₀, h0, h1, h2⟩ := hconv 0
      simp only [zOfX, blk_ofBlks_zero, blk_ofBlks_one, blk_ofBlks_two, rev_zero, rev_rev,
        hx2, map_zero] at h0 h1 h2
      exact ⟨v₀, u₀, w₀, h1, h0, by rw [h2]; ring⟩
    have hz2 : ∃ u₂ v₂ w₂ : AddMonoidAlgebra F2 G,
        0 = toAlg c * u₂ + toAlg a * w₂ ∧
        toAlg (blk x 1) = toAlg c * v₂ + toAlg b * w₂ ∧
        0 = toAlg b * u₂ + toAlg a * v₂ := by
      obtain ⟨u₂, v₂, w₂, h0, h1, h2⟩ := hconv 2
      simp only [zOfX, blk_ofBlks_zero, blk_ofBlks_one, blk_ofBlks_two, rev_zero, rev_rev,
        hx0, map_zero] at h0 h1 h2
      exact ⟨v₂, u₂, w₂, h1, h0, by rw [h2]; ring⟩
    obtain ⟨μ, h1, h0, h2⟩ :=
      mem_im_hXTranspose_single_weight_three hw1 (toAlg b) (toAlg a) (toAlg c) hax1 hcx1 hz1 hz2
    exact hfinish ⟨μ, by rw [hx0, map_zero]; exact h0, h1, by rw [hx2, map_zero]; exact h2⟩
  · have hax2 : toAlg a * toAlg (blk x 2) = 0 := by
      have h := congrArg toAlg hker.1
      simpa [hx0, toAlg_circMatrix_mulVec] using h
    have hbx2 : toAlg b * toAlg (blk x 2) = 0 := by
      have h := congrArg toAlg hker.2.1
      simpa [hx1, toAlg_circMatrix_mulVec] using h
    have hz1 : ∃ u₁ v₁ w₁ : AddMonoidAlgebra F2 G,
        0 = toAlg a * u₁ + toAlg b * w₁ ∧
        0 = toAlg a * v₁ + toAlg c * w₁ ∧
        toAlg (blk x 2) = toAlg c * u₁ + toAlg b * v₁ := by
      obtain ⟨u₁, v₁, w₁, h0, h1, h2⟩ := hconv 1
      simp only [zOfX, blk_ofBlks_zero, blk_ofBlks_one, blk_ofBlks_two, rev_zero, rev_rev,
        hx0, map_zero] at h0 h1 h2
      exact ⟨u₁, w₁, v₁, h2, by rw [h1]; ring, h0⟩
    have hz2 : ∃ u₂ v₂ w₂ : AddMonoidAlgebra F2 G,
        0 = toAlg a * u₂ + toAlg b * w₂ ∧
        toAlg (blk x 2) = toAlg a * v₂ + toAlg c * w₂ ∧
        0 = toAlg c * u₂ + toAlg b * v₂ := by
      obtain ⟨u₀, v₀, w₀, h0, h1, h2⟩ := hconv 0
      simp only [zOfX, blk_ofBlks_zero, blk_ofBlks_one, blk_ofBlks_two, rev_zero, rev_rev,
        hx1, map_zero] at h0 h1 h2
      exact ⟨u₀, w₀, v₀, h2, by rw [h1]; ring, h0⟩
    obtain ⟨μ, h2, h1, h0⟩ :=
      mem_im_hXTranspose_single_weight_three hw2 (toAlg c) (toAlg b) (toAlg a) hbx2 hax2 hz1 hz2
    exact hfinish ⟨μ, by rw [hx0, map_zero]; exact h0, by rw [hx1, map_zero]; exact h1, h2⟩

/-- `d_X ≤ 3 ⇒ d_Z ≤ d_X` across all finite abelian groups `G` (Menon et al.
arXiv:2508.10714v2, Theorem `thm::dzdx`, with no restriction on `|G|`, `|G[2]|`, 2-group
structure, or principality): for every finite abelian group `G` and every `a, b, c : G → F2`,
if `(groupCode a b c).xDistance ≤ 3`, then
`(groupCode a b c).zDistance ≤ (groupCode a b c).xDistance`. -/
theorem zDistance_le_xDistance_of_xDistance_le_three {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {a b c : G → F2}
    (hxle : (groupCode a b c).xDistance ≤ 3) :
    (groupCode a b c).zDistance ≤ (groupCode a b c).xDistance := by
  by_cases h2 : (groupCode a b c).xDistance ≤ 2
  · exact zDistance_le_xDistance_of_xDistance_le_two h2
  · have hx3 : (groupCode a b c).xDistance = 3 := by
      cases hd : (groupCode a b c).xDistance with
      | top => rw [hd] at hxle; exact absurd hxle (by decide)
      | coe d =>
        rw [hd] at hxle h2
        have hle3 : d ≤ 3 := by exact_mod_cast hxle
        have hgt2 : ¬ d ≤ 2 := fun h => h2 (by exact_mod_cast h)
        have : d = 3 := by omega
        subst this; rfl
    have hex : ∃ x : Fin 3 × G → F2,
        x ∈ (groupCode a b c).C_Z.dual ∧ x ∉ (groupCode a b c).C_X ∧ hammingNorm x = 3 := by
      by_contra hnone
      push Not at hnone
      have hge4 : (4 : ℕ∞) ≤ (groupCode a b c).xDistance := by
        rw [CSSCode.xDistance, le_iInf_iff]
        rintro ⟨x, hx, hnot⟩
        have hle3 : (3 : ℕ∞) ≤ hammingNorm x := hx3 ▸ CSSCode.xDistance_le hx hnot
        have h3le : 3 ≤ hammingNorm x := by exact_mod_cast hle3
        have hne3 : hammingNorm x ≠ 3 := hnone x hx hnot
        exact_mod_cast (by omega : 4 ≤ hammingNorm x)
      rw [hx3] at hge4
      exact absurd hge4 (by decide)
    obtain ⟨x, hx, hnot, hwx⟩ := hex
    have hxZ : hZ (circMatrix a) (circMatrix b) (circMatrix c) *ᵥ x = 0 := by
      simpa [groupCode, code, CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator,
        LinearCode.mem_ofCheck] using hx
    have hsum := hammingNorm_eq_sum_blk x
    rw [hwx] at hsum
    by_cases h1 : hammingNorm (blk x 0) = 1 ∨ hammingNorm (blk x 1) = 1 ∨
        hammingNorm (blk x 2) = 1
    · rcases h1 with hw | hw | hw
      · exact zDistance_le_xDistance_of_isPrincipalTriple
          (isPrincipalTriple_of_ker_hZ_weight_one hxZ 0 hw)
      · exact zDistance_le_xDistance_of_isPrincipalTriple
          (isPrincipalTriple_of_ker_hZ_weight_one hxZ 1 hw)
      · exact zDistance_le_xDistance_of_isPrincipalTriple
          (isPrincipalTriple_of_ker_hZ_weight_one hxZ 2 hw)
    · push Not at h1
      have hsingle : (hammingNorm (blk x 0) = 3 ∧ blk x 1 = 0 ∧ blk x 2 = 0) ∨
          (blk x 0 = 0 ∧ hammingNorm (blk x 1) = 3 ∧ blk x 2 = 0) ∨
          (blk x 0 = 0 ∧ blk x 1 = 0 ∧ hammingNorm (blk x 2) = 3) := by
        have hsplit : (hammingNorm (blk x 0) = 3 ∧ hammingNorm (blk x 1) = 0 ∧
              hammingNorm (blk x 2) = 0) ∨
            (hammingNorm (blk x 0) = 0 ∧ hammingNorm (blk x 1) = 3 ∧
              hammingNorm (blk x 2) = 0) ∨
            (hammingNorm (blk x 0) = 0 ∧ hammingNorm (blk x 1) = 0 ∧
              hammingNorm (blk x 2) = 3) := by omega
        rcases hsplit with ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩
        · exact Or.inl ⟨a0, hammingNorm_eq_zero.1 a1, hammingNorm_eq_zero.1 a2⟩
        · exact Or.inr (Or.inl ⟨hammingNorm_eq_zero.1 a0, a1, hammingNorm_eq_zero.1 a2⟩)
        · exact Or.inr (Or.inr ⟨hammingNorm_eq_zero.1 a0, hammingNorm_eq_zero.1 a1, a2⟩)
      obtain ⟨j, hjX, hjnot, hjw⟩ :=
        exists_zLogical_of_single_block_weight_three hx hnot hsingle
      have hle : (groupCode a b c).zDistance ≤ (hammingNorm (zOfX x j) : ℕ∞) :=
        CSSCode.zDistance_le hjX hjnot
      have hwj_le : hammingNorm (zOfX x j) ≤ 3 := by omega
      rw [hx3]
      exact hle.trans (by exact_mod_cast hwj_le)

/-- Under `d_X ≤ 3` over any finite abelian group `G`, the overall code distance equals `d_Z`. -/
theorem distance_toStabCode_eq_zDistance_of_xDistance_le_three {G : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G] {a b c : G → F2}
    (hxle : (groupCode a b c).xDistance ≤ 3) :
    (groupCode a b c).toStabCode.distance = (groupCode a b c).zDistance := by
  rw [CSSCode.distance_toStabCode, min_eq_right (zDistance_le_xDistance_of_xDistance_le_three hxle)]

/-- Any hypothetical abelian tricycle counterexample to `d_Z ≤ d_X` over any finite abelian
group `G` must satisfy `4 ≤ d_X`. -/
theorem four_le_xDistance_of_xDistance_lt_zDistance {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {a b c : G → F2}
    (hlt : (groupCode a b c).xDistance < (groupCode a b c).zDistance) :
    (4 : ℕ∞) ≤ (groupCode a b c).xDistance := by
  by_contra hlt4
  have hle3 : (groupCode a b c).xDistance ≤ 3 := by
    cases hd : (groupCode a b c).xDistance with
    | top => rw [hd] at hlt4; exact absurd le_top hlt4
    | coe d =>
      rw [hd] at hlt4
      have : ¬ 4 ≤ d := fun h => hlt4 (by exact_mod_cast h)
      exact_mod_cast (by omega : d ≤ 3)
  exact not_lt_of_ge (zDistance_le_xDistance_of_xDistance_le_three hle3) hlt

end WeightThreeReduction

/-! ### Part 4: Odd-`d_X` reduction for even-weight triples across all abelian groups -/

section UniversalAugOdd

/-- Odd-`d_X` reduction for even-weight triples (all finite abelian groups `G`):
whenever all three defining symbols have even weight (`augAlg (toAlg a) = 0`,
`augAlg (toAlg b) = 0`, `augAlg (toAlg c) = 0`) and `(groupCode a b c).xDistance` is finite and
odd, `(groupCode a b c).zDistance ≤ (groupCode a b c).xDistance`. -/
theorem zDistance_le_xDistance_of_aug_eq_zero_of_xDistance_odd {G : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G] {a b c : G → F2}
    (ha : augAlg (toAlg a) = 0) (hb : augAlg (toAlg b) = 0) (hc : augAlg (toAlg c) = 0)
    {d : ℕ} (hd : (groupCode a b c).xDistance = d) (hodd : Odd d) :
    (groupCode a b c).zDistance ≤ (groupCode a b c).xDistance := by
  have hex : ∃ x : Fin 3 × G → F2,
      x ∈ (groupCode a b c).C_Z.dual ∧ x ∉ (groupCode a b c).C_X ∧ hammingNorm x = d := by
    by_contra hnone
    push Not at hnone
    have hge : ((d + 1 : ℕ) : ℕ∞) ≤ (groupCode a b c).xDistance := by
      rw [CSSCode.xDistance, le_iInf_iff]
      rintro ⟨x, hx, hnot⟩
      have hle : (d : ℕ∞) ≤ hammingNorm x := hd ▸ CSSCode.xDistance_le hx hnot
      have hdle : d ≤ hammingNorm x := by exact_mod_cast hle
      have hne : hammingNorm x ≠ d := hnone x hx hnot
      exact_mod_cast (by omega : d + 1 ≤ hammingNorm x)
    rw [hd] at hge
    have : d + 1 ≤ d := by exact_mod_cast hge
    omega
  obtain ⟨x, hx, _, hwx⟩ := hex
  have hxZ : hZ (circMatrix a) (circMatrix b) (circMatrix c) *ᵥ x = 0 := by
    simpa [groupCode, code, CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator,
      LinearCode.mem_ofCheck] using hx
  have hsum := hammingNorm_eq_sum_blk x
  rw [hwx] at hsum
  have hblk_odd : Odd (hammingNorm (blk x 0)) ∨ Odd (hammingNorm (blk x 1)) ∨
      Odd (hammingNorm (blk x 2)) := by
    by_contra hall
    push Not at hall
    have hev : Even d := by
      rw [hsum]
      exact (hall.1.add hall.2.1).add hall.2.2
    exact Nat.not_even_iff_odd.2 hodd hev
  have hnot_mem_C_Z : ∀ (j : Fin 3) (k : Fin 3),
      Odd (hammingNorm (blk (zOfX x j) k)) → zOfX x j ∉ (groupCode a b c).C_Z := by
    intro j k hk hmem
    rw [groupCode, code, CSSCode.ofCheck_C_Z, mem_ofGenerator_hZ_iff] at hmem
    obtain ⟨u, v, w, h0, h1, h2⟩ := hmem
    have haug_zero : ∀ f : G → F2, augHom (toAlg f) = 0 → ¬ Odd (hammingNorm f) := by
      intro f h0 hof
      have h1 : (∑ g : G, f g) = 1 := (sum_eq_one_iff_odd_hammingNorm f).2 hof
      have h0' : (∑ g : G, f g) = 0 := by simpa [augHom_apply] using h0
      rw [h0'] at h1
      exact zero_ne_one h1
    have haug_rev : ∀ f : G → F2, augHom (toAlg (rev f)) = augHom (toAlg f) := fun f => by
      rw [augHom_apply, augHom_apply]
      simp_rw [coeff_toAlg, rev]
      exact Fintype.sum_equiv (Equiv.neg G) (fun g => f (-g)) f (fun _ => rfl)
    have haK : augHom (toAlg a) = 0 := (augAlg_eq_augHom _).symm.trans ha
    have hbK : augHom (toAlg b) = 0 := (augAlg_eq_augHom _).symm.trans hb
    have hcK : augHom (toAlg c) = 0 := (augAlg_eq_augHom _).symm.trans hc
    fin_cases k
    · apply haug_zero (blk (zOfX x j) 0) _ hk
      rw [← haug_rev]
      have h' := congrArg (fun t => toAlg (rev t)) h0
      simp only [rev_add, rev_circMatrix_transpose_mulVec, map_add, toAlg_circMatrix_mulVec] at h'
      rw [h', map_add, map_mul, map_mul, hcK, hbK, zero_mul, zero_mul, add_zero]
    · apply haug_zero (blk (zOfX x j) 1) _ hk
      rw [← haug_rev]
      have h' := congrArg (fun t => toAlg (rev t)) h1
      simp only [rev_add, rev_circMatrix_transpose_mulVec, map_add, toAlg_circMatrix_mulVec] at h'
      rw [h', map_add, map_mul, map_mul, hcK, haK, zero_mul, zero_mul, add_zero]
    · apply haug_zero (blk (zOfX x j) 2) _ hk
      rw [← haug_rev]
      have h' := congrArg (fun t => toAlg (rev t)) h2
      simp only [rev_add, rev_circMatrix_transpose_mulVec, map_add, toAlg_circMatrix_mulVec] at h'
      rw [h', map_add, map_mul, map_mul, haK, hbK, zero_mul, zero_mul, add_zero]
  have hmemX : ∀ j : Fin 3, zOfX x j ∈ (groupCode a b c).C_X.dual := fun j => by
    rw [groupCode, code, CSSCode.ofCheck_C_X, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
    exact hX_mulVec_zOfX a b c hxZ j
  have hbound : ∀ j : Fin 3, zOfX x j ∉ (groupCode a b c).C_Z →
      (groupCode a b c).zDistance ≤ (groupCode a b c).xDistance := fun j hjnot => by
    have hle := CSSCode.zDistance_le (hmemX j) hjnot
    have hw := hammingNorm_zOfX_add x j
    have hwle : hammingNorm (zOfX x j) ≤ d := by omega
    rw [hd]
    exact hle.trans (by exact_mod_cast hwle)
  rcases hblk_odd with ho0 | ho1 | ho2
  · exact hbound 1 (hnot_mem_C_Z 1 2 (by simpa [zOfX, hammingNorm_rev] using ho0))
  · exact hbound 0 (hnot_mem_C_Z 0 2 (by simpa [zOfX, hammingNorm_rev] using ho1))
  · exact hbound 0 (hnot_mem_C_Z 0 1 (by simpa [zOfX, hammingNorm_rev] using ho2))

end UniversalAugOdd

end Tricycle
