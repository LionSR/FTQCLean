/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.TricycleDistributivityExact
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.GroupTheory.Index

/-!
# Characteristic-2 field classification, unit-block reduction, and `ℤ₂ × ℤ₂` tricycle distance

This module extends `Stabilizer/TricyclePrincipal.lean` and
`Stabilizer/TricycleDistributivityExact.lean` in three directions addressing open questions in
Menon et al., *Magic tricycles*, arXiv:2508.10714v2 (see
`docs/paper-gaps/menon25_tricycle_codes_scope.tex`):

1. **Complete characteristic-2 field (`𝔽_{2^k}` and arbitrary `CharP K 2`) classification:**
   Using finite-dimensional Peirce idempotent splitting (`Module.finrank K`) over Maschke-regular
   `K[G_odd]` together with the chain-ring SNF theorem of `TricycleDistributivityExact.lean` and a
   universal 3-line ideal-squaring obstruction `(1 + g₁, 1 + g₂)`, we prove for *every* field `K`
   of characteristic `2` (finite `𝔽_{2^k}` or infinite) and *every* finite abelian group `N`:
   `HasTricycleDistributivity (AddMonoidAlgebra K N)` `↔` `Fintype.card {g : N // g + g = 0} ≤ 2`
   `↔` `IsPrincipalIdealRing (AddMonoidAlgebra K N)`
   (`Tricycle.prop_addMonoidAlgebra_charTwo_of_twoTorsion_le_two`,
   `Tricycle.isPrincipalIdealRing_addMonoidAlgebra_charTwo_iff_twoTorsion_le_two`,
   `Tricycle.ker_inf_sup_eq_addMonoidAlgebra_charTwo_of_twoTorsion_le_two`,
   `Tricycle.distributivity_addMonoidAlgebra_charTwo_iff_twoTorsion_le_two`,
   `Tricycle.distributivity_addMonoidAlgebra_charTwo_iff_isPrincipalIdealRing`).

2. **Universal unit-block principal-triple criterion and 2-group parity (all finite abelian `G`):**
   With *no* restriction on `|G[2]|`, if any `x ∈ ker H_Z` of `Tricycle.groupCode a b c` has a
   block `blk x j` whose group-algebra element is a unit in `𝔽₂[G]` (in particular, any block of
   Hamming weight `1`, or any odd-weight block when `G` is a finite abelian 2-group), then
   `(toAlg a, toAlg b, toAlg c)` is automatically a principal triple
   (`Tricycle.isPrincipalTriple_of_ker_hZ_isUnit`,
   `Tricycle.isPrincipalTriple_of_ker_hZ_weight_one`). Consequently:
   * For every finite abelian group `G` and non-principal triple `(a, b, c)`, `2 ≤ d_X`
     (`Tricycle.two_le_xDistance_of_not_isPrincipalTriple`), so `d_X = 1 ⇒ d_Z = 1 ≤ d_X`
     unconditionally (`Tricycle.zDistance_le_xDistance_of_xDistance_eq_one`).
   * For every finite abelian 2-group `G` and non-principal triple `(a, b, c)`, every block of
     every `X`-logical has even Hamming weight
     (`Tricycle.even_hammingNorm_blk_of_twoGroup_of_not_isPrincipalTriple`), so any finite odd
     `d_X` forces `IsPrincipalTriple`, `d_Z ≤ d_X`, and `k = 3 · dim(commonKer)`
     (`Tricycle.zDistance_le_xDistance_of_twoGroup_of_xDistance_odd`).

3. **Unconditional Theorem `thm::dzdx` (`d_Z ≤ d_X`) for `G = ℤ₂ × ℤ₂` and all abelian groups
   of order `≤ 7`:**
   Even though both Menon et al.'s distributivity lemma and the direct `zOfX` map fail on
   `G = ℤ₂ × ℤ₂`, a purely algebraic local-ring argument proves `d_Z ≤ 2` for every non-principal
   triple over `𝔽₂[ℤ₂ × ℤ₂]` (`Tricycle.zDistance_le_two_of_not_isPrincipalTriple_v4`), giving
   unconditional `d_Z ≤ d_X` and `d = d_Z` for every tricycle code on `ℤ₂ × ℤ₂`
   (`Tricycle.zDistance_le_xDistance_v4`, `Tricycle.distance_toStabCode_eq_zDistance_v4`) and
   hence for *every* finite abelian group of order `≤ 7`
   (`Tricycle.zDistance_le_xDistance_of_card_le_seven`,
   `Tricycle.distance_toStabCode_eq_zDistance_of_card_le_seven`).
-/

open Finset Matrix Module
open scoped Kronecker

namespace Tricycle

private theorem f2_cases : ∀ c : F2, c = 0 ∨ c = 1 := by decide

private theorem coeff_finset_sum {R G ι : Type*} [Semiring R] (s : Finset ι)
    (f : ι → AddMonoidAlgebra R G) (g : G) :
    (∑ i ∈ s, f i).coeff g = ∑ i ∈ s, (f i).coeff g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl

/-! ### Part 1: Structural classification over arbitrary characteristic-2 fields `K` (`𝔽_{2^k}`) -/

section CharTwoField

@[instance_reducible]
private def peirceRingModule {K A : Type*} [CommRing K] [CommRing A] [Module K A]
    [SMulCommClass K A A] {e : A} (he : e * e = e) :
    letI : CommRing (PeirceRing e) := peirceRingCommRing he
    Module K (PeirceRing e) := by
  letI : CommRing (PeirceRing e) := peirceRingCommRing he
  exact
    { smul := fun k x => ⟨k • x.val, by rw [mul_smul_comm, x.idem_mul]⟩
      one_smul := fun x => PeirceRing.ext (one_smul K x.val)
      mul_smul := fun r s x => PeirceRing.ext (mul_smul r s x.val)
      smul_zero := fun r => PeirceRing.ext (smul_zero r)
      smul_add := fun r x y => PeirceRing.ext (smul_add r x.val y.val)
      add_smul := fun r s x => PeirceRing.ext (add_smul r s x.val)
      zero_smul := fun x => PeirceRing.ext (zero_smul K x.val) }

private theorem peirceRingSMulCommClass {K A : Type*} [CommRing K] [CommRing A] [Module K A]
    [SMulCommClass K A A] {e : A} (he : e * e = e) :
    letI : CommRing (PeirceRing e) := peirceRingCommRing he
    letI : Module K (PeirceRing e) := peirceRingModule he
    SMulCommClass K (PeirceRing e) (PeirceRing e) := by
  let : CommRing (PeirceRing e) := peirceRingCommRing he
  let : Module K (PeirceRing e) := peirceRingModule he
  exact ⟨fun k x y => PeirceRing.ext (by
    change k • (x.val * y.val) = x.val * (k • y.val)
    exact (mul_smul_comm k x.val y.val).symm)⟩

private def peirceRingLinearEquiv {K A : Type*} [CommRing K] [CommRing A] [Module K A]
    [SMulCommClass K A A] {e : A} (he : e * e = e) :
    letI he' : (1 - e) * (1 - e) = 1 - e := by
      calc
        (1 - e) * (1 - e) = 1 - 2 * e + e * e := by ring
        _ = 1 - 2 * e + e := by rw [he]
        _ = 1 - e := by ring
    letI : CommRing (PeirceRing e) := peirceRingCommRing he
    letI : CommRing (PeirceRing (1 - e)) := peirceRingCommRing he'
    letI : Module K (PeirceRing e) := peirceRingModule he
    letI : Module K (PeirceRing (1 - e)) := peirceRingModule he'
    A ≃ₗ[K] PeirceRing e × PeirceRing (1 - e) := by
  let he' : (1 - e) * (1 - e) = 1 - e := by
    calc
      (1 - e) * (1 - e) = 1 - 2 * e + e * e := by ring
      _ = 1 - 2 * e + e := by rw [he]
      _ = 1 - e := by ring
  letI : CommRing (PeirceRing e) := peirceRingCommRing he
  letI : CommRing (PeirceRing (1 - e)) := peirceRingCommRing he'
  letI : Module K (PeirceRing e) := peirceRingModule he
  letI : Module K (PeirceRing (1 - e)) := peirceRingModule he'
  let eqR := peirceRingEquiv he
  refine
    { toFun := eqR
      invFun := eqR.symm
      left_inv := eqR.left_inv
      right_inv := eqR.right_inv
      map_add' := eqR.map_add
      map_smul' := fun k a => by
        refine Prod.ext ?_ ?_
        · apply PeirceRing.ext
          change e * (k • a) = k • (e * a)
          exact mul_smul_comm k e a
        · apply PeirceRing.ext
          change (1 - e) * (k • a) = k • ((1 - e) * a)
          exact mul_smul_comm k (1 - e) a }

private theorem prop_addMonoidAlgebra_of_vnRegular_charTwo_finrank_aux.{u, v}
    (K : Type u) [Field K]
    (P : ∀ (R : Type (max u v)) [CommRing R], Prop)
    (hEquiv : ∀ {R S : Type (max u v)} [CommRing R] [CommRing S], R ≃+* S → P R → P S)
    (hProd : ∀ {R S : Type (max u v)} [CommRing R] [CommRing S], P R → P S → P (R × S))
    (hSubsing : ∀ {R : Type (max u v)} [CommRing R] [Subsingleton R], P R)
    {C : Type v} [AddCommGroup C] [Finite C] [IsAddCyclic C]
    (hField : ∀ {L : Type (max u v)} [Field L], (2 : L) = 0 → P (AddMonoidAlgebra L C)) :
    ∀ (d : ℕ) (A : Type (max u v)) [CommRing A] [Module K A] [SMulCommClass K A A]
      [Module.Finite K A],
      Module.finrank K A ≤ d → (2 : A) = 0 → (∀ a : A, IsVNRegular a) →
      P (AddMonoidAlgebra A C) := by
  have := Fintype.ofFinite C
  intro d
  induction d with
  | zero =>
    intro A _ _ _ _ hle _ _
    have hzero : Module.finrank K A = 0 := by omega
    have : Subsingleton A := Module.finrank_zero_iff.1 hzero
    have : Subsingleton (AddMonoidAlgebra A C) :=
      ⟨fun x y => by ext m; exact Subsingleton.elim _ _⟩
    exact hSubsing
  | succ d ih =>
    intro A _ _ _ _ hle h2A hvn
    by_cases hnt : Nontrivial A
    · by_cases hfield : ∀ a : A, a ≠ 0 → IsUnit a
      · have hisf : IsField A :=
          { exists_pair_ne := Nontrivial.exists_pair_ne
            mul_comm := mul_comm
            mul_inv_cancel := fun {a} ha => by
              obtain ⟨u, rfl⟩ := hfield a ha
              exact ⟨u.inv, u.val_inv⟩ }
        let : Field A := hisf.toField
        exact hField h2A
      · push Not at hfield
        obtain ⟨a, ha0, ha_not_unit⟩ := hfield
        obtain ⟨q, hq⟩ := hvn a
        let e : A := a * q
        have he : e * e = e := by
          calc
            (a * q) * (a * q) = (a * q * a) * q := by ring
            _ = a * q := by rw [hq]
        have he0 : e ≠ 0 := fun h => ha0 (by dsimp [e] at h; rw [← hq, h, zero_mul])
        have he1 : e ≠ 1 := fun h => ha_not_unit (isUnit_iff_exists_inv.2 ⟨q, h⟩)
        have he' : (1 - e) * (1 - e) = 1 - e := by
          calc
            (1 - e) * (1 - e) = 1 - 2 * e + e * e := by ring
            _ = 1 - 2 * e + e := by rw [he]
            _ = 1 - e := by ring
        let : CommRing (PeirceRing e) := peirceRingCommRing he
        let : CommRing (PeirceRing (1 - e)) := peirceRingCommRing he'
        let : Module K (PeirceRing e) := peirceRingModule he
        let : Module K (PeirceRing (1 - e)) := peirceRingModule he'
        let : SMulCommClass K (PeirceRing e) (PeirceRing e) := peirceRingSMulCommClass he
        let : SMulCommClass K (PeirceRing (1 - e)) (PeirceRing (1 - e)) :=
          peirceRingSMulCommClass he'
        let eqR := peirceRingEquiv he
        let eqL := peirceRingLinearEquiv (K := K) he
        have : Module.Finite K (PeirceRing e) :=
          Module.Finite.of_surjective
            ((LinearMap.fst K (PeirceRing e) (PeirceRing (1 - e))).comp eqL.toLinearMap)
            (Prod.fst_surjective.comp eqL.surjective)
        have : Module.Finite K (PeirceRing (1 - e)) :=
          Module.Finite.of_surjective
            ((LinearMap.snd K (PeirceRing e) (PeirceRing (1 - e))).comp eqL.toLinearMap)
            (Prod.snd_surjective.comp eqL.surjective)
        have : Nontrivial (PeirceRing e) :=
          ⟨⟨⟨0, mul_zero e⟩, ⟨e, he⟩, fun h => he0 (congrArg PeirceRing.val h).symm⟩⟩
        have h1e0 : 1 - e ≠ 0 := sub_ne_zero.2 he1.symm
        have : Nontrivial (PeirceRing (1 - e)) :=
          ⟨⟨⟨0, mul_zero (1 - e)⟩, ⟨1 - e, he'⟩, fun h => h1e0 (congrArg PeirceRing.val h).symm⟩⟩
        have hfin_sum : Module.finrank K A =
            Module.finrank K (PeirceRing e) + Module.finrank K (PeirceRing (1 - e)) := by
          rw [eqL.finrank_eq, Module.finrank_prod]
        have hpos1 : 0 < Module.finrank K (PeirceRing e) := Module.finrank_pos
        have hpos2 : 0 < Module.finrank K (PeirceRing (1 - e)) := Module.finrank_pos
        have hle1 : Module.finrank K (PeirceRing e) ≤ d := by omega
        have hle2 : Module.finrank K (PeirceRing (1 - e)) ≤ d := by omega
        have h2_1 : (2 : PeirceRing e) = 0 := by
          rw [← one_add_one_eq_two]
          apply PeirceRing.ext
          change e + e = 0
          rw [← two_mul, h2A, zero_mul]
        have h2_2 : (2 : PeirceRing (1 - e)) = 0 := by
          rw [← one_add_one_eq_two]
          apply PeirceRing.ext
          change (1 - e) + (1 - e) = 0
          rw [← two_mul, h2A, zero_mul]
        have hvn1 : ∀ x : PeirceRing e, IsVNRegular x := fun ⟨x, hx⟩ => by
          obtain ⟨r, hr⟩ := hvn x
          refine ⟨⟨e * r, by rw [← mul_assoc, he]⟩, ?_⟩
          change (⟨x * (e * r) * x, _⟩ : PeirceRing e) = ⟨x, hx⟩
          congr 1
          calc
            x * (e * r) * x = (e * x) * r * x := by ring
            _ = x * r * x := by rw [hx]
            _ = x := hr
        have hvn2 : ∀ x : PeirceRing (1 - e), IsVNRegular x := fun ⟨x, hx⟩ => by
          obtain ⟨r, hr⟩ := hvn x
          refine ⟨⟨(1 - e) * r, by rw [← mul_assoc, he']⟩, ?_⟩
          change (⟨x * ((1 - e) * r) * x, _⟩ : PeirceRing (1 - e)) = ⟨x, hx⟩
          congr 1
          calc
            x * ((1 - e) * r) * x = ((1 - e) * x) * r * x := by ring
            _ = x * r * x := by rw [hx]
            _ = x := hr
        have hp1 : P (AddMonoidAlgebra (PeirceRing e) C) := ih (PeirceRing e) hle1 h2_1 hvn1
        have hp2 : P (AddMonoidAlgebra (PeirceRing (1 - e)) C) :=
          ih (PeirceRing (1 - e)) hle2 h2_2 hvn2
        let eFull : AddMonoidAlgebra A C ≃+*
            AddMonoidAlgebra (PeirceRing e) C × AddMonoidAlgebra (PeirceRing (1 - e)) C :=
          (addMonoidAlgebraCoeffEquiv eqR).trans addMonoidAlgebraProdCoeffEquiv
        exact hEquiv eFull.symm (hProd hp1 hp2)
    · rw [not_nontrivial_iff_subsingleton] at hnt
      have : Subsingleton A := hnt
      have : Subsingleton (AddMonoidAlgebra A C) :=
        ⟨fun x y => by ext m; exact Subsingleton.elim _ _⟩
      exact hSubsing

/-- **Structural decomposition principle over any characteristic-2 field `K`** (including every
finite field `𝔽_{2^k}`): any ring property `P` preserved by ring equivalences and finite products,
holding for subsingleton rings and for `AddMonoidAlgebra L C` whenever `L` is a characteristic-2
field and `C` is a finite cyclic 2-group, holds for `AddMonoidAlgebra K G` whenever
`Fintype.card {g : G // g + g = 0} ≤ 2`. -/
theorem prop_addMonoidAlgebra_charTwo_of_twoTorsion_le_two.{u, v}
    (K : Type u) [Field K] [CharP K 2]
    (P : ∀ (R : Type (max u v)) [CommRing R], Prop)
    (hEquiv : ∀ {R S : Type (max u v)} [CommRing R] [CommRing S], R ≃+* S → P R → P S)
    (hProd : ∀ {R S : Type (max u v)} [CommRing R] [CommRing S], P R → P S → P (R × S))
    (hSubsing : ∀ {R : Type (max u v)} [CommRing R] [Subsingleton R], P R)
    (hField : ∀ {L : Type (max u v)} [Field L], (2 : L) = 0 →
      ∀ {C : Type v} [AddCommGroup C] [Fintype C] [IsAddCyclic C] (e : ℕ),
        (∀ g : C, (2 ^ e) • g = 0) → P (AddMonoidAlgebra L C))
    {G : Type v} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (h2 : Fintype.card {g : G // g + g = 0} ≤ 2) :
    P (AddMonoidAlgebra K G) := by
  classical
  obtain ⟨e, G2, Godd, ⟨eqG⟩, hexp, hodd⟩ := exists_twoPart_oddPart_equiv G
  rw [Nat.card_eq_fintype_card] at hodd
  have h2_G2 : Fintype.card {x : G2 // x + x = 0} ≤ 2 := by
    let inj : {x : G2 // x + x = 0} → {g : G // g + g = 0} :=
      fun x => ⟨x.val.val, congrArg Subtype.val x.property⟩
    have hinj : Function.Injective inj := fun x y h => by
      have h' : x.val.val = y.val.val := congrArg (fun t : {g : G // g + g = 0} => t.val) h
      exact Subtype.ext (Subtype.ext h')
    exact (Fintype.card_le_of_injective inj hinj).trans h2
  have : IsAddCyclic G2 := isAddCyclic_of_twoPower_of_twoTorsion_le_two hexp h2_G2
  have hvn : ∀ a : AddMonoidAlgebra K Godd, IsVNRegular a :=
    exists_isVNRegular_addMonoidAlgebra_charTwo hodd
  have h2K : (2 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 2
  have h2A : (2 : AddMonoidAlgebra K Godd) = 0 := by
    rw [← one_add_one_eq_two]
    ext g
    change (1 : AddMonoidAlgebra K Godd).coeff g + (1 : AddMonoidAlgebra K Godd).coeff g = 0
    rw [← two_mul, h2K, zero_mul]
  let eFun : AddMonoidAlgebra K Godd ≃ₗ[K] (Godd → K) :=
    { toFun := fun r g => r.coeff g
      invFun := fun f => ∑ g : Godd, AddMonoidAlgebra.single g (f g)
      left_inv := fun r => by
        ext g
        dsimp only
        rw [coeff_finset_sum, Finset.sum_eq_single g]
        · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
        · intro y _ hy
          rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hy.symm]
        · simp
      right_inv := fun f => by
        funext g
        dsimp only
        rw [coeff_finset_sum, Finset.sum_eq_single g]
        · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
        · intro y _ hy
          rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hy.symm]
        · simp
      map_add' := fun _ _ => by funext g; rfl
      map_smul' := fun _ _ => by funext g; rfl }
  have : Module.Finite K (AddMonoidAlgebra K Godd) := Module.Finite.equiv eFun.symm
  have hP_prod : P (AddMonoidAlgebra (AddMonoidAlgebra K Godd) G2) :=
    prop_addMonoidAlgebra_of_vnRegular_charTwo_finrank_aux K P hEquiv hProd hSubsing
      (fun {L} _ h2L => hField h2L e hexp)
      (Module.finrank K (AddMonoidAlgebra K Godd)) (AddMonoidAlgebra K Godd)
      le_rfl h2A hvn
  let eDom : AddMonoidAlgebra K G ≃+* AddMonoidAlgebra K (G2 × Godd) :=
    (AddMonoidAlgebra.domCongr K K eqG).toRingEquiv
  let eFull : AddMonoidAlgebra K G ≃+* AddMonoidAlgebra (AddMonoidAlgebra K Godd) G2 :=
    eDom.trans addMonoidAlgebraProdGroupEquiv
  exact hEquiv eFull.symm hP_prod

/-- **Sufficiency (`⇐`) over any characteristic-2 field `K`**: `AddMonoidAlgebra K G` is a
principal ideal ring whenever `Fintype.card {g : G // g + g = 0} ≤ 2`. -/
theorem isPrincipalIdealRing_addMonoidAlgebra_charTwo_of_twoTorsion_le_two
    {K G : Type*} [Field K] [CharP K 2] [AddCommGroup G] [Fintype G] [DecidableEq G]
    (h2 : Fintype.card {g : G // g + g = 0} ≤ 2) :
    IsPrincipalIdealRing (AddMonoidAlgebra K G) :=
  prop_addMonoidAlgebra_charTwo_of_twoTorsion_le_two K
    (fun R _ => IsPrincipalIdealRing R)
    (fun e _ => IsPrincipalIdealRing.of_surjective e.toRingHom e.surjective)
    (fun _ _ => isPrincipalIdealRing_prod)
    (fun {R} _ _ => ⟨fun I => ⟨⟨0, by ext x; rw [Subsingleton.elim x 0]; simp⟩⟩⟩)
    (fun {L} _ _ {C} _ _ _ _ _ => isPrincipalIdealRing_addMonoidAlgebra_of_field_of_isAddCyclic)
    h2

/-- **Menon et al.'s distributivity lemma over `K[N]` for any characteristic-2 field `K` (including
every `𝔽_{2^k}`)** and every finite abelian group `N` with cyclic Sylow 2-subgroup
(`|N[2]| ≤ 2`). -/
theorem ker_inf_sup_eq_addMonoidAlgebra_charTwo_of_twoTorsion_le_two.{v₁, v₂, v₃, u, w}
    {K : Type u} [Field K] [CharP K 2] {N : Type w} [AddCommGroup N] [Fintype N] [DecidableEq N]
    {α : Type v₁} {β : Type v₂} {γ : Type v₃}
    [Fintype α] [Fintype β] [Fintype γ] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (h2 : Fintype.card {g : N // g + g = 0} ≤ 2)
    (A₁ : Matrix α α (AddMonoidAlgebra K N))
    (B₁ : Matrix β β (AddMonoidAlgebra K N))
    (C₁ : Matrix γ γ (AddMonoidAlgebra K N)) :
    let R := AddMonoidAlgebra K N
    let TA : Matrix ((α × β) × γ) ((α × β) × γ) R := (A₁ ⊗ₖ (1 : Matrix β β R)) ⊗ₖ 1
    let TB : Matrix ((α × β) × γ) ((α × β) × γ) R := ((1 : Matrix α α R) ⊗ₖ B₁) ⊗ₖ 1
    let TC : Matrix ((α × β) × γ) ((α × β) × γ) R := ((1 : Matrix α α R) ⊗ₖ 1) ⊗ₖ C₁
    LinearMap.ker TA.mulVecLin ⊓ (LinearMap.ker TB.mulVecLin ⊔ LinearMap.ker TC.mulVecLin) =
      LinearMap.ker TA.mulVecLin ⊓ LinearMap.ker TB.mulVecLin ⊔
        LinearMap.ker TA.mulVecLin ⊓ LinearMap.ker TC.mulVecLin := by
  have hD : HasTricycleDistributivity.{v₁, v₂, v₃} (AddMonoidAlgebra K N) :=
    prop_addMonoidAlgebra_charTwo_of_twoTorsion_le_two K
      (fun R _ => HasTricycleDistributivity.{v₁, v₂, v₃} R)
      (fun e hR => hasTricycleDistributivity_of_ringEquiv e hR)
      (fun hR hS => hasTricycleDistributivity_prod hR hS)
      (fun {R} _ _ => by
        intro α' β' γ' _ _ _ _ _ _ A' B' C'
        ext x
        constructor <;> (intro _; rw [Subsingleton.elim x 0]; exact Submodule.zero_mem _))
      (fun {L} _ h2L {C} _ _ _ e hexp => by
        intro α' β' γ' _ _ _ _ _ _ A' B' C'
        exact ker_inf_sup_eq_of_isChainRing
          (isChainRing_addMonoidAlgebra_of_charTwo_field_twoPower_cyclic h2L hexp) A' B' C')
      h2
  exact hD α β γ A₁ B₁ C₁

/-- Menon et al.'s distributivity lemma holds over `K[N]` for any characteristic-2 field `K` and
every finite cyclic group `N` (even or odd order). -/
theorem ker_inf_sup_eq_addMonoidAlgebra_charTwo_of_isAddCyclic
    {K N α β γ : Type*} [Field K] [CharP K 2] [AddCommGroup N] [Finite N] [IsAddCyclic N]
    [Fintype α] [Fintype β] [Fintype γ] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (A₁ : Matrix α α (AddMonoidAlgebra K N))
    (B₁ : Matrix β β (AddMonoidAlgebra K N))
    (C₁ : Matrix γ γ (AddMonoidAlgebra K N)) :
    let R := AddMonoidAlgebra K N
    let TA : Matrix ((α × β) × γ) ((α × β) × γ) R := (A₁ ⊗ₖ (1 : Matrix β β R)) ⊗ₖ 1
    let TB : Matrix ((α × β) × γ) ((α × β) × γ) R := ((1 : Matrix α α R) ⊗ₖ B₁) ⊗ₖ 1
    let TC : Matrix ((α × β) × γ) ((α × β) × γ) R := ((1 : Matrix α α R) ⊗ₖ 1) ⊗ₖ C₁
    LinearMap.ker TA.mulVecLin ⊓ (LinearMap.ker TB.mulVecLin ⊔ LinearMap.ker TC.mulVecLin) =
      LinearMap.ker TA.mulVecLin ⊓ LinearMap.ker TB.mulVecLin ⊔
        LinearMap.ker TA.mulVecLin ⊓ LinearMap.ker TC.mulVecLin := by
  classical
  have := Fintype.ofFinite N
  exact ker_inf_sup_eq_addMonoidAlgebra_charTwo_of_twoTorsion_le_two
    twoTorsion_le_two_of_isAddCyclic A₁ B₁ C₁

/-- Menon et al.'s distributivity lemma holds over `K[ZMod n]` for any characteristic-2 field `K`
and every `n ≥ 1`. -/
theorem ker_inf_sup_eq_addMonoidAlgebra_charTwo_zmod (K : Type*) [Field K] [CharP K 2]
    (n : ℕ) [NeZero n] {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (A₁ : Matrix α α (AddMonoidAlgebra K (ZMod n)))
    (B₁ : Matrix β β (AddMonoidAlgebra K (ZMod n)))
    (C₁ : Matrix γ γ (AddMonoidAlgebra K (ZMod n))) :
    let R := AddMonoidAlgebra K (ZMod n)
    let TA : Matrix ((α × β) × γ) ((α × β) × γ) R := (A₁ ⊗ₖ (1 : Matrix β β R)) ⊗ₖ 1
    let TB : Matrix ((α × β) × γ) ((α × β) × γ) R := ((1 : Matrix α α R) ⊗ₖ B₁) ⊗ₖ 1
    let TC : Matrix ((α × β) × γ) ((α × β) × γ) R := ((1 : Matrix α α R) ⊗ₖ 1) ⊗ₖ C₁
    LinearMap.ker TA.mulVecLin ⊓ (LinearMap.ker TB.mulVecLin ⊔ LinearMap.ker TC.mulVecLin) =
      LinearMap.ker TA.mulVecLin ⊓ LinearMap.ker TB.mulVecLin ⊔
        LinearMap.ker TA.mulVecLin ⊓ LinearMap.ker TC.mulVecLin :=
  ker_inf_sup_eq_addMonoidAlgebra_charTwo_of_isAddCyclic A₁ B₁ C₁

namespace Counterexample

/-- **Three-line universal non-PIR obstruction over any nontrivial characteristic-2 ring `K`**:
whenever `2 < Fintype.card {g : N // g + g = 0}`, two distinct nonzero 2-torsion elements
`g₁, g₂ ∈ N` give `a = 1 + g₁`, `b = 1 + g₂` with `a² = b² = 0` and `(a * b).coeff 0 = 1 ≠ 0`;
if `(a, b) = (d)` were principal then `d² = 0` and hence `a * b = 0`, contradiction. -/
theorem not_isPrincipalIdealRing_charTwo_of_two_lt_twoTorsion {K N : Type*} [CommRing K]
    [Nontrivial K] (h2K : (2 : K) = 0) [AddCommGroup N] [Fintype N] [DecidableEq N]
    (h2 : 2 < Fintype.card {g : N // g + g = 0}) :
    ¬ IsPrincipalIdealRing (AddMonoidAlgebra K N) := by
  intro hPIR
  let t0 : {g : N // g + g = 0} := ⟨0, add_zero 0⟩
  have hcard_erase : 1 < (Finset.univ.erase t0).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ t0), Finset.card_univ]; omega
  obtain ⟨t1, ht1, t2, ht2, ht12⟩ := Finset.one_lt_card.1 hcard_erase
  let g₁ : N := t1.val
  let g₂ : N := t2.val
  have hg1 : g₁ + g₁ = 0 := t1.property
  have hg2 : g₂ + g₂ = 0 := t2.property
  have hg1_ne : g₁ ≠ 0 := fun h => (Finset.mem_erase.1 ht1).1 (Subtype.ext h)
  have hg2_ne : g₂ ≠ 0 := fun h => (Finset.mem_erase.1 ht2).1 (Subtype.ext h)
  have hg12 : g₁ ≠ g₂ := fun h => ht12 (Subtype.ext h)
  have hg12_ne : g₁ + g₂ ≠ 0 := fun h => hg12 (by
    calc
      g₁ = g₁ + (g₁ + g₂) := by rw [h, add_zero]
      _ = (g₁ + g₁) + g₂ := by abel
      _ = g₂ := by rw [hg1, zero_add])
  let R := AddMonoidAlgebra K N
  have h2R : (2 : R) = 0 := by
    rw [← one_add_one_eq_two]
    ext g
    change (1 : R).coeff g + (1 : R).coeff g = 0
    rw [← two_mul, h2K, zero_mul]
  have hself : ∀ r : R, r + r = 0 := fun r => by rw [← two_mul, h2R, zero_mul]
  let e1 : R := AddMonoidAlgebra.single g₁ (1 : K)
  let e2 : R := AddMonoidAlgebra.single g₂ (1 : K)
  let a : R := 1 + e1
  let b : R := 1 + e2
  have ha_sq : a * a = 0 := by
    have he1 : e1 * e1 = 1 := by
      dsimp only [e1]; rw [AddMonoidAlgebra.single_mul_single, hg1, mul_one]
      exact AddMonoidAlgebra.one_def.symm
    calc
      a * a = 1 + (e1 + e1) + e1 * e1 := by dsimp [a]; ring
      _ = 1 + 1 := by rw [hself e1, add_zero, he1]
      _ = 0 := hself 1
  have hb_sq : b * b = 0 := by
    have he2 : e2 * e2 = 1 := by
      dsimp only [e2]; rw [AddMonoidAlgebra.single_mul_single, hg2, mul_one]
      exact AddMonoidAlgebra.one_def.symm
    calc
      b * b = 1 + (e2 + e2) + e2 * e2 := by dsimp [b]; ring
      _ = 1 + 1 := by rw [hself e2, add_zero, he2]
      _ = 0 := hself 1
  let I : Ideal R := Ideal.span ({a, b} : Set R)
  obtain ⟨d, hd⟩ := (IsPrincipalIdealRing.principal I).principal
  have hd_mem : d ∈ I := by
    rw [hd]; exact Ideal.mem_span_singleton_self d
  obtain ⟨u, v, huv⟩ := Submodule.mem_span_pair.1 hd_mem
  have hd_sq : d * d = 0 := by
    rw [← huv]
    change (u * a + v * b) * (u * a + v * b) = 0
    calc
      (u * a + v * b) * (u * a + v * b)
          = u * u * (a * a) + 2 * (u * v * a * b) + v * v * (b * b) := by ring
      _ = 0 := by rw [ha_sq, hb_sq, h2R]; ring
  have ha_mem : a ∈ Ideal.span {d} := by
    change a ∈ Submodule.span R {d}
    rw [← hd]; exact Ideal.subset_span (by simp)
  have hb_mem : b ∈ Ideal.span {d} := by
    change b ∈ Submodule.span R {d}
    rw [← hd]; exact Ideal.subset_span (by simp)
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.1 ha_mem
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.1 hb_mem
  have hab_zero : a * b = 0 := by
    rw [hr, hs]
    calc
      (d * r) * (d * s) = (r * s) * (d * d) := by ring
      _ = 0 := by rw [hd_sq, mul_zero]
  have hab_expand : a * b = 1 + e1 + e2 + AddMonoidAlgebra.single (g₁ + g₂) (1 : K) := by
    dsimp only [a, b, e1, e2]
    rw [add_mul, mul_add, mul_add, one_mul, mul_one, AddMonoidAlgebra.single_mul_single, mul_one]
    ring
  have h0 := congrArg (fun t : R => t.coeff 0) (hab_expand.symm.trans hab_zero)
  have h1 : (1 : R) = AddMonoidAlgebra.single (0 : N) (1 : K) := AddMonoidAlgebra.one_def
  rw [h1] at h0
  have hcoeff_add : ∀ (x y : R), (x + y).coeff 0 = x.coeff 0 + y.coeff 0 := fun _ _ => rfl
  change ((AddMonoidAlgebra.single (0 : N) (1 : K) + e1 + e2 +
      AddMonoidAlgebra.single (g₁ + g₂) (1 : K)).coeff 0) = (0 : K) at h0
  rw [hcoeff_add, hcoeff_add, hcoeff_add] at h0
  simp only [e1, e2, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, hg1_ne, hg2_ne,
    hg12_ne, ↓reduceIte, add_zero] at h0
  exact one_ne_zero h0

/-- **Universal refutation of Menon et al.'s distributivity lemma over `K[N]` for any
characteristic-2 field `K`** whenever `2 < Fintype.card {g : N // g + g = 0}`. -/
theorem not_ker_inf_sup_eq_charTwo_of_two_lt_twoTorsion {K N : Type*} [Field K] [CharP K 2]
    [AddCommGroup N] [Fintype N] [DecidableEq N]
    (h2 : 2 < Fintype.card {g : N // g + g = 0}) :
    ∃ A₁ B₁ C₁ : Matrix Unit Unit (AddMonoidAlgebra K N),
      let R := AddMonoidAlgebra K N
      let TA : Matrix ((Unit × Unit) × Unit) ((Unit × Unit) × Unit) R :=
        (A₁ ⊗ₖ (1 : Matrix Unit Unit R)) ⊗ₖ 1
      let TB : Matrix ((Unit × Unit) × Unit) ((Unit × Unit) × Unit) R :=
        ((1 : Matrix Unit Unit R) ⊗ₖ B₁) ⊗ₖ 1
      let TC : Matrix ((Unit × Unit) × Unit) ((Unit × Unit) × Unit) R :=
        ((1 : Matrix Unit Unit R) ⊗ₖ 1) ⊗ₖ C₁
      LinearMap.ker TA.mulVecLin ⊓ (LinearMap.ker TB.mulVecLin ⊔ LinearMap.ker TC.mulVecLin) ≠
        LinearMap.ker TA.mulVecLin ⊓ LinearMap.ker TB.mulVecLin ⊔
          LinearMap.ker TA.mulVecLin ⊓ LinearMap.ker TC.mulVecLin := by
  let t0 : {g : N // g + g = 0} := ⟨0, add_zero 0⟩
  have hcard_erase : 1 < (Finset.univ.erase t0).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ t0), Finset.card_univ]; omega
  obtain ⟨t1, ht1, t2, ht2, ht12⟩ := Finset.one_lt_card.1 hcard_erase
  let g₁ : N := t1.val
  let g₂ : N := t2.val
  have hg1 : g₁ + g₁ = 0 := t1.property
  have hg2 : g₂ + g₂ = 0 := t2.property
  have hg1_ne : g₁ ≠ 0 := fun h => (Finset.mem_erase.1 ht1).1 (Subtype.ext h)
  have hg2_ne : g₂ ≠ 0 := fun h => (Finset.mem_erase.1 ht2).1 (Subtype.ext h)
  have hg12 : g₁ ≠ g₂ := fun h => ht12 (Subtype.ext h)
  let R := AddMonoidAlgebra K N
  have h2K : (2 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 2
  have hselfK : ∀ x : K, x + x = 0 := fun x => by rw [← two_mul, h2K, zero_mul]
  have h2R : (2 : R) = 0 := by
    rw [← one_add_one_eq_two]
    ext g
    change (1 : R).coeff g + (1 : R).coeff g = 0
    exact hselfK _
  have hself : ∀ r : R, r + r = 0 := fun r => by rw [← two_mul, h2R, zero_mul]
  let e1 : R := AddMonoidAlgebra.single g₁ (1 : K)
  let e2 : R := AddMonoidAlgebra.single g₂ (1 : K)
  let a : R := 1 + e2
  let b : R := 1 + e1
  let c : R := e1 + e2
  have he1_sq : e1 * e1 = 1 := by
    dsimp only [e1]; rw [AddMonoidAlgebra.single_mul_single, hg1, mul_one]
    exact AddMonoidAlgebra.one_def.symm
  have he2_sq : e2 * e2 = 1 := by
    dsimp only [e2]; rw [AddMonoidAlgebra.single_mul_single, hg2, mul_one]
    exact AddMonoidAlgebra.one_def.symm
  have ha_sq : a * a = 0 := by
    calc
      a * a = 1 + (e2 + e2) + e2 * e2 := by dsimp [a]; ring
      _ = 1 + 1 := by rw [hself e2, add_zero, he2_sq]
      _ = 0 := hself 1
  have hb_sq : b * b = 0 := by
    calc
      b * b = 1 + (e1 + e1) + e1 * e1 := by dsimp [b]; ring
      _ = 1 + 1 := by rw [hself e1, add_zero, he1_sq]
      _ = 0 := hself 1
  have hc_sq : c * c = 0 := by
    calc
      c * c = e1 * e1 + (e1 * e2 + e1 * e2) + e2 * e2 := by dsimp [c]; ring
      _ = 1 + 1 := by rw [hself (e1 * e2), add_zero, he1_sq, he2_sq]
      _ = 0 := hself 1
  have hab_eq : a + b = c := by
    calc
      a + b = (1 + 1) + (e1 + e2) := by dsimp [a, b]; ring
      _ = c := by rw [hself 1, zero_add]
  have hcoeff_single_mul : ∀ (g : N) (r : R) (x : N),
      (AddMonoidAlgebra.single g (1 : K) * r).coeff x = r.coeff (x - g) := fun g r x => by
    have hr := AddMonoidAlgebra.sum_coeff_single r
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp)] at hr
    conv_lhs => rw [← hr, Finset.mul_sum]
    simp_rw [AddMonoidAlgebra.single_mul_single, one_mul]
    rw [coeff_finset_sum, Finset.sum_eq_single (x - g)]
    · rw [add_sub_cancel, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
    · intro y _ hy
      have hne : g + y ≠ x := fun h => hy (by rw [← h]; abel)
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne.symm]
    · simp
  have hneg_g1 : (0 : N) - g₁ = g₁ := by
    calc
      0 - g₁ = (g₁ + g₁) - g₁ := by rw [hg1]
      _ = g₁ := by abel
  have hneg_g2 : (0 : N) - g₂ = g₂ := by
    calc
      0 - g₂ = (g₂ + g₂) - g₂ := by rw [hg2]
      _ = g₂ := by abel
  let φ : R → K := fun r => r.coeff 0 + r.coeff g₁
  have hcoeff_add : ∀ (r s : R) (x : N), (r + s).coeff x = r.coeff x + s.coeff x := fun _ _ _ => rfl
  have hcoeff_zero : ∀ (x : N), (0 : R).coeff x = 0 := fun _ => rfl
  have hφ_add : ∀ r s : R, φ (r + s) = φ r + φ s := fun r s => by
    dsimp only [φ]; rw [hcoeff_add, hcoeff_add]; ring
  have hφ_ker_b : ∀ r : R, b * r = 0 → φ r = 0 := fun r hbr => by
    have h0 := congrArg (fun t : R => t.coeff 0) hbr
    dsimp only [b, e1] at h0
    rw [add_mul, one_mul, hcoeff_add, hcoeff_zero, hcoeff_single_mul, hneg_g1] at h0
    exact h0
  have hφ_ker_ac : ∀ r : R, a * r = 0 → c * r = 0 → φ r = 0 := fun r har hcr => by
    have ha0 := congrArg (fun t : R => t.coeff 0) har
    dsimp only [a, e2] at ha0
    rw [add_mul, one_mul, hcoeff_add, hcoeff_zero, hcoeff_single_mul, hneg_g2] at ha0
    have hc0 := congrArg (fun t : R => t.coeff 0) hcr
    dsimp only [c, e1, e2] at hc0
    rw [add_mul, hcoeff_add, hcoeff_zero, hcoeff_single_mul, hcoeff_single_mul,
      hneg_g1, hneg_g2] at hc0
    have hsum : φ r = (r.coeff 0 + r.coeff g₂) + (r.coeff g₁ + r.coeff g₂) := by
      dsimp only [φ]
      calc
        r.coeff 0 + r.coeff g₁ = r.coeff 0 + r.coeff g₁ + (r.coeff g₂ + r.coeff g₂) := by
          rw [hselfK, add_zero]
        _ = (r.coeff 0 + r.coeff g₂) + (r.coeff g₁ + r.coeff g₂) := by ring
    rw [hsum, ha0, hc0, add_zero]
  have hφ_a : φ a = 1 := by
    have h1 : (1 : R) = AddMonoidAlgebra.single (0 : N) (1 : K) := AddMonoidAlgebra.one_def
    dsimp only [φ, a, e2]
    rw [h1, hcoeff_add, hcoeff_add]
    simp [AddMonoidAlgebra.coeff_single, hg1_ne.symm, hg2_ne, hg12.symm]
  let A₁ : Matrix Unit Unit R := Matrix.of fun _ _ => a
  let B₁ : Matrix Unit Unit R := Matrix.of fun _ _ => b
  let C₁ : Matrix Unit Unit R := Matrix.of fun _ _ => c
  refine ⟨A₁, B₁, C₁, ?_⟩
  intro R' TA TB TC heq
  let u0 : (Unit × Unit) × Unit := (((), ()), ())
  have hsum_u0 : ∀ f : (Unit × Unit) × Unit → R, (∑ x, f x) = f u0 := fun f => by
    rw [show (Finset.univ : Finset ((Unit × Unit) × Unit)) = {u0} by
      ext ⟨⟨_, _⟩, _⟩; simp [u0], Finset.sum_singleton]
  have hTA_val : ∀ v : (Unit × Unit) × Unit → R, TA *ᵥ v = 0 ↔ a * v u0 = 0 := fun v => by
    constructor
    · intro hv
      simpa [TA, A₁, Matrix.mulVec, dotProduct, hsum_u0, u0] using congrFun hv u0
    · intro hv
      funext ⟨⟨_, _⟩, _⟩
      simpa [TA, A₁, Matrix.mulVec, dotProduct, hsum_u0, u0] using hv
  have hTB_val : ∀ v : (Unit × Unit) × Unit → R, TB *ᵥ v = 0 ↔ b * v u0 = 0 := fun v => by
    constructor
    · intro hv
      simpa [TB, B₁, Matrix.mulVec, dotProduct, hsum_u0, u0] using congrFun hv u0
    · intro hv
      funext ⟨⟨_, _⟩, _⟩
      simpa [TB, B₁, Matrix.mulVec, dotProduct, hsum_u0, u0] using hv
  have hTC_val : ∀ v : (Unit × Unit) × Unit → R, TC *ᵥ v = 0 ↔ c * v u0 = 0 := fun v => by
    constructor
    · intro hv
      simpa [TC, C₁, Matrix.mulVec, dotProduct, hsum_u0, u0] using congrFun hv u0
    · intro hv
      funext ⟨⟨_, _⟩, _⟩
      simpa [TC, C₁, Matrix.mulVec, dotProduct, hsum_u0, u0] using hv
  let va : (Unit × Unit) × Unit → R := fun _ => a
  let vb : (Unit × Unit) × Unit → R := fun _ => b
  let vc : (Unit × Unit) × Unit → R := fun _ => c
  have hva_mem : va ∈
      LinearMap.ker TA.mulVecLin ⊓ (LinearMap.ker TB.mulVecLin ⊔ LinearMap.ker TC.mulVecLin) := by
    refine ⟨?_, ?_⟩
    · rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply, hTA_val]; exact ha_sq
    · have hdecomp : va = vb + vc := by
        funext t
        change a = b + c
        rw [← hab_eq]
        calc
          a = a + (b + b) := by rw [hself b, add_zero]
          _ = b + (a + b) := by ring
      rw [hdecomp]
      refine Submodule.add_mem_sup ?_ ?_
      · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hTB_val]; exact hb_sq
      · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hTC_val]; exact hc_sq
  rw [heq] at hva_mem
  obtain ⟨v1, ⟨hv1A, hv1B⟩, v2, ⟨hv2A, hv2C⟩, hv12⟩ := Submodule.mem_sup.1 hva_mem
  simp only [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply, hTA_val] at hv1A hv2A
  simp only [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply, hTB_val] at hv1B
  simp only [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply, hTC_val] at hv2C
  have hval_eq : v1 u0 + v2 u0 = a := congrFun hv12 u0
  have h0 : φ a = 0 := by
    rw [← hval_eq, hφ_add, hφ_ker_b _ hv1B, hφ_ker_ac _ hv2A hv2C, add_zero]
  rw [hφ_a] at h0
  exact one_ne_zero h0

end Counterexample

/-- **Exact PIR dichotomy over any characteristic-2 field `K`** (including every `𝔽_{2^k}`):
`AddMonoidAlgebra K G` is a principal ideal ring if and only if
`Fintype.card {g : G // g + g = 0} ≤ 2`. -/
theorem isPrincipalIdealRing_addMonoidAlgebra_charTwo_iff_twoTorsion_le_two
    {K G : Type*} [Field K] [CharP K 2] [AddCommGroup G] [Fintype G] [DecidableEq G] :
    IsPrincipalIdealRing (AddMonoidAlgebra K G) ↔
      Fintype.card {g : G // g + g = 0} ≤ 2 := by
  constructor
  · intro hPIR
    by_contra hnot
    have hgt : 2 < Fintype.card {g : G // g + g = 0} := by omega
    have h2K : (2 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 2
    exact Counterexample.not_isPrincipalIdealRing_charTwo_of_two_lt_twoTorsion h2K hgt hPIR
  · exact isPrincipalIdealRing_addMonoidAlgebra_charTwo_of_twoTorsion_le_two

/-- **Exact distributivity classification over any characteristic-2 field `K`** (including every
`𝔽_{2^k}`, Menon et al. arXiv:2508.10714v2): Menon et al.'s distributivity lemma holds for all
finite matrices over `K[N]` if and only if `Fintype.card {g : N // g + g = 0} ≤ 2`. -/
theorem distributivity_addMonoidAlgebra_charTwo_iff_twoTorsion_le_two
    {K N : Type*} [Field K] [CharP K 2] [AddCommGroup N] [Fintype N] [DecidableEq N] :
    HasTricycleDistributivity.{0, 0, 0} (AddMonoidAlgebra K N) ↔
      Fintype.card {g : N // g + g = 0} ≤ 2 := by
  constructor
  · intro hD
    by_contra hnot
    have hgt : 2 < Fintype.card {g : N // g + g = 0} := by omega
    obtain ⟨A₁, B₁, C₁, hne⟩ :=
      Counterexample.not_ker_inf_sup_eq_charTwo_of_two_lt_twoTorsion (K := K) hgt
    exact hne (hD Unit Unit Unit A₁ B₁ C₁)
  · intro h2 α β γ _ _ _ _ _ _ A₁ B₁ C₁
    exact ker_inf_sup_eq_addMonoidAlgebra_charTwo_of_twoTorsion_le_two h2 A₁ B₁ C₁

/-- **Equivalence of distributivity and PIR over any characteristic-2 field `K`**:
for any characteristic-2 field `K` and finite abelian group `N`, Menon et al.'s distributivity
lemma holds over `K[N]` if and only if `K[N]` is a principal ideal ring. -/
theorem distributivity_addMonoidAlgebra_charTwo_iff_isPrincipalIdealRing
    {K N : Type*} [Field K] [CharP K 2] [AddCommGroup N] [Finite N] :
    HasTricycleDistributivity.{0, 0, 0} (AddMonoidAlgebra K N) ↔
      IsPrincipalIdealRing (AddMonoidAlgebra K N) := by
  classical
  have := Fintype.ofFinite N
  exact distributivity_addMonoidAlgebra_charTwo_iff_twoTorsion_le_two.trans
    isPrincipalIdealRing_addMonoidAlgebra_charTwo_iff_twoTorsion_le_two.symm

end CharTwoField

/-! ### Part 2: Unit-block principal-triple criterion and universal 2-group parity -/

section UnitBlockCriterion

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- **Universal unit-block principal-triple criterion** (no restriction on `G`): if any
`x ∈ ker H_Z` of `Tricycle.groupCode a b c` has a block `blk x j` whose image in `𝔽₂[G]` is a
unit, then `(toAlg a, toAlg b, toAlg c)` is automatically a principal triple. -/
theorem isPrincipalTriple_of_ker_hZ_isUnit {a b c : G → F2}
    {x : Fin 3 × G → F2} (hx : hZ (circMatrix a) (circMatrix b) (circMatrix c) *ᵥ x = 0)
    (j : Fin 3) (hu : IsUnit (toAlg (blk x j))) :
    IsPrincipalTriple (toAlg a) (toAlg b) (toAlg c) := by
  obtain ⟨h0, h1, h2⟩ := (hZ_mulVec_eq_zero_iff (circMatrix a) (circMatrix b) (circMatrix c) x).1 hx
  have ha2c0 : toAlg c * toAlg (blk x 0) = toAlg a * toAlg (blk x 2) := by
    have h := congrArg toAlg h0
    rw [map_add, map_zero, toAlg_circMatrix_mulVec, toAlg_circMatrix_mulVec] at h
    calc
      toAlg c * toAlg (blk x 0)
          = (toAlg c * toAlg (blk x 0) + toAlg a * toAlg (blk x 2)) +
              toAlg a * toAlg (blk x 2) := by
            rw [add_assoc, ← two_mul (toAlg a * toAlg (blk x 2)),
              two_eq_zero_addMonoidAlgebra, zero_mul, add_zero]
      _ = toAlg a * toAlg (blk x 2) := by rw [h, zero_add]
  have hb2c1 : toAlg c * toAlg (blk x 1) = toAlg b * toAlg (blk x 2) := by
    have h := congrArg toAlg h1
    rw [map_add, map_zero, toAlg_circMatrix_mulVec, toAlg_circMatrix_mulVec] at h
    calc
      toAlg c * toAlg (blk x 1)
          = (toAlg c * toAlg (blk x 1) + toAlg b * toAlg (blk x 2)) +
              toAlg b * toAlg (blk x 2) := by
            rw [add_assoc, ← two_mul (toAlg b * toAlg (blk x 2)),
              two_eq_zero_addMonoidAlgebra, zero_mul, add_zero]
      _ = toAlg b * toAlg (blk x 2) := by rw [h, zero_add]
  have ha1b0 : toAlg b * toAlg (blk x 0) = toAlg a * toAlg (blk x 1) := by
    have h := congrArg toAlg h2
    rw [map_add, map_zero, toAlg_circMatrix_mulVec, toAlg_circMatrix_mulVec] at h
    calc
      toAlg b * toAlg (blk x 0)
          = (toAlg b * toAlg (blk x 0) + toAlg a * toAlg (blk x 1)) +
              toAlg a * toAlg (blk x 1) := by
            rw [add_assoc, ← two_mul (toAlg a * toAlg (blk x 1)),
              two_eq_zero_addMonoidAlgebra, zero_mul, add_zero]
      _ = toAlg a * toAlg (blk x 1) := by rw [h, zero_add]
  obtain ⟨u, hu_eq⟩ := isUnit_iff_exists_inv.1 hu
  fin_cases j
  · change toAlg (blk x 0) * u = 1 at hu_eq
    refine ⟨toAlg a, 1, toAlg (blk x 1) * u, toAlg (blk x 2) * u, 1, 0, 0, ?_, ?_, ?_, ?_⟩
    · ring
    · calc
        toAlg b = toAlg b * (toAlg (blk x 0) * u) := by rw [hu_eq, mul_one]
        _ = (toAlg b * toAlg (blk x 0)) * u := by ring
        _ = toAlg a * (toAlg (blk x 1) * u) := by rw [ha1b0, mul_assoc]
    · calc
        toAlg c = toAlg c * (toAlg (blk x 0) * u) := by rw [hu_eq, mul_one]
        _ = (toAlg c * toAlg (blk x 0)) * u := by ring
        _ = toAlg a * (toAlg (blk x 2) * u) := by rw [ha2c0, mul_assoc]
    · ring
  · change toAlg (blk x 1) * u = 1 at hu_eq
    refine ⟨toAlg b, toAlg (blk x 0) * u, 1, toAlg (blk x 2) * u, 0, 1, 0, ?_, ?_, ?_, ?_⟩
    · calc
        toAlg a = toAlg a * (toAlg (blk x 1) * u) := by rw [hu_eq, mul_one]
        _ = (toAlg a * toAlg (blk x 1)) * u := by ring
        _ = toAlg b * (toAlg (blk x 0) * u) := by rw [← ha1b0, mul_assoc]
    · ring
    · calc
        toAlg c = toAlg c * (toAlg (blk x 1) * u) := by rw [hu_eq, mul_one]
        _ = (toAlg c * toAlg (blk x 1)) * u := by ring
        _ = toAlg b * (toAlg (blk x 2) * u) := by rw [hb2c1, mul_assoc]
    · ring
  · change toAlg (blk x 2) * u = 1 at hu_eq
    refine ⟨toAlg c, toAlg (blk x 0) * u, toAlg (blk x 1) * u, 1, 0, 0, 1, ?_, ?_, ?_, ?_⟩
    · calc
        toAlg a = toAlg a * (toAlg (blk x 2) * u) := by rw [hu_eq, mul_one]
        _ = (toAlg a * toAlg (blk x 2)) * u := by ring
        _ = toAlg c * (toAlg (blk x 0) * u) := by rw [← ha2c0, mul_assoc]
    · calc
        toAlg b = toAlg b * (toAlg (blk x 2) * u) := by rw [hu_eq, mul_one]
        _ = (toAlg b * toAlg (blk x 2)) * u := by ring
        _ = toAlg c * (toAlg (blk x 1) * u) := by rw [← hb2c1, mul_assoc]
    · ring
    · ring

/-- Every Hamming-weight-`1` vector maps to a unit `AddMonoidAlgebra.single g 1` in `𝔽₂[G]`. -/
theorem isUnit_toAlg_of_hammingNorm_eq_one {v : G → F2}
    (hv : hammingNorm v = 1) : IsUnit (toAlg v) := by
  classical
  have hcard : (Finset.univ.filter fun g : G => v g ≠ 0).card = 1 := by
    simpa [hammingNorm] using hv
  obtain ⟨g₀, hg₀⟩ := Finset.card_eq_one.1 hcard
  have hto : toAlg v = AddMonoidAlgebra.single g₀ (1 : F2) := by
    ext g
    rw [coeff_toAlg, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases h : g₀ = g
    · subst h
      have hmem : g₀ ∈ Finset.univ.filter (fun x : G => v x ≠ 0) := by rw [hg₀]; simp
      have hne : v g₀ ≠ 0 := (Finset.mem_filter.1 hmem).2
      have hv1 : v g₀ = 1 := (f2_cases (v g₀)).resolve_left hne
      simp [hv1]
    · have hnot : g ∉ Finset.univ.filter (fun x : G => v x ≠ 0) := by
        rw [hg₀]; simp [Ne.symm h]
      have hv0 : v g = 0 := by
        by_contra hne
        exact hnot (Finset.mem_filter.2 ⟨Finset.mem_univ g, hne⟩)
      simp [h, hv0]
  rw [hto]
  refine isUnit_iff_exists_inv.2 ⟨AddMonoidAlgebra.single (-g₀) (1 : F2), ?_⟩
  rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one]
  exact AddMonoidAlgebra.one_def.symm

/-- If any `x ∈ ker H_Z` has a block of Hamming weight `1`, then `(a, b, c)` is a principal
triple (and hence `d_Z ≤ d_X`, `k = 3 · dim(commonKer)`, `dim(ker H_meta) = dim(im H_Z) + k`). -/
theorem isPrincipalTriple_of_ker_hZ_weight_one {a b c : G → F2}
    {x : Fin 3 × G → F2} (hx : hZ (circMatrix a) (circMatrix b) (circMatrix c) *ᵥ x = 0)
    (j : Fin 3) (hw : hammingNorm (blk x j) = 1) :
    IsPrincipalTriple (toAlg a) (toAlg b) (toAlg c) :=
  isPrincipalTriple_of_ker_hZ_isUnit hx j (isUnit_toAlg_of_hammingNorm_eq_one hw)

/-- **Universal lower bound `d_X ≥ 2` for every non-principal abelian tricycle code**:
for *any* finite abelian group `G` and any non-principal triple `(a, b, c)` in `𝔽₂[G]`,
`2 ≤ (groupCode a b c).xDistance`. -/
theorem two_le_xDistance_of_not_isPrincipalTriple [DecidableEq G] {a b c : G → F2}
    (hnotP : ¬ IsPrincipalTriple (toAlg a) (toAlg b) (toAlg c)) :
    (2 : ℕ∞) ≤ (groupCode a b c).xDistance := by
  rw [CSSCode.xDistance, le_iInf_iff]
  rintro ⟨x, hx, hnot⟩
  have hxZ : hZ (circMatrix a) (circMatrix b) (circMatrix c) *ᵥ x = 0 := by
    simpa [groupCode, code, CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator,
      LinearCode.mem_ofCheck] using hx
  have hx_ne : x ≠ 0 := fun h => hnot (h ▸ Submodule.zero_mem _)
  have hw_pos : 0 < hammingNorm x := hammingNorm_pos_iff.2 hx_ne
  have hw_ne1 : hammingNorm x ≠ 1 := fun h1 => by
    have hsum := hammingNorm_eq_sum_blk x
    have hcases : hammingNorm (blk x 0) = 1 ∨ hammingNorm (blk x 1) = 1 ∨
        hammingNorm (blk x 2) = 1 := by omega
    rcases hcases with h | h | h
    · exact hnotP (isPrincipalTriple_of_ker_hZ_weight_one hxZ 0 h)
    · exact hnotP (isPrincipalTriple_of_ker_hZ_weight_one hxZ 1 h)
    · exact hnotP (isPrincipalTriple_of_ker_hZ_weight_one hxZ 2 h)
  exact_mod_cast (by omega : 2 ≤ hammingNorm x)

/-- **Unconditional `d_X = 1 ⇒ d_Z ≤ d_X` across all finite abelian groups `G`** (no 2-torsion
restriction): if `(groupCode a b c).xDistance = 1`, then `(a, b, c)` is a principal triple and
`(groupCode a b c).zDistance ≤ (groupCode a b c).xDistance`. -/
theorem zDistance_le_xDistance_of_xDistance_eq_one [DecidableEq G] {a b c : G → F2}
    (hx1 : (groupCode a b c).xDistance = 1) :
    (groupCode a b c).zDistance ≤ (groupCode a b c).xDistance := by
  have hP : IsPrincipalTriple (toAlg a) (toAlg b) (toAlg c) := by
    by_contra hnotP
    have h2 := two_le_xDistance_of_not_isPrincipalTriple hnotP
    rw [hx1] at h2
    exact absurd h2 (by decide)
  exact zDistance_le_xDistance_of_isPrincipalTriple hP

/-- Frobenius expansion of `(toAlg v) ^ (2 ^ e)` on any finite abelian 2-group of exponent
dividing `2 ^ e`: `(toAlg v) ^ (2 ^ e) = AddMonoidAlgebra.single 0 (∑ g, v g)`. -/
theorem toAlg_pow_two_pow_of_twoGroup {e : ℕ}
    (hexp : ∀ g : G, (2 ^ e) • g = 0) (v : G → F2) :
    (toAlg v) ^ (2 ^ e) = AddMonoidAlgebra.single (0 : G) (∑ g : G, v g) := by
  classical
  let S := AddMonoidAlgebra F2 G
  have hsum_pow : ∀ (s : Finset G) (f : G → S),
      (∑ g ∈ s, f g) ^ (2 ^ e) = ∑ g ∈ s, (f g) ^ (2 ^ e) := fun s f => by
    induction s using Finset.cons_induction with
    | empty =>
      simp [zero_pow (Nat.pos_of_ne_zero (by positivity : 2 ^ e ≠ 0)).ne']
    | cons a s ha ih =>
      rw [Finset.sum_cons, add_pow_two_pow_charTwo two_eq_zero_addMonoidAlgebra, ih,
        Finset.sum_cons]
  have hto : toAlg v = ∑ g : G, AddMonoidAlgebra.single g (v g) := by
    have h := AddMonoidAlgebra.sum_coeff_single (toAlg v)
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp)] at h
    conv_lhs => rw [← h]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [coeff_toAlg]
  have hsingle_pow : ∀ (g : G) (c : F2) (n : ℕ), 1 ≤ n →
      (AddMonoidAlgebra.single g c) ^ n = AddMonoidAlgebra.single (n • g) c := fun g c n hn => by
    induction n with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => simp
      | succ k' =>
        rw [pow_succ, ih (by omega), AddMonoidAlgebra.single_mul_single]
        have hsq : c * c = c := by rcases f2_cases c with rfl | rfl <;> rfl
        rw [hsq, ← succ_nsmul]
  rw [hto, hsum_pow]
  have hterm : ∀ g : G, (AddMonoidAlgebra.single g (v g)) ^ (2 ^ e) =
      AddMonoidAlgebra.single (0 : G) (v g) := fun g => by
    rw [hsingle_pow g (v g) (2 ^ e) (Nat.one_le_two_pow), hexp g]
  simp_rw [hterm]
  exact (map_sum (AddMonoidAlgebra.singleZeroRingHom : F2 →+* AddMonoidAlgebra F2 G)
    (fun g : G => v g) Finset.univ).symm

omit [AddCommGroup G] in
/-- In `F2`, `∑ g : G, v g = 1` if and only if `Odd (hammingNorm v)`. -/
theorem sum_eq_one_iff_odd_hammingNorm (v : G → F2) :
    (∑ g : G, v g) = 1 ↔ Odd (hammingNorm v) := by
  have hsum_cast : (∑ g : G, v g) = ((hammingNorm v : ℕ) : F2) := by
    have hsplit : (∑ g : G, v g) =
        ∑ g ∈ Finset.univ.filter (fun x : G => v x ≠ 0), (1 : F2) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : G => v x ≠ 0)]
      have h0 : ∑ g ∈ Finset.univ.filter (fun x : G => ¬ v x ≠ 0), v g = 0 := by
        refine Finset.sum_eq_zero fun g hg => ?_
        have := (Finset.mem_filter.1 hg).2
        push Not at this; exact this
      rw [h0, add_zero]
      refine Finset.sum_congr rfl fun g hg => ?_
      have hne := (Finset.mem_filter.1 hg).2
      exact (f2_cases (v g)).resolve_left hne
    rw [hsplit, Finset.sum_const, nsmul_eq_mul, mul_one]
    rfl
  rw [hsum_cast]
  constructor
  · intro h
    rw [Nat.odd_iff]
    by_contra hne
    have hev : hammingNorm v % 2 = 0 := by omega
    have hdiv : 2 ∣ hammingNorm v := Nat.dvd_of_mod_eq_zero hev
    obtain ⟨m, hm⟩ := hdiv
    rw [hm] at h
    push_cast at h
    have h2 : (2 : F2) = 0 := rfl
    rw [h2, zero_mul] at h
    exact zero_ne_one h
  · rintro ⟨m, hm⟩
    rw [hm]
    push_cast
    have h2 : (2 : F2) = 0 := rfl
    rw [h2, zero_mul, zero_add]

/-- Over any finite abelian 2-group `G`, every odd-weight element `v : G → F2` maps to a unit in
`𝔽₂[G]` (`(toAlg v) ^ (2 ^ e) = 1`). -/
theorem isUnit_toAlg_of_odd_hammingNorm_of_twoGroup {e : ℕ}
    (hexp : ∀ g : G, (2 ^ e) • g = 0) {v : G → F2} (hodd : Odd (hammingNorm v)) :
    IsUnit (toAlg v) := by
  have hpow := toAlg_pow_two_pow_of_twoGroup hexp v
  rw [(sum_eq_one_iff_odd_hammingNorm v).2 hodd, ← AddMonoidAlgebra.one_def] at hpow
  have h1 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  refine isUnit_iff_exists_inv.2 ⟨(toAlg v) ^ (2 ^ e - 1), ?_⟩
  rw [← pow_succ', Nat.sub_add_cancel h1, hpow]

/-- **Universal 2-group parity theorem**: over any finite abelian 2-group `G` (no cyclic
restriction), if `(toAlg a, toAlg b, toAlg c)` is non-principal, then every block of every
`x ∈ ker H_Z` has even Hamming weight (and hence `Even (hammingNorm x)`). -/
theorem even_hammingNorm_blk_of_twoGroup_of_not_isPrincipalTriple {e : ℕ}
    (hexp : ∀ g : G, (2 ^ e) • g = 0) {a b c : G → F2}
    (hnotP : ¬ IsPrincipalTriple (toAlg a) (toAlg b) (toAlg c))
    {x : Fin 3 × G → F2} (hx : hZ (circMatrix a) (circMatrix b) (circMatrix c) *ᵥ x = 0)
    (j : Fin 3) :
    Even (hammingNorm (blk x j)) := by
  by_contra hnotEv
  have hodd : Odd (hammingNorm (blk x j)) := Nat.not_even_iff_odd.1 hnotEv
  exact hnotP (isPrincipalTriple_of_ker_hZ_isUnit hx j
    (isUnit_toAlg_of_odd_hammingNorm_of_twoGroup hexp hodd))

/-- Every `X`-logical of a non-principal tricycle code on a finite abelian 2-group has even total
Hamming weight. -/
theorem even_hammingNorm_of_twoGroup_of_not_isPrincipalTriple {e : ℕ}
    (hexp : ∀ g : G, (2 ^ e) • g = 0) {a b c : G → F2}
    (hnotP : ¬ IsPrincipalTriple (toAlg a) (toAlg b) (toAlg c))
    {x : Fin 3 × G → F2} (hx : hZ (circMatrix a) (circMatrix b) (circMatrix c) *ᵥ x = 0) :
    Even (hammingNorm x) := by
  rw [hammingNorm_eq_sum_blk]
  exact ((even_hammingNorm_blk_of_twoGroup_of_not_isPrincipalTriple hexp hnotP hx 0).add
    (even_hammingNorm_blk_of_twoGroup_of_not_isPrincipalTriple hexp hnotP hx 1)).add
    (even_hammingNorm_blk_of_twoGroup_of_not_isPrincipalTriple hexp hnotP hx 2)

/-- **Odd `X`-distance forces `IsPrincipalTriple` and `d_Z ≤ d_X` on every finite abelian 2-group**
(e.g. `ℤ₂^m`, `ℤ₂ × ℤ₄`, `ℤ₄²`): whenever `(groupCode a b c).xDistance = d` with `Odd d`,
`(a, b, c)` is automatically principal and `d_Z ≤ d_X` holds. -/
theorem zDistance_le_xDistance_of_twoGroup_of_xDistance_odd [DecidableEq G] {e : ℕ}
    (hexp : ∀ g : G, (2 ^ e) • g = 0) {a b c : G → F2} {d : ℕ}
    (hxd : (groupCode a b c).xDistance = d) (hodd : Odd d) :
    IsPrincipalTriple (toAlg a) (toAlg b) (toAlg c) ∧
      (groupCode a b c).zDistance ≤ (groupCode a b c).xDistance := by
  have hP : IsPrincipalTriple (toAlg a) (toAlg b) (toAlg c) := by
    by_contra hnotP
    have hex : ∃ x : Fin 3 × G → F2,
        x ∈ (groupCode a b c).C_Z.dual ∧ x ∉ (groupCode a b c).C_X ∧ hammingNorm x = d := by
      by_contra hnone
      push Not at hnone
      have hge : ((d + 1 : ℕ) : ℕ∞) ≤ (groupCode a b c).xDistance := by
        rw [CSSCode.xDistance, le_iInf_iff]
        rintro ⟨x, hx, hnot⟩
        have hle_d : (d : ℕ∞) ≤ hammingNorm x := hxd ▸ CSSCode.xDistance_le hx hnot
        have hd_le : d ≤ hammingNorm x := by exact_mod_cast hle_d
        have hne : hammingNorm x ≠ d := hnone x hx hnot
        exact_mod_cast (by omega : d + 1 ≤ hammingNorm x)
      rw [hxd] at hge
      have hle : d + 1 ≤ d := by exact_mod_cast hge
      omega
    obtain ⟨x, hx, _, hwx⟩ := hex
    have hxZ : hZ (circMatrix a) (circMatrix b) (circMatrix c) *ᵥ x = 0 := by
      simpa [groupCode, code, CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator,
        LinearCode.mem_ofCheck] using hx
    have hev : Even d :=
      hwx ▸ even_hammingNorm_of_twoGroup_of_not_isPrincipalTriple hexp hnotP hxZ
    exact Nat.not_even_iff_odd.2 hodd hev
  exact ⟨hP, zDistance_le_xDistance_of_isPrincipalTriple hP⟩

end UnitBlockCriterion

/-! ### Part 3: Unconditional `d_Z ≤ d_X` on `ℤ₂ × ℤ₂` and groups of order `≤ 7` -/

section KleinFourAndSmallGroups

private abbrev V4' := ZMod 2 × ZMod 2

private noncomputable def augV4 (r : AddMonoidAlgebra F2 V4') : F2 := ∑ g : V4', r.coeff g

private noncomputable def sV4 : AddMonoidAlgebra F2 V4' := toAlg (fun _ : V4' => (1 : F2))

private theorem v4_add_self (g : V4') : g + g = 0 := by
  rcases g with ⟨x, y⟩
  fin_cases x <;> fin_cases y <;> decide

private theorem v4_neg_eq (g : V4') : -g = g := by
  have h := v4_add_self g
  calc
    -g = -g + (g + g) := by rw [h, add_zero]
    _ = g := by abel

private theorem v4_rev_eq (v : V4' → F2) : rev v = v := by
  funext g; simp [rev, v4_neg_eq]

private theorem v4_sq_eq (r : AddMonoidAlgebra F2 V4') :
    r * r = AddMonoidAlgebra.single (0 : V4') (augV4 r) := by
  have h := toAlg_pow_two_pow_of_twoGroup (e := 1)
    (fun g => by rw [pow_one, two_nsmul]; exact v4_add_self g) (toAlg.symm r)
  simp only [pow_one, LinearEquiv.apply_symm_apply] at h
  have h2 : r * r = r ^ 2 := (sq r).symm
  rw [h2, h]
  congr 1

private theorem v4_isUnit_of_aug_eq_one {r : AddMonoidAlgebra F2 V4'} (h : augV4 r = 1) :
    IsUnit r := by
  refine isUnit_iff_exists_inv.2 ⟨r, ?_⟩
  rw [v4_sq_eq, h]
  exact AddMonoidAlgebra.one_def.symm

private theorem v4_mul_sV4 (r : AddMonoidAlgebra F2 V4') :
    sV4 * r = if augV4 r = 0 then 0 else sV4 := by
  have hcoeff : ∀ x : V4', (sV4 * r).coeff x = augV4 r := fun x => by
    have hmul := toAlg_circMatrix_mulVec (fun _ : V4' => (1 : F2)) (toAlg.symm r)
    rw [LinearEquiv.apply_symm_apply] at hmul
    have hx := congrArg (fun t : AddMonoidAlgebra F2 V4' => t.coeff x) hmul.symm
    rw [coeff_toAlg] at hx
    dsimp only [sV4]
    rw [hx]
    change ∑ y : V4', circMatrix (fun _ : V4' => (1 : F2)) x y * r.coeff y = ∑ y : V4', r.coeff y
    refine Finset.sum_congr rfl fun y _ => ?_
    simp [circMatrix]
  by_cases h : augV4 r = 0
  · simp only [h, ↓reduceIte]
    ext x
    rw [hcoeff x, h]; rfl
  · simp only [h, ↓reduceIte]
    have h1 : augV4 r = 1 := (f2_cases (augV4 r)).resolve_left h
    ext x
    rw [hcoeff x, h1]; simp [sV4]

private theorem v4_mul_poly_eq_01 : ∀ r0 r1 r2 t0 t1 t2 : F2,
    r1 * t0 + r0 * t1 + (r0 + r1 + r2) * t2 + r2 * (t0 + t1 + t2) =
      r0 * t0 + r1 * t1 + r2 * t2 + (r0 + r1 + r2) * (t0 + t1 + t2) := by decide

private theorem v4_mul_poly_eq_10 : ∀ r0 r1 r2 t0 t1 t2 : F2,
    r2 * t0 + (r0 + r1 + r2) * t1 + r0 * t2 + r1 * (t0 + t1 + t2) =
      r0 * t0 + r1 * t1 + r2 * t2 + (r0 + r1 + r2) * (t0 + t1 + t2) := by decide

private theorem v4_mul_poly_eq_11 : ∀ r0 r1 r2 t0 t1 t2 : F2,
    (r0 + r1 + r2) * t0 + r2 * t1 + r1 * t2 + r0 * (t0 + t1 + t2) =
      r0 * t0 + r1 * t1 + r2 * t2 + (r0 + r1 + r2) * (t0 + t1 + t2) := by decide

private theorem v4_aug_zero_mul_mem {r t : AddMonoidAlgebra F2 V4'}
    (hr : augV4 r = 0) (ht : augV4 t = 0) :
    r * t = 0 ∨ r * t = sV4 := by
  have heval : ∀ z : V4', (r * t).coeff z = ∑ y : V4', r.coeff (z - y) * t.coeff y := fun z => by
    have hmul := toAlg_circMatrix_mulVec (toAlg.symm r) (toAlg.symm t)
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at hmul
    have hz := congrArg (fun u : AddMonoidAlgebra F2 V4' => u.coeff z) hmul.symm
    rw [coeff_toAlg] at hz
    simpa [Matrix.mulVec, dotProduct, circMatrix] using hz
  have hsumV4 : ∀ f : V4' → F2, (∑ y : V4', f y) =
      f (0, 0) + f (0, 1) + f (1, 0) + f (1, 1) := fun f => by
    rw [Fintype.sum_prod_type]
    have h2 : ∀ g : ZMod 2 → F2, (∑ i : ZMod 2, g i) = g 0 + g 1 := fun g =>
      Fin.sum_univ_two g
    simp_rw [h2]
    ring
  have hr_sum : r.coeff (0, 0) + r.coeff (0, 1) + r.coeff (1, 0) + r.coeff (1, 1) = 0 := by
    simpa [augV4, hsumV4] using hr
  have ht_sum : t.coeff (0, 0) + t.coeff (0, 1) + t.coeff (1, 0) + t.coeff (1, 1) = 0 := by
    simpa [augV4, hsumV4] using ht
  have hr11 : r.coeff (1, 1) = r.coeff (0, 0) + r.coeff (0, 1) + r.coeff (1, 0) := by
    have h := F2.add_self (r.coeff (0, 0) + r.coeff (0, 1) + r.coeff (1, 0))
    calc
      r.coeff (1, 1) = 0 + r.coeff (1, 1) := (zero_add _).symm
      _ = ((r.coeff (0, 0) + r.coeff (0, 1) + r.coeff (1, 0)) +
          (r.coeff (0, 0) + r.coeff (0, 1) + r.coeff (1, 0))) + r.coeff (1, 1) := by rw [h]
      _ = (r.coeff (0, 0) + r.coeff (0, 1) + r.coeff (1, 0) + r.coeff (1, 1)) +
          (r.coeff (0, 0) + r.coeff (0, 1) + r.coeff (1, 0)) := by ring
      _ = r.coeff (0, 0) + r.coeff (0, 1) + r.coeff (1, 0) := by rw [hr_sum, zero_add]
  have ht11 : t.coeff (1, 1) = t.coeff (0, 0) + t.coeff (0, 1) + t.coeff (1, 0) := by
    have h := F2.add_self (t.coeff (0, 0) + t.coeff (0, 1) + t.coeff (1, 0))
    calc
      t.coeff (1, 1) = 0 + t.coeff (1, 1) := (zero_add _).symm
      _ = ((t.coeff (0, 0) + t.coeff (0, 1) + t.coeff (1, 0)) +
          (t.coeff (0, 0) + t.coeff (0, 1) + t.coeff (1, 0))) + t.coeff (1, 1) := by rw [h]
      _ = (t.coeff (0, 0) + t.coeff (0, 1) + t.coeff (1, 0) + t.coeff (1, 1)) +
          (t.coeff (0, 0) + t.coeff (0, 1) + t.coeff (1, 0)) := by ring
      _ = t.coeff (0, 0) + t.coeff (0, 1) + t.coeff (1, 0) := by rw [ht_sum, zero_add]
  have hconst : ∀ x : V4', (r * t).coeff x = (r * t).coeff (0, 0) := fun ⟨a, b⟩ => by
    have h00 : ((0 : ZMod 2), (0 : ZMod 2)) = (0 : V4') := rfl
    rcases f2_cases a with rfl | rfl <;> rcases f2_cases b with rfl | rfl
    · rfl
    · rw [heval, heval, hsumV4, hsumV4]
      simp only [Prod.mk_sub_mk, sub_zero, zero_sub, sub_self, show -(1 : ZMod 2) = 1 by decide]
      rw [hr11, ht11]
      simp only [h00]
      exact v4_mul_poly_eq_01 _ _ _ _ _ _
    · rw [heval, heval, hsumV4, hsumV4]
      simp only [Prod.mk_sub_mk, sub_zero, zero_sub, sub_self, show -(1 : ZMod 2) = 1 by decide]
      rw [hr11, ht11]
      simp only [h00]
      exact v4_mul_poly_eq_10 _ _ _ _ _ _
    · rw [heval, heval, hsumV4, hsumV4]
      simp only [Prod.mk_sub_mk, sub_zero, zero_sub, sub_self, show -(1 : ZMod 2) = 1 by decide]
      rw [hr11, ht11]
      simp only [h00]
      exact v4_mul_poly_eq_11 _ _ _ _ _ _
  rcases f2_cases ((r * t).coeff (0, 0)) with h0 | h1
  · left; ext x; rw [hconst x, h0]; rfl
  · right; ext x; rw [hconst x, h1]; simp [sV4]

private theorem v4_hammingNorm_eq_two {v : V4' → F2}
    (haug : augV4 (toAlg v) = 0) (h0 : toAlg v ≠ 0) (hs : toAlg v ≠ sV4) :
    hammingNorm v = 2 := by
  have hev : Even (hammingNorm v) := by
    by_contra hnot
    have hodd := Nat.not_even_iff_odd.1 hnot
    have h1 := (sum_eq_one_iff_odd_hammingNorm v).2 hodd
    have haug1 : augV4 (toAlg v) = 1 := by
      simpa [augV4, coeff_toAlg] using h1
    rw [haug] at haug1
    exact zero_ne_one haug1
  have hle4 : hammingNorm v ≤ 4 := by
    calc
      hammingNorm v ≤ Fintype.card V4' := Finset.card_filter_le _ _
      _ = 4 := by decide
  have hne0 : hammingNorm v ≠ 0 := fun hw0 => h0 (by
    have hv0 : v = 0 := hammingNorm_eq_zero.1 hw0
    rw [hv0, map_zero])
  have hne4 : hammingNorm v ≠ 4 := fun hw4 => hs (by
    have hcard : (Finset.univ.filter fun g : V4' => v g ≠ 0).card = Fintype.card V4' := by
      simpa [hammingNorm, show Fintype.card V4' = 4 by decide] using hw4
    have hall : Finset.univ.filter (fun g : V4' => v g ≠ 0) = Finset.univ :=
      Finset.eq_univ_of_card _ hcard
    have hv1 : v = fun _ => 1 := funext fun g => by
      have hmem : g ∈ Finset.univ.filter (fun x : V4' => v x ≠ 0) := by rw [hall]; simp
      exact (f2_cases (v g)).resolve_left (Finset.mem_filter.1 hmem).2
    rw [hv1]; rfl)
  obtain ⟨m, hm⟩ := hev
  omega

private theorem v4_dvd_of_mul_eq_zero {a b : AddMonoidAlgebra F2 V4'}
    (ha : augV4 a = 0) (_hb : augV4 b = 0) (ha0 : a ≠ 0) (has : a ≠ sV4)
    (hab : a * b = 0) : ∃ q : AddMonoidAlgebra F2 V4', b = a * q := by
  let va := toAlg.symm a
  have hva_to : toAlg va = a := LinearEquiv.apply_symm_apply _ a
  have hw2 : hammingNorm va = 2 := v4_hammingNorm_eq_two (hva_to.symm ▸ ha)
    (hva_to.symm ▸ ha0) (hva_to.symm ▸ has)
  have hcard2 : (Finset.univ.filter fun g : V4' => va g ≠ 0).card = 2 := by
    simpa [hammingNorm] using hw2
  obtain ⟨g₁, g₂, hg12, hset⟩ := Finset.card_eq_two.1 hcard2
  have ha_eq : a = AddMonoidAlgebra.single g₁ (1 : F2) + AddMonoidAlgebra.single g₂ (1 : F2) := by
    rw [← hva_to]
    ext g
    rw [coeff_toAlg]
    change va g = (AddMonoidAlgebra.single g₁ (1 : F2)).coeff g +
      (AddMonoidAlgebra.single g₂ (1 : F2)).coeff g
    rw [AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply, Finsupp.single_apply]
    by_cases h1 : g₁ = g
    · subst h1
      have hmem : g₁ ∈ Finset.univ.filter (fun x : V4' => va x ≠ 0) := by rw [hset]; simp
      have hval : va g₁ = 1 := (f2_cases (va g₁)).resolve_left (Finset.mem_filter.1 hmem).2
      simp [hval, Ne.symm hg12]
    · by_cases h2 : g₂ = g
      · subst h2
        have hmem : g₂ ∈ Finset.univ.filter (fun x : V4' => va x ≠ 0) := by rw [hset]; simp
        have hval : va g₂ = 1 := (f2_cases (va g₂)).resolve_left (Finset.mem_filter.1 hmem).2
        simp [hval, h1]
      · have hnot : g ∉ Finset.univ.filter (fun x : V4' => va x ≠ 0) := by
          rw [hset]; simp [Ne.symm h1, Ne.symm h2]
        have hval : va g = 0 := by
          by_contra hne
          exact hnot (Finset.mem_filter.2 ⟨Finset.mem_univ g, hne⟩)
        simp [h1, h2, hval]
  let t : V4' := g₁ + g₂
  have ht_ne : t ≠ 0 := fun ht0 => hg12 (by
    change g₁ + g₂ = 0 at ht0
    calc
      g₁ = g₁ + (g₁ + g₂) := by rw [ht0, add_zero]
      _ = (g₁ + g₁) + g₂ := by abel
      _ = g₂ := by rw [v4_add_self, zero_add])
  have ha_fac : a =
      AddMonoidAlgebra.single g₁ (1 : F2) * (1 + AddMonoidAlgebra.single t (1 : F2)) := by
    rw [ha_eq, mul_add, mul_one, AddMonoidAlgebra.single_mul_single, mul_one]
    have hg1t : g₁ + t = g₂ := by
      dsimp only [t]
      calc
        g₁ + (g₁ + g₂) = (g₁ + g₁) + g₂ := by abel
        _ = g₂ := by rw [v4_add_self, zero_add]
    rw [hg1t]
  have h1t_b : (1 + AddMonoidAlgebra.single t (1 : F2)) * b = 0 := by
    have := congrArg (AddMonoidAlgebra.single g₁ (1 : F2) * ·) hab
    rw [mul_zero, ha_fac, ← mul_assoc, ← mul_assoc, AddMonoidAlgebra.single_mul_single,
      v4_add_self, mul_one, ← AddMonoidAlgebra.one_def, one_mul] at this
    exact this
  have hcoeff_single_mul : ∀ (g : V4') (r : AddMonoidAlgebra F2 V4') (x : V4'),
      (AddMonoidAlgebra.single g (1 : F2) * r).coeff x = r.coeff (x + g) := fun g r x => by
    have hr := AddMonoidAlgebra.sum_coeff_single r
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp)] at hr
    conv_lhs => rw [← hr, Finset.mul_sum]
    simp_rw [AddMonoidAlgebra.single_mul_single, one_mul]
    rw [coeff_finset_sum, Finset.sum_eq_single (x + g)]
    · have hadd : g + (x + g) = x := by
        calc
          g + (x + g) = x + (g + g) := by abel
          _ = x := by rw [v4_add_self, add_zero]
      rw [hadd, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
    · intro y _ hy
      have hne : g + y ≠ x := fun h => hy (by
        calc
          y = (g + g) + y := by rw [v4_add_self, zero_add]
          _ = (g + y) + g := by abel
          _ = x + g := by rw [h])
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne.symm]
    · simp
  have hbinv : ∀ x : V4', b.coeff (x + t) = b.coeff x := fun x => by
    have hx := congrArg (fun r : AddMonoidAlgebra F2 V4' => r.coeff x) h1t_b
    rw [add_mul, one_mul] at hx
    change b.coeff x + (AddMonoidAlgebra.single t (1 : F2) * b).coeff x = 0 at hx
    rw [hcoeff_single_mul] at hx
    calc
      b.coeff (x + t) = 0 + b.coeff (x + t) := (zero_add _).symm
      _ = (b.coeff x + b.coeff x) + b.coeff (x + t) := by rw [F2.add_self]
      _ = b.coeff x + (b.coeff x + b.coeff (x + t)) := by ring
      _ = b.coeff x := by rw [hx, add_zero]
  have hex_h : ∃ h : V4', h ≠ 0 ∧ h ≠ t := by
    have hcard_s : ({0, t} : Finset V4').card < Fintype.card V4' := by
      rw [Finset.card_pair ht_ne.symm]; decide
    have hne : (Finset.univ \ ({0, t} : Finset V4')).Nonempty := by
      rw [← Finset.ne_empty_iff_nonempty]
      intro hemp
      have hsub : (Finset.univ : Finset V4') ⊆ {0, t} := Finset.sdiff_eq_empty_iff_subset.1 hemp
      have := Finset.card_le_card hsub
      rw [Finset.card_univ] at this
      omega
    obtain ⟨h, hh⟩ := hne
    have hh' := (Finset.mem_sdiff.1 hh).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hh'
    exact ⟨h, hh'.1, hh'.2⟩
  obtain ⟨h, hh0, hht⟩ := hex_h
  have hht_ne0 : h + t ≠ 0 := fun h0 => hht (by
    calc
      h = h + (t + t) := by rw [v4_add_self, add_zero]
      _ = (h + t) + t := by abel
      _ = t := by rw [h0, zero_add])
  have hht_net : h + t ≠ t := fun h1 => hh0 (by
    calc
      h = (h + t) + t := by rw [add_assoc, v4_add_self, add_zero]
      _ = t + t := by rw [h1]
      _ = 0 := v4_add_self t)
  have hht_neh : h + t ≠ h := fun h1 => ht_ne (by
    calc
      t = (h + h) + t := by rw [v4_add_self, zero_add]
      _ = h + (h + t) := by abel
      _ = h + h := by rw [h1]
      _ = 0 := v4_add_self h)
  let q₀ : AddMonoidAlgebra F2 V4' :=
    AddMonoidAlgebra.single (0 : V4') (b.coeff 0) + AddMonoidAlgebra.single h (b.coeff h)
  refine ⟨AddMonoidAlgebra.single g₁ (1 : F2) * q₀, ?_⟩
  have hrhs : a * (AddMonoidAlgebra.single g₁ (1 : F2) * q₀) =
      (1 + AddMonoidAlgebra.single t (1 : F2)) * q₀ := by
    rw [ha_fac]
    calc
      AddMonoidAlgebra.single g₁ (1 : F2) * (1 + AddMonoidAlgebra.single t (1 : F2)) *
          (AddMonoidAlgebra.single g₁ (1 : F2) * q₀)
          = (AddMonoidAlgebra.single g₁ (1 : F2) * AddMonoidAlgebra.single g₁ (1 : F2)) *
              ((1 + AddMonoidAlgebra.single t (1 : F2)) * q₀) := by ring
      _ = (1 + AddMonoidAlgebra.single t (1 : F2)) * q₀ := by
        rw [AddMonoidAlgebra.single_mul_single, v4_add_self, mul_one,
          ← AddMonoidAlgebra.one_def, one_mul]
  rw [hrhs]
  have hcover : ∀ x : V4', x = 0 ∨ x = t ∨ x = h ∨ x = h + t := fun x => by
    have h4 : ({0, t, h, h + t} : Finset V4').card = 4 := by
      simp [Finset.card_insert_of_notMem, ht_ne.symm, hh0.symm, hht.symm, hht_ne0.symm,
        hht_net.symm, hht_neh.symm]
    have hall : ({0, t, h, h + t} : Finset V4') = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [h4]; decide)
    have hmem : x ∈ ({0, t, h, h + t} : Finset V4') := by rw [hall]; simp
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem
  ext x
  rw [add_mul, one_mul]
  change b.coeff x = q₀.coeff x + (AddMonoidAlgebra.single t (1 : F2) * q₀).coeff x
  rw [hcoeff_single_mul]
  have hq_coeff : ∀ y : V4', q₀.coeff y =
      (if (0 : V4') = y then b.coeff 0 else 0) + (if h = y then b.coeff h else 0) := fun y => by
    change (AddMonoidAlgebra.single (0 : V4') (b.coeff 0)).coeff y +
      (AddMonoidAlgebra.single h (b.coeff h)).coeff y = _
    rw [AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply, Finsupp.single_apply]
  rw [hq_coeff x, hq_coeff (x + t)]
  rcases hcover x with rfl | rfl | rfl | rfl
  · simp [ht_ne.symm, hh0, hht]
  · have h1 := hbinv 0
    rw [zero_add] at h1
    simp [ht_ne.symm, hht, v4_add_self, hh0, h1]
  · simp [hh0.symm, hht_ne0.symm, hht_neh.symm]
  · have h1 := hbinv h
    have hadd : h + t + t = h := by rw [add_assoc, v4_add_self, add_zero]
    simp [hht_ne0.symm, hht_neh.symm, hadd, hh0.symm, h1]

private theorem v4_not_isPrincipalTriple_exists_mul_ne {a b c : V4' → F2}
    (hnotP : ¬ IsPrincipalTriple (toAlg a) (toAlg b) (toAlg c)) :
    augV4 (toAlg a) = 0 ∧ augV4 (toAlg b) = 0 ∧ augV4 (toAlg c) = 0 ∧
      (toAlg a * toAlg b ≠ 0 ∨ toAlg b * toAlg c ≠ 0 ∨ toAlg c * toAlg a ≠ 0) := by
  let ta := toAlg a
  let tb := toAlg b
  let tc := toAlg c
  have hauga : augV4 ta = 0 := by
    by_contra h
    have h1 : augV4 ta = 1 := (f2_cases (augV4 ta)).resolve_left h
    obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.1 (v4_isUnit_of_aug_eq_one h1)
    exact hnotP ⟨1, ta, tb, tc, u, 0, 0, by ring, by ring, by ring, by simpa using hu⟩
  have haugb : augV4 tb = 0 := by
    by_contra h
    have h1 : augV4 tb = 1 := (f2_cases (augV4 tb)).resolve_left h
    obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.1 (v4_isUnit_of_aug_eq_one h1)
    exact hnotP ⟨1, ta, tb, tc, 0, u, 0, by ring, by ring, by ring, by simpa using hu⟩
  have haugc : augV4 tc = 0 := by
    by_contra h
    have h1 : augV4 tc = 1 := (f2_cases (augV4 tc)).resolve_left h
    obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.1 (v4_isUnit_of_aug_eq_one h1)
    exact hnotP ⟨1, ta, tb, tc, 0, 0, u, by ring, by ring, by ring, by simpa using hu⟩
  have hnot_all_m2 : ¬ ((ta = 0 ∨ ta = sV4) ∧ (tb = 0 ∨ tb = sV4) ∧ (tc = 0 ∨ tc = sV4)) := by
    rintro ⟨ha', hb', hc'⟩
    have hgen : ∀ r : AddMonoidAlgebra F2 V4', (r = 0 ∨ r = sV4) → ∃ q, r = sV4 * q := by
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

/-- **Unconditional `d_Z ≤ 2` for every non-principal tricycle code on `G = ℤ₂ × ℤ₂`**:
even though Menon et al.'s distributivity lemma and the direct `zOfX` map both fail on `ℤ₂ × ℤ₂`,
every non-principal triple `(a, b, c)` over `𝔽₂[ℤ₂ × ℤ₂]` admits an explicit weight-`2`
`Z`-logical (`ofBlks a 0 0`, `ofBlks 0 b 0`, or `ofBlks 0 0 c`). -/
theorem zDistance_le_two_of_not_isPrincipalTriple_v4 {a b c : V4' → F2}
    (hnotP : ¬ IsPrincipalTriple (toAlg a) (toAlg b) (toAlg c)) :
    (groupCode a b c).zDistance ≤ 2 := by
  let ta := toAlg a
  let tb := toAlg b
  let tc := toAlg c
  obtain ⟨hauga, haugb, haugc, hpair_ne⟩ := v4_not_isPrincipalTriple_exists_mul_ne hnotP
  have hmem_m2_sum : ∀ {x y : AddMonoidAlgebra F2 V4'},
      (x = 0 ∨ x = sV4) → (y = 0 ∨ y = sV4) → x + y = 0 ∨ x + y = sV4 := by
    rintro x y (rfl | rfl) (rfl | rfl)
    · left; ring
    · right; ring
    · right; ring
    · left; rw [← two_mul, two_eq_zero_addMonoidAlgebra, zero_mul]
  have hsV4_ne : sV4 ≠ 0 := fun h => by
    have := congrArg (fun r : AddMonoidAlgebra F2 V4' => r.coeff (0, 0)) h
    simp [sV4] at this
  have haug_zero_of_sV4_mul : ∀ u : AddMonoidAlgebra F2 V4', sV4 * u = 0 → augV4 u = 0 :=
    fun u hu => by
      rw [v4_mul_sV4] at hu
      by_contra hne
      simp only [hne, ↓reduceIte] at hu
      exact hsV4_ne hu
  have hmul_zero_of_m2 : ∀ {x y : AddMonoidAlgebra F2 V4'},
      (x = 0 ∨ x = sV4) → augV4 y = 0 → x * y = 0 := by
    rintro x y (rfl | rfl) hy
    · exact zero_mul y
    · rw [v4_mul_sV4]; simp [hy]
  have hne_m2_of_mul_ne : ∀ {x y : AddMonoidAlgebra F2 V4'},
      augV4 x = 0 → augV4 y = 0 → x * y ≠ 0 → x ≠ 0 ∧ x ≠ sV4 ∧ x * y = sV4 := by
    intro x y hx hy hne
    have hxy := v4_aug_zero_mul_mem hx hy
    have hs : x * y = sV4 := hxy.resolve_left hne
    refine ⟨fun h0 => hne (by rw [h0, zero_mul]),
      fun hxs => hne (by rw [hxs, v4_mul_sV4]; simp [hy]), hs⟩
  have hself : ∀ r : AddMonoidAlgebra F2 V4', r + r = 0 := fun r => by
    rw [← two_mul, two_eq_zero_addMonoidAlgebra, zero_mul]
  have hz_mem_imp : ∀ z : Fin 3 × V4' → F2,
      z ∈ (groupCode a b c).C_Z →
      ∃ u v w : AddMonoidAlgebra F2 V4',
        toAlg (blk z 0) = tc * u + tb * w ∧
        toAlg (blk z 1) = tc * v + ta * w ∧
        toAlg (blk z 2) = ta * u + tb * v := fun z hz => by
    rw [groupCode, code, CSSCode.ofCheck_C_Z, mem_ofGenerator_hZ_iff] at hz
    obtain ⟨u, v, w, h0, h1, h2⟩ := hz
    refine ⟨toAlg u, toAlg v, toAlg w, ?_, ?_, ?_⟩
    · have := congrArg (fun t => toAlg (rev t)) h0
      simpa [v4_rev_eq, rev_add, rev_circMatrix_transpose_mulVec, toAlg_circMatrix_mulVec,
        ta, tb, tc] using this
    · have := congrArg (fun t => toAlg (rev t)) h1
      simpa [v4_rev_eq, rev_add, rev_circMatrix_transpose_mulVec, toAlg_circMatrix_mulVec,
        ta, tb, tc] using this
    · have := congrArg (fun t => toAlg (rev t)) h2
      simpa [v4_rev_eq, rev_add, rev_circMatrix_transpose_mulVec, toAlg_circMatrix_mulVec,
        ta, tb, tc] using this
  rcases hpair_ne with hab_ne | hbc_ne | hca_ne
  · -- Case 1: `ta * tb = sV4 ≠ 0`, witness `z = ofBlks a 0 0`.
    obtain ⟨ha0, has, habs⟩ := hne_m2_of_mul_ne hauga haugb hab_ne
    let z : Fin 3 × V4' → F2 := ofBlks a 0 0
    have hz_dual : z ∈ (groupCode a b c).C_X.dual := by
      rw [groupCode, code, CSSCode.ofCheck_C_X, LinearCode.dual_ofGenerator,
        LinearCode.mem_ofCheck, hX_mulVec_eq_zero_iff]
      apply toAlg.injective
      simp only [z, blk_ofBlks_zero, blk_ofBlks_one, blk_ofBlks_two, Matrix.mulVec_zero,
        add_zero, map_zero]
      have hrev := congrArg toAlg (rev_circMatrix_transpose_mulVec a a)
      rw [v4_rev_eq, v4_rev_eq, toAlg_circMatrix_mulVec] at hrev
      rw [hrev, v4_sq_eq, hauga]
      simp
    have hz_not : z ∉ (groupCode a b c).C_Z := by
      intro hmem
      obtain ⟨u, v, w, h0, h1, h2⟩ := hz_mem_imp z hmem
      simp only [z, blk_ofBlks_zero, blk_ofBlks_one, blk_ofBlks_two, map_zero] at h0 h1 h2
      have ha_sq : ta * ta = 0 := by rw [v4_sq_eq, hauga]; simp
      have hb_sq : tb * tb = 0 := by rw [v4_sq_eq, haugb]; simp
      have hu : augV4 u = 0 := haug_zero_of_sV4_mul u (by
        calc
          sV4 * u = (ta * tb) * u := by rw [habs]
          _ = (ta * tb) * u + ((tb * tb) * v + (tb * tb) * v) := by rw [hself, add_zero]
          _ = tb * (ta * u + tb * v) + (tb * tb) * v := by ring
          _ = 0 := by rw [← h2, hb_sq]; ring)
      have hv : augV4 v = 0 := haug_zero_of_sV4_mul v (by
        calc
          sV4 * v = (ta * tb) * v := by rw [habs]
          _ = (ta * tb) * v + ((ta * ta) * u + (ta * ta) * u) := by rw [hself, add_zero]
          _ = ta * (ta * u + tb * v) + (ta * ta) * u := by ring
          _ = 0 := by rw [← h2, ha_sq]; ring)
      have hw : augV4 w = 0 := haug_zero_of_sV4_mul w (by
        have hbtcv : (tb * tc) * v = 0 := hmul_zero_of_m2 (v4_aug_zero_mul_mem haugb haugc) hv
        calc
          sV4 * w = (ta * tb) * w := by rw [habs]
          _ = (ta * tb) * w + ((tb * tc) * v + (tb * tc) * v) := by rw [hself, add_zero]
          _ = tb * (tc * v + ta * w) + (tb * tc) * v := by ring
          _ = 0 := by rw [← h1, hbtcv]; ring)
      have hm2 := hmem_m2_sum (v4_aug_zero_mul_mem haugc hu) (v4_aug_zero_mul_mem haugb hw)
      rw [← h0] at hm2
      exact hm2.elim ha0 has
    have hwz : hammingNorm z = 2 := by
      rw [hammingNorm_eq_sum_blk]
      simp only [z, blk_ofBlks_zero, blk_ofBlks_one, blk_ofBlks_two, hammingNorm_zero, add_zero]
      exact v4_hammingNorm_eq_two hauga ha0 has
    exact (CSSCode.zDistance_le hz_dual hz_not).trans (by rw [hwz]; rfl)
  · -- Case 2: `tb * tc = sV4 ≠ 0`, witness `z = ofBlks 0 b 0`.
    obtain ⟨hb0, hbs, hbcs⟩ := hne_m2_of_mul_ne haugb haugc hbc_ne
    let z : Fin 3 × V4' → F2 := ofBlks 0 b 0
    have hz_dual : z ∈ (groupCode a b c).C_X.dual := by
      rw [groupCode, code, CSSCode.ofCheck_C_X, LinearCode.dual_ofGenerator,
        LinearCode.mem_ofCheck, hX_mulVec_eq_zero_iff]
      apply toAlg.injective
      simp only [z, blk_ofBlks_zero, blk_ofBlks_one, blk_ofBlks_two, Matrix.mulVec_zero,
        zero_add, add_zero, map_zero]
      have hrev := congrArg toAlg (rev_circMatrix_transpose_mulVec b b)
      rw [v4_rev_eq, v4_rev_eq, toAlg_circMatrix_mulVec] at hrev
      rw [hrev, v4_sq_eq, haugb]
      simp
    have hz_not : z ∉ (groupCode a b c).C_Z := by
      intro hmem
      obtain ⟨u, v, w, h0, h1, h2⟩ := hz_mem_imp z hmem
      simp only [z, blk_ofBlks_zero, blk_ofBlks_one, blk_ofBlks_two, map_zero] at h0 h1 h2
      have hb_sq : tb * tb = 0 := by rw [v4_sq_eq, haugb]; simp
      have hc_sq : tc * tc = 0 := by rw [v4_sq_eq, haugc]; simp
      have hu : augV4 u = 0 := haug_zero_of_sV4_mul u (by
        calc
          sV4 * u = (tb * tc) * u := by rw [hbcs]
          _ = (tb * tc) * u + ((tb * tb) * w + (tb * tb) * w) := by rw [hself, add_zero]
          _ = tb * (tc * u + tb * w) + (tb * tb) * w := by ring
          _ = 0 := by rw [← h0, hb_sq]; ring)
      have hw : augV4 w = 0 := haug_zero_of_sV4_mul w (by
        calc
          sV4 * w = (tb * tc) * w := by rw [hbcs]
          _ = (tb * tc) * w + ((tc * tc) * u + (tc * tc) * u) := by rw [hself, add_zero]
          _ = tc * (tc * u + tb * w) + (tc * tc) * u := by ring
          _ = 0 := by rw [← h0, hc_sq]; ring)
      have hv : augV4 v = 0 := haug_zero_of_sV4_mul v (by
        have hctau : (tc * ta) * u = 0 := hmul_zero_of_m2 (v4_aug_zero_mul_mem haugc hauga) hu
        calc
          sV4 * v = (tb * tc) * v := by rw [hbcs]
          _ = (tb * tc) * v + ((tc * ta) * u + (tc * ta) * u) := by rw [hself, add_zero]
          _ = tc * (ta * u + tb * v) + (tc * ta) * u := by ring
          _ = 0 := by rw [← h2, hctau]; ring)
      have hm2 := hmem_m2_sum (v4_aug_zero_mul_mem haugc hv) (v4_aug_zero_mul_mem hauga hw)
      rw [← h1] at hm2
      exact hm2.elim hb0 hbs
    have hwz : hammingNorm z = 2 := by
      rw [hammingNorm_eq_sum_blk]
      simp only [z, blk_ofBlks_zero, blk_ofBlks_one, blk_ofBlks_two, hammingNorm_zero,
        zero_add, add_zero]
      exact v4_hammingNorm_eq_two haugb hb0 hbs
    exact (CSSCode.zDistance_le hz_dual hz_not).trans (by rw [hwz]; rfl)
  · -- Case 3: `tc * ta = sV4 ≠ 0`, witness `z = ofBlks 0 0 c`.
    obtain ⟨hc0, hcs, hcas⟩ := hne_m2_of_mul_ne haugc hauga hca_ne
    let z : Fin 3 × V4' → F2 := ofBlks 0 0 c
    have hz_dual : z ∈ (groupCode a b c).C_X.dual := by
      rw [groupCode, code, CSSCode.ofCheck_C_X, LinearCode.dual_ofGenerator,
        LinearCode.mem_ofCheck, hX_mulVec_eq_zero_iff]
      apply toAlg.injective
      simp only [z, blk_ofBlks_zero, blk_ofBlks_one, blk_ofBlks_two, Matrix.mulVec_zero,
        zero_add, map_zero]
      have hrev := congrArg toAlg (rev_circMatrix_transpose_mulVec c c)
      rw [v4_rev_eq, v4_rev_eq, toAlg_circMatrix_mulVec] at hrev
      rw [hrev, v4_sq_eq, haugc]
      simp
    have hz_not : z ∉ (groupCode a b c).C_Z := by
      intro hmem
      obtain ⟨u, v, w, h0, h1, h2⟩ := hz_mem_imp z hmem
      simp only [z, blk_ofBlks_zero, blk_ofBlks_one, blk_ofBlks_two, map_zero] at h0 h1 h2
      have ha_sq : ta * ta = 0 := by rw [v4_sq_eq, hauga]; simp
      have hc_sq : tc * tc = 0 := by rw [v4_sq_eq, haugc]; simp
      have hv : augV4 v = 0 := haug_zero_of_sV4_mul v (by
        calc
          sV4 * v = (tc * ta) * v := by rw [hcas]
          _ = (tc * ta) * v + ((ta * ta) * w + (ta * ta) * w) := by rw [hself, add_zero]
          _ = ta * (tc * v + ta * w) + (ta * ta) * w := by ring
          _ = 0 := by rw [← h1, ha_sq]; ring)
      have hw : augV4 w = 0 := haug_zero_of_sV4_mul w (by
        calc
          sV4 * w = (tc * ta) * w := by rw [hcas]
          _ = (tc * ta) * w + ((tc * tc) * v + (tc * tc) * v) := by rw [hself, add_zero]
          _ = tc * (tc * v + ta * w) + (tc * tc) * v := by ring
          _ = 0 := by rw [← h1, hc_sq]; ring)
      have hu : augV4 u = 0 := haug_zero_of_sV4_mul u (by
        have hatbw : (ta * tb) * w = 0 := hmul_zero_of_m2 (v4_aug_zero_mul_mem hauga haugb) hw
        calc
          sV4 * u = (tc * ta) * u := by rw [hcas]
          _ = (tc * ta) * u + ((ta * tb) * w + (ta * tb) * w) := by rw [hself, add_zero]
          _ = ta * (tc * u + tb * w) + (ta * tb) * w := by ring
          _ = 0 := by rw [← h0, hatbw]; ring)
      have hm2 := hmem_m2_sum (v4_aug_zero_mul_mem hauga hu) (v4_aug_zero_mul_mem haugb hv)
      rw [← h2] at hm2
      exact hm2.elim hc0 hcs
    have hwz : hammingNorm z = 2 := by
      rw [hammingNorm_eq_sum_blk]
      simp only [z, blk_ofBlks_zero, blk_ofBlks_one, blk_ofBlks_two, hammingNorm_zero, zero_add]
      exact v4_hammingNorm_eq_two haugc hc0 hcs
    exact (CSSCode.zDistance_le hz_dual hz_not).trans (by rw [hwz]; rfl)

/-- **Unconditional Menon et al. Theorem `thm::dzdx` (`d_Z ≤ d_X`) on `G = ℤ₂ × ℤ₂`**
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

private theorem zDistance_le_xDistance_of_addEquiv {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H] (e : H ≃+ G) (a b c : G → F2)
    (hH : (groupCode (a ∘ e) (b ∘ e) (c ∘ e)).zDistance ≤
      (groupCode (a ∘ e) (b ∘ e) (c ∘ e)).xDistance) :
    (groupCode a b c).zDistance ≤ (groupCode a b c).xDistance := by
  let pull : (Fin 3 × G → F2) → (Fin 3 × H → F2) := fun v p => v (p.1, e p.2)
  have hpull_norm : ∀ v : Fin 3 × G → F2, hammingNorm (pull v) = hammingNorm v := fun v => by
    let pe : Fin 3 × H ≃ Fin 3 × G := Equiv.prodCongr (Equiv.refl (Fin 3)) e.toEquiv
    have hcomp : pull v = v ∘ pe := rfl
    rw [hcomp]
    exact hammingNorm_comp_equiv pe v
  have hcirc_pull : ∀ (f w : G → F2) (h : H),
      (circMatrix (f ∘ e) *ᵥ (w ∘ e)) h = (circMatrix f *ᵥ w) (e h) := fun f w h => by
    simp only [Matrix.mulVec, dotProduct, circMatrix, Matrix.of_apply, Function.comp_apply]
    rw [← e.toEquiv.sum_comp (fun g => f (e h - g) * w g)]
    refine Finset.sum_congr rfl fun h' _ => ?_
    rw [map_sub]; rfl
  have hcircT_pull : ∀ (f w : G → F2) (h : H),
      ((circMatrix (f ∘ e))ᵀ *ᵥ (w ∘ e)) h = ((circMatrix f)ᵀ *ᵥ w) (e h) := fun f w h => by
    simp only [Matrix.mulVec, dotProduct, circMatrix, Matrix.transpose_apply, Matrix.of_apply,
      Function.comp_apply]
    rw [← e.toEquiv.sum_comp (fun g => f (g - e h) * w g)]
    refine Finset.sum_congr rfl fun h' _ => ?_
    rw [map_sub]; rfl
  have hmem_CX : ∀ x : Fin 3 × G → F2,
      pull x ∈ (groupCode (a ∘ e) (b ∘ e) (c ∘ e)).C_X ↔ x ∈ (groupCode a b c).C_X := fun x => by
    simp only [groupCode, code, CSSCode.ofCheck_C_X, mem_ofGenerator_hX_iff]
    constructor
    · rintro ⟨u, h0, h1, h2⟩
      refine ⟨u ∘ e.symm, ?_, ?_, ?_⟩
      · funext g
        have := congrFun h0 (e.symm g)
        have hcomp : (u ∘ e.symm) ∘ e = u := funext fun h => by simp
        rw [← hcomp, hcirc_pull] at this
        simpa [pull, blk] using this
      · funext g
        have := congrFun h1 (e.symm g)
        have hcomp : (u ∘ e.symm) ∘ e = u := funext fun h => by simp
        rw [← hcomp, hcirc_pull] at this
        simpa [pull, blk] using this
      · funext g
        have := congrFun h2 (e.symm g)
        have hcomp : (u ∘ e.symm) ∘ e = u := funext fun h => by simp
        rw [← hcomp, hcirc_pull] at this
        simpa [pull, blk] using this
    · rintro ⟨u, h0, h1, h2⟩
      refine ⟨u ∘ e, ?_, ?_, ?_⟩
      · funext h; rw [hcirc_pull]; exact congrFun h0 (e h)
      · funext h; rw [hcirc_pull]; exact congrFun h1 (e h)
      · funext h; rw [hcirc_pull]; exact congrFun h2 (e h)
  have hmem_CZ : ∀ z : Fin 3 × G → F2,
      pull z ∈ (groupCode (a ∘ e) (b ∘ e) (c ∘ e)).C_Z ↔ z ∈ (groupCode a b c).C_Z := fun z => by
    simp only [groupCode, code, CSSCode.ofCheck_C_Z, mem_ofGenerator_hZ_iff]
    constructor
    · rintro ⟨u, v, w, h0, h1, h2⟩
      refine ⟨u ∘ e.symm, v ∘ e.symm, w ∘ e.symm, ?_, ?_, ?_⟩
      · funext g
        have := congrFun h0 (e.symm g)
        have hu : (u ∘ e.symm) ∘ e = u := funext fun h => by simp
        have hw : (w ∘ e.symm) ∘ e = w := funext fun h => by simp
        simp only [Pi.add_apply] at this ⊢
        rw [← hu, ← hw, hcircT_pull, hcircT_pull] at this
        simpa [pull, blk] using this
      · funext g
        have := congrFun h1 (e.symm g)
        have hv : (v ∘ e.symm) ∘ e = v := funext fun h => by simp
        have hw : (w ∘ e.symm) ∘ e = w := funext fun h => by simp
        simp only [Pi.add_apply] at this ⊢
        rw [← hv, ← hw, hcircT_pull, hcircT_pull] at this
        simpa [pull, blk] using this
      · funext g
        have := congrFun h2 (e.symm g)
        have hu : (u ∘ e.symm) ∘ e = u := funext fun h => by simp
        have hv : (v ∘ e.symm) ∘ e = v := funext fun h => by simp
        simp only [Pi.add_apply] at this ⊢
        rw [← hu, ← hv, hcircT_pull, hcircT_pull] at this
        simpa [pull, blk] using this
    · rintro ⟨u, v, w, h0, h1, h2⟩
      refine ⟨u ∘ e, v ∘ e, w ∘ e, ?_, ?_, ?_⟩
      · funext h; simp only [Pi.add_apply]; rw [hcircT_pull, hcircT_pull]; exact congrFun h0 (e h)
      · funext h; simp only [Pi.add_apply]; rw [hcircT_pull, hcircT_pull]; exact congrFun h1 (e h)
      · funext h; simp only [Pi.add_apply]; rw [hcircT_pull, hcircT_pull]; exact congrFun h2 (e h)
  have hmem_CX_dual : ∀ z : Fin 3 × G → F2,
      pull z ∈ (groupCode (a ∘ e) (b ∘ e) (c ∘ e)).C_X.dual ↔
        z ∈ (groupCode a b c).C_X.dual := fun z => by
    simp only [groupCode, code, CSSCode.ofCheck_C_X, LinearCode.dual_ofGenerator,
      LinearCode.mem_ofCheck, hX_mulVec_eq_zero_iff]
    constructor
    · intro hz
      funext g
      have := congrFun hz (e.symm g)
      simp only [Pi.add_apply, Pi.zero_apply] at this ⊢
      have h0 : blk (pull z) 0 = blk z 0 ∘ e := rfl
      have h1 : blk (pull z) 1 = blk z 1 ∘ e := rfl
      have h2 : blk (pull z) 2 = blk z 2 ∘ e := rfl
      rw [h0, h1, h2, hcircT_pull, hcircT_pull, hcircT_pull] at this
      simpa using this
    · intro hz
      funext h
      simp only [Pi.add_apply, Pi.zero_apply]
      have h0 : blk (pull z) 0 = blk z 0 ∘ e := rfl
      have h1 : blk (pull z) 1 = blk z 1 ∘ e := rfl
      have h2 : blk (pull z) 2 = blk z 2 ∘ e := rfl
      rw [h0, h1, h2, hcircT_pull, hcircT_pull, hcircT_pull]
      exact congrFun hz (e h)
  have hmem_CZ_dual : ∀ x : Fin 3 × G → F2,
      pull x ∈ (groupCode (a ∘ e) (b ∘ e) (c ∘ e)).C_Z.dual ↔
        x ∈ (groupCode a b c).C_Z.dual := fun x => by
    simp only [groupCode, code, CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator,
      LinearCode.mem_ofCheck, hZ_mulVec_eq_zero_iff]
    constructor
    · rintro ⟨h0, h1, h2⟩
      refine ⟨funext fun g => ?_, funext fun g => ?_, funext fun g => ?_⟩
      · have := congrFun h0 (e.symm g)
        simp only [Pi.add_apply, Pi.zero_apply] at this ⊢
        have hb0 : blk (pull x) 0 = blk x 0 ∘ e := rfl
        have hb2 : blk (pull x) 2 = blk x 2 ∘ e := rfl
        rw [hb0, hb2, hcirc_pull, hcirc_pull] at this
        simpa using this
      · have := congrFun h1 (e.symm g)
        simp only [Pi.add_apply, Pi.zero_apply] at this ⊢
        have hb1 : blk (pull x) 1 = blk x 1 ∘ e := rfl
        have hb2 : blk (pull x) 2 = blk x 2 ∘ e := rfl
        rw [hb1, hb2, hcirc_pull, hcirc_pull] at this
        simpa using this
      · have := congrFun h2 (e.symm g)
        simp only [Pi.add_apply, Pi.zero_apply] at this ⊢
        have hb0 : blk (pull x) 0 = blk x 0 ∘ e := rfl
        have hb1 : blk (pull x) 1 = blk x 1 ∘ e := rfl
        rw [hb0, hb1, hcirc_pull, hcirc_pull] at this
        simpa using this
    · rintro ⟨h0, h1, h2⟩
      refine ⟨funext fun h => ?_, funext fun h => ?_, funext fun h => ?_⟩
      · simp only [Pi.add_apply, Pi.zero_apply]
        have hb0 : blk (pull x) 0 = blk x 0 ∘ e := rfl
        have hb2 : blk (pull x) 2 = blk x 2 ∘ e := rfl
        rw [hb0, hb2, hcirc_pull, hcirc_pull]
        exact congrFun h0 (e h)
      · simp only [Pi.add_apply, Pi.zero_apply]
        have hb1 : blk (pull x) 1 = blk x 1 ∘ e := rfl
        have hb2 : blk (pull x) 2 = blk x 2 ∘ e := rfl
        rw [hb1, hb2, hcirc_pull, hcirc_pull]
        exact congrFun h1 (e h)
      · simp only [Pi.add_apply, Pi.zero_apply]
        have hb0 : blk (pull x) 0 = blk x 0 ∘ e := rfl
        have hb1 : blk (pull x) 1 = blk x 1 ∘ e := rfl
        rw [hb0, hb1, hcirc_pull, hcirc_pull]
        exact congrFun h2 (e h)
  have hdz_le : (groupCode a b c).zDistance ≤ (groupCode (a ∘ e) (b ∘ e) (c ∘ e)).zDistance := by
    conv_rhs => rw [CSSCode.zDistance]
    rw [le_iInf_iff]
    rintro ⟨zH, hzH, hnotH⟩
    let zG : Fin 3 × G → F2 := fun p => zH (p.1, e.symm p.2)
    have hpull_zG : pull zG = zH := by funext ⟨j, h⟩; simp [pull, zG]
    have hzG : zG ∈ (groupCode a b c).C_X.dual := (hmem_CX_dual zG).1 (hpull_zG.symm ▸ hzH)
    have hnotG : zG ∉ (groupCode a b c).C_Z := fun h => hnotH (hpull_zG ▸ (hmem_CZ zG).2 h)
    have hnorm : hammingNorm zG = hammingNorm zH := by rw [← hpull_norm zG, hpull_zG]
    exact (CSSCode.zDistance_le hzG hnotG).trans (by rw [hnorm])
  have hdx_le : (groupCode (a ∘ e) (b ∘ e) (c ∘ e)).xDistance ≤ (groupCode a b c).xDistance := by
    conv_rhs => rw [CSSCode.xDistance]
    rw [le_iInf_iff]
    rintro ⟨xG, hxG, hnotG⟩
    have hxH : pull xG ∈ (groupCode (a ∘ e) (b ∘ e) (c ∘ e)).C_Z.dual := (hmem_CZ_dual xG).2 hxG
    have hnotH : pull xG ∉ (groupCode (a ∘ e) (b ∘ e) (c ∘ e)).C_X :=
      fun h => hnotG ((hmem_CX xG).1 h)
    exact (CSSCode.xDistance_le hxH hnotH).trans (by rw [hpull_norm xG])
  exact hdz_le.trans (hH.trans hdx_le)

/-- **Unconditional Menon et al. Theorem `thm::dzdx` (`d_Z ≤ d_X`) for every finite abelian group
`G` of order at most `7`** (`ℤ₁, ℤ₂, ℤ₃, ℤ₄, ℤ₂ × ℤ₂, ℤ₅, ℤ₆, ℤ₇`): holds for every triple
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
          calc
            (x + y) + (x + y) = (x + x) + (y + y) := by abel
            _ = 0 := by rw [hx, hy, add_zero]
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
          rcases f2_cases r with rfl | rfl <;> rcases f2_cases s with rfl | rfl <;> simp [sm]
        smul_zero := fun r => by
          change sm r 0 = 0
          rcases f2_cases r with rfl | rfl <;> simp [sm]
        smul_add := fun r x y => by
          change sm r (x + y) = sm r x + sm r y
          rcases f2_cases r with rfl | rfl <;> simp [sm]
        add_smul := fun r s x => by
          change sm (r + s) x = sm r x + sm s x
          rcases f2_cases r with rfl | rfl <;> rcases f2_cases s with rfl | rfl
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
    let eV4Fin : V4' ≃+ (Fin 2 → F2) :=
      { toFun := fun p i => if i = 0 then p.1 else p.2
        invFun := fun f => (f 0, f 1)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun f => funext fun i => by fin_cases i <;> rfl
        map_add' := fun p q => funext fun i => by fin_cases i <;> rfl }
    let e : V4' ≃+ G := (eV4Fin.trans eFin2).trans eTG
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
