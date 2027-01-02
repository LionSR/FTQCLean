/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.GroupAlgebra.Tricycle.DistributivityExact
import FTQCLean.Stabilizer.GroupAlgebra.Tricycle.V4Algebra
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.GroupTheory.Index

/-!
# Distributivity in characteristic two and unit blocks

Distributivity over `K[N]` for a field `K` of characteristic two, and the criterion that a
kernel element with a unit block forces a principal triple.
-/

open Finset Matrix Module
open scoped Kronecker

namespace Tricycle

/-! ### Part 1: Structural classification over arbitrary characteristic-2 fields `K` (`𝔽_{2^k}`) -/

section CharTwoField

/-- Structural decomposition principle over any characteristic-2 field `K` (including every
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
  have : IsArtinianRing (AddMonoidAlgebra K Godd) := IsArtinianRing.of_finite K _
  have hP_prod : P (AddMonoidAlgebra (AddMonoidAlgebra K Godd) G2) :=
    prop_of_isArtinian_of_isVNRegular (fun R _ => P (AddMonoidAlgebra R G2))
      (fun e' => hEquiv (addMonoidAlgebraCoeffEquiv e'))
      (fun h1 h2' => hEquiv addMonoidAlgebraProdCoeffEquiv.symm (hProd h1 h2'))
      (@fun R _ _ => by
        have : Subsingleton (AddMonoidAlgebra R G2) :=
          ⟨fun x y => by ext m; exact Subsingleton.elim _ _⟩
        exact hSubsing)
      _ h2A hvn (fun {L} _ h2L => hField h2L e hexp)
  let eDom : AddMonoidAlgebra K G ≃+* AddMonoidAlgebra K (G2 × Godd) :=
    (AddMonoidAlgebra.domCongr K K eqG).toRingEquiv
  let eFull : AddMonoidAlgebra K G ≃+* AddMonoidAlgebra (AddMonoidAlgebra K Godd) G2 :=
    eDom.trans addMonoidAlgebraProdGroupEquiv
  exact hEquiv eFull.symm hP_prod

/-- Sufficiency (`⇐`) over any characteristic-2 field `K`: `AddMonoidAlgebra K G` is a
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

/-- Menon et al.'s distributivity lemma over `K[N]` for any characteristic-2 field `K` (including
every `𝔽_{2^k}`) and every finite abelian group `N` with cyclic Sylow 2-subgroup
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

/-- Three-line non-PIR obstruction over any nontrivial characteristic-2 ring `K`:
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

end Counterexample

/-- PIR dichotomy over any characteristic-2 field `K` (including every `𝔽_{2^k}`):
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

/-- Distributivity classification over any characteristic-2 field `K` (including every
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

/-- Equivalence of distributivity and PIR over any characteristic-2 field `K`:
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

/-! ### Part 2: Unit-block principal-triple criterion and 2-group parity -/

section UnitBlockCriterion

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Unit-block principal-triple criterion (no restriction on `G`): if any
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
      have hv1 : v g₀ = 1 := (F2.eq_zero_or_eq_one (v g₀)).resolve_left hne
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

/-- Lower bound `d_X ≥ 2` for every non-principal abelian tricycle code:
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

/-- `d_X = 1 ⇒ d_Z ≤ d_X` across all finite abelian groups `G` (no 2-torsion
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
      rw [Finset.sum_cons, pow_two_pow_add_charTwo two_eq_zero_addMonoidAlgebra, ih,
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
        have hsq : c * c = c := by rcases F2.eq_zero_or_eq_one c with rfl | rfl <;> rfl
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
      exact (F2.eq_zero_or_eq_one (v g)).resolve_left hne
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

/-- 2-group parity theorem: over any finite abelian 2-group `G` (no cyclic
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

/-- Odd `X`-distance forces `IsPrincipalTriple` and `d_Z ≤ d_X` on every finite abelian 2-group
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

end Tricycle
