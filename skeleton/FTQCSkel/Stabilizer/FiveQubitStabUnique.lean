/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Small
import FTQCSkel.Quantum.Code.SmallPureCodes
import FTQCSkel.Stabilizer.EquivalenceCodeSpace

/-!
# Every `[[5, 1, 3]]` stabilizer is equivalent to the stabilizer of the five-qubit code

Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Section 8.2.2, p. 134, states that the five-qubit code is unique up to single-qubit unitaries.
This file contains the part of the proof that takes place in the Pauli group. A stabilizer on
five qubits with one logical qubit and distance at least three has sixteen elements, and by
the linear program (`QCode.weightCoeff_eq_of_hasParams_five_two_three`) its fifteen elements
other than the identity all have weight four. Counting the elements that act trivially on a
given qubit shows that exactly three of them do, for each of the five qubits, and that these
three show three different Pauli matrices at each other qubit. A stabilizer with this
structure is brought to the stabilizer `XZZXI, IXZZX, XIXZZ, ZXIXZ` of Table 3.2 by one-qubit
Clifford operations (`StabCode.LCEquiv`); no permutation of the qubits is needed.

## Main statements

* `FiveQubit513.weight_eq_four_of_mem`: the elements of a `[[5, 1, 3]]` stabilizer other than
  the identity have weight four.
* `FiveQubit513.ncard_notMem_support`: four elements act trivially on a given qubit.
* `FiveQubit513.lcEquiv_cyclic`, `FiveQubit513.isEquivalent_cyclic`: every `[[5, 1, 3]]`
  stabilizer is locally Clifford equivalent to `FiveQubit513.cyclic`.
* `FiveQubit513.lcEquiv_reindex_cyclic`: every permutation of the qubits of the five-qubit
  code is undone by one-qubit Clifford operations.
-/

open Module

namespace FiveQubit513

/-- **The elements of a `[[5, 1, 3]]` stabilizer other than the identity have weight four**:
the weight enumerator of its code space is `1 + 15 x⁴`
(`QCode.weightCoeff_eq_of_hasParams_five_two_three`) and counts the elements of the stabilizer
(Gottesman, Proposition 7.5). -/
theorem weight_eq_four_of_mem (S : StabCode (Fin 5)) (hk : S.numLogical = 1) (hd : S.DistGE 3)
    {P : Pauli (Fin 5)} (hP : P ∈ S) (hP1 : P ≠ 1) : P.weight = 4 := by
  have hpar : QCode.HasParams (X := fun _ : Fin 5 => F2) S.codeSpace 2 3 :=
    ⟨by rw [S.finrank_codeSpace, hk, pow_one], StabCode.distGE_codeSpace_iff.2 hd⟩
  obtain ⟨h1, h2, h3, -, h5⟩ :=
    S.codeSpace.weightCoeff_eq_of_hasParams_five_two_three (by simp) hpar
  have key : ∀ j, S.codeSpace.weightCoeff j = 0 → P.weight ≠ j := by
    intro j hj hPj
    rw [S.weightCoeff_codeSpace, Nat.cast_eq_zero, StabCode.weightCount,
      Set.ncard_eq_zero (Set.toFinite _)] at hj
    have hmem : P.toSymp ∈ {v : Symp (Fin 5) F2 | v ∈ S.hat ∧ Symp.weight v = j} :=
      ⟨StabCode.toSymp_mem_hat hP, hPj⟩
    rw [hj] at hmem
    exact hmem
  have h0 : P.weight ≠ 0 := fun h =>
    hP1 (S.eq_of_toSymp_eq hP (one_mem _) (by
      rw [GenPauli.toSymp_one]
      exact Symp.weight_eq_zero.1 h))
  have hle : P.weight ≤ 5 := by simpa using P.weight_le_card
  have := key 1 h1
  have := key 2 h2
  have := key 3 h3
  have := key 5 h5
  omega

/-- The Pauli letter `(x_q, z_q)` of a symplectic vector at the qubit `q`, as a linear map. -/
private def letter (q : Fin 5) : Symp (Fin 5) F2 →ₗ[F2] F2 × F2 :=
  (LinearMap.proj (Sum.inl q)).prod (LinearMap.proj (Sum.inr q))

/-- The classes acting trivially on the qubit `a`, as a subspace of the classes of `S`. -/
private def kerAt (S : StabCode (Fin 5)) (a : Fin 5) : Submodule F2 S.hat :=
  LinearMap.ker ((letter a).comp S.hat.subtype)

/-- The letter at `q` of a class of `S` acting trivially on `a`. -/
private def letterOn (S : StabCode (Fin 5)) (a q : Fin 5) : kerAt S a →ₗ[F2] F2 × F2 :=
  (letter q).comp (S.hat.subtype.comp (kerAt S a).subtype)

/-- Under the weight hypothesis, the nonzero classes of `S` have weight four. -/
private theorem weight_eq_four_of_mem_hat {S : StabCode (Fin 5)}
    (hw : ∀ P ∈ S, P ≠ 1 → P.weight = 4) {v : Symp (Fin 5) F2} (hv : v ∈ S.hat)
    (h0 : v ≠ 0) : Symp.weight v = 4 := by
  obtain ⟨P, hP, rfl⟩ := hv
  refine hw P hP fun h => h0 ?_
  rw [h, GenPauli.toSymp_one]

/-- A vector of weight four that vanishes at the qubit `a` is nonzero at every other qubit. -/
private theorem mem_support_of_weight_eq_four {v : Symp (Fin 5) F2} (hv : Symp.weight v = 4)
    {a q : Fin 5} (ha : a ∉ Symp.support v) (hq : q ≠ a) : q ∈ Symp.support v := by
  by_contra hq'
  have hsub : Symp.support v ⊆ (Finset.univ.erase a).erase q := fun i hi =>
    Finset.mem_erase.2 ⟨fun h => hq' (h ▸ hi), Finset.mem_erase.2 ⟨fun h => ha (h ▸ hi),
      Finset.mem_univ _⟩⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hq, Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at this
  rw [Symp.weight] at hv
  omega

/-- Under the weight hypothesis, a class of `S` acting trivially on `a` is determined by its
letter at any other qubit. -/
private theorem letterOn_injective {S : StabCode (Fin 5)}
    (hw : ∀ P ∈ S, P ≠ 1 → P.weight = 4) {a q : Fin 5} (hq : q ≠ a) :
    Function.Injective (letterOn S a q) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro v hv
  by_contra h0
  have hv0 : (v : S.hat).val ≠ 0 := fun h => h0 (Subtype.ext (Subtype.ext h))
  have hw4 := weight_eq_four_of_mem_hat hw (v : S.hat).property hv0
  have hka := LinearMap.mem_ker.1 v.property
  have hkq := LinearMap.mem_ker.1 hv
  simp only [letterOn, letter, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
    LinearMap.prod_apply, Function.prod_apply, LinearMap.proj_apply, Prod.mk_eq_zero] at hka hkq
  have hs := mem_support_of_weight_eq_four hw4 (a := a) (q := q) (by
    rw [Symp.mem_support]; simp [hka]) hq
  rw [Symp.mem_support] at hs
  simp [hkq] at hs

/-- Under the rank and weight hypotheses, the classes of `S` acting trivially on a given qubit
form a plane. -/
private theorem finrank_kerAt {S : StabCode (Fin 5)} (hr : S.rank = 4)
    (hw : ∀ P ∈ S, P ≠ 1 → P.weight = 4) (a : Fin 5) : finrank F2 (kerAt S a) = 2 := by
  have h1 := LinearMap.finrank_range_add_finrank_ker ((letter a).comp S.hat.subtype)
  have h2 := Submodule.finrank_le (LinearMap.range ((letter a).comp S.hat.subtype))
  have h3 := LinearMap.finrank_le_finrank_of_injective (letterOn_injective hw
    ((show ∀ b : Fin 5, b + 1 ≠ b by decide) a))
  rw [StabCode.rank] at hr
  rw [Module.finrank_prod, Module.finrank_self] at h2 h3
  rw [hr] at h1
  change _ + finrank F2 (kerAt S a) = 4 at h1
  omega

/-- The letter of the class of a Pauli operator is the letter of the operator. -/
private theorem letter_toSymp (P : Pauli (Fin 5)) (q : Fin 5) :
    letter q P.toSymp = (P.x q, P.z q) :=
  rfl

/-- A Pauli operator acts trivially on the qubit `a` when both its exponents there vanish. -/
private theorem notMem_support_iff {P : Pauli (Fin 5)} {a : Fin 5} :
    a ∉ P.support ↔ P.x a = 0 ∧ P.z a = 0 := by
  simp [GenPauli.mem_support]

/-- Every letter at the qubit `q ≠ a` is shown by an element of `S` acting trivially on `a`. -/
private theorem exists_mem_letter {S : StabCode (Fin 5)} (hr : S.rank = 4)
    (hw : ∀ P ∈ S, P ≠ 1 → P.weight = 4) {a q : Fin 5} (hq : q ≠ a) (s t : F2) :
    ∃ R ∈ S, R.x a = 0 ∧ R.z a = 0 ∧ R.x q = s ∧ R.z q = t := by
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
    rw [finrank_kerAt hr hw, Module.finrank_prod, Module.finrank_self])).1
    (letterOn_injective hw hq)
  obtain ⟨v, hv⟩ := hsurj (s, t)
  obtain ⟨R, hR, hRv⟩ := (v : S.hat).property
  have hka := LinearMap.mem_ker.1 v.property
  change letter a (v : S.hat).val = 0 at hka
  change letter q (v : S.hat).val = (s, t) at hv
  rw [← hRv, letter_toSymp, Prod.mk_eq_zero] at hka
  rw [← hRv, letter_toSymp, Prod.mk.injEq] at hv
  exact ⟨R, hR, hka.1, hka.2, hv.1, hv.2⟩

/-- **Four elements act trivially on a given qubit.** In a stabilizer on five qubits with
sixteen elements, all of weight four except the identity, exactly four elements (the identity
and three others) have a given qubit outside their support. -/
theorem ncard_notMem_support (S : StabCode (Fin 5)) (hr : S.rank = 4)
    (hw : ∀ P ∈ S, P ≠ 1 → P.weight = 4) (a : Fin 5) :
    {P : Pauli (Fin 5) | P ∈ S ∧ a ∉ P.support}.ncard = 4 := by
  classical
  let e : {P : Pauli (Fin 5) | P ∈ S ∧ a ∉ P.support} ≃ kerAt S a :=
    Equiv.ofBijective
      (fun P => ⟨⟨P.val.toSymp, StabCode.toSymp_mem_hat P.property.1⟩, LinearMap.mem_ker.2 (by
        change letter a P.val.toSymp = 0
        rw [letter_toSymp, Prod.mk_eq_zero]
        exact notMem_support_iff.1 P.property.2)⟩)
      ⟨fun P Q h => Subtype.ext (S.eq_of_toSymp_eq P.property.1 Q.property.1
        (congrArg (fun v : kerAt S a => (v : S.hat).val) h)), fun v => by
        obtain ⟨R, hR, hRv⟩ := (v : S.hat).property
        have hka := LinearMap.mem_ker.1 v.property
        change letter a (v : S.hat).val = 0 at hka
        rw [← hRv, letter_toSymp, Prod.mk_eq_zero] at hka
        exact ⟨⟨R, hR, notMem_support_iff.2 hka⟩, Subtype.ext (Subtype.ext hRv)⟩⟩
  rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_eq_fintype_card,
    Module.card_eq_pow_finrank (K := F2), finrank_kerAt hr hw, ZMod.card]
  norm_num

/-- Two different elements of such a stabilizer that both act trivially on the qubit `a` act
differently on every other qubit. -/
theorem x_ne_or_z_ne_of_notMem_support (S : StabCode (Fin 5))
    (hw : ∀ P ∈ S, P ≠ 1 → P.weight = 4) {P P' : Pauli (Fin 5)} (hP : P ∈ S) (hP' : P' ∈ S)
    (hne : P ≠ P') {a : Fin 5} (ha : a ∉ P.support) (ha' : a ∉ P'.support) {q : Fin 5}
    (hq : q ≠ a) : P.x q ≠ P'.x q ∨ P.z q ≠ P'.z q := by
  have hR := mul_mem (inv_mem hP) hP'
  have h4 := hw _ hR fun h => hne (inv_mul_eq_one.1 h)
  rw [notMem_support_iff] at ha ha'
  have hs := mem_support_of_weight_eq_four h4 (a := a) (by
    change a ∉ (P⁻¹ * P').support
    rw [notMem_support_iff]
    simp [ha, ha']) hq
  change q ∈ (P⁻¹ * P').support at hs
  by_contra h
  push Not at h
  rw [GenPauli.mem_support] at hs
  simp [h.1, h.2, CharTwo.add_self_eq_zero] at hs

-- SKEL unit=g08.five_qubit_stab_unique size=L route=normalize to `XXXXI`, `ZZZZI`; twelve cases
/-- **A stabilizer on five qubits with sixteen elements, all of weight four except the
identity, is the stabilizer of the five-qubit code up to one-qubit Clifford operations.** No
permutation of the qubits is needed. -/
theorem lcEquiv_cyclic_of_weight (S : StabCode (Fin 5)) (hr : S.rank = 4)
    (hw : ∀ P ∈ S, P ≠ 1 → P.weight = 4) : StabCode.LCEquiv S cyclic := by
  sorry

/-- **Every `[[5, 1, 3]]` stabilizer is locally Clifford equivalent to the stabilizer of the
five-qubit code** (the stabilizer part of the uniqueness stated in Gottesman, Section 8.2.2,
p. 134): one-qubit Clifford operations suffice, without a permutation of the qubits. -/
theorem lcEquiv_cyclic (S : StabCode (Fin 5)) (hk : S.numLogical = 1) (hd : S.DistGE 3) :
    StabCode.LCEquiv S cyclic := by
  refine lcEquiv_cyclic_of_weight S ?_ fun P hP hP1 => weight_eq_four_of_mem S hk hd hP hP1
  have h := S.rank_add_numLogical
  rw [hk, Fintype.card_fin] at h
  omega

/-- Every `[[5, 1, 3]]` stabilizer is equivalent to the stabilizer of the five-qubit code, in
the sense of `StabCode.IsEquivalent`. -/
theorem isEquivalent_cyclic (S : StabCode (Fin 5)) (hk : S.numLogical = 1) (hd : S.DistGE 3) :
    S.IsEquivalent cyclic :=
  (lcEquiv_cyclic S hk hd).isEquivalent

/-- **The stabilizer of the five-qubit code is locally Clifford equivalent to each of its
relabellings**: every permutation of the five qubits is undone by one-qubit Clifford
operations. -/
theorem lcEquiv_reindex_cyclic (σ : Equiv.Perm (Fin 5)) :
    StabCode.LCEquiv (cyclic.reindex σ) cyclic := by
  have h := StabCode.isEquivalent_reindex σ cyclic
  exact lcEquiv_cyclic _ (h.numLogical_eq.trans numLogical_cyclic)
    ((h.distGE_iff 3).2 distGE_cyclic)

end FiveQubit513
