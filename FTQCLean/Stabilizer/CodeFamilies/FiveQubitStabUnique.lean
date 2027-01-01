/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Small.CanonicalCodes
import FTQCLean.Quantum.Code.Enumerators.SmallPureCodes
import FTQCLean.Stabilizer.EquivalenceCodeSpace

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

/-- The contribution of one qubit with letter `(x, z)` to the weight: one unless the letter is
trivial. -/
private def nz (x z : F2) : ℕ := if x ≠ 0 ∨ z ≠ 0 then 1 else 0

/-- A trivial letter does not count. -/
@[simp] private theorem nz_zero_zero : nz 0 0 = 0 := rfl

/-- A letter with `x = 1` counts. -/
@[simp] private theorem nz_one_left (z : F2) : nz 1 z = 1 := by
  revert z; decide

/-- A letter with `z = 1` counts. -/
@[simp] private theorem nz_one_right (x : F2) : nz x 1 = 1 := by
  revert x; decide

/-- A nontrivial letter counts. -/
private theorem nz_eq_one {x z : F2} (h : x ≠ 0 ∨ z ≠ 0) : nz x z = 1 :=
  ite_eq_left_iff.2 fun h' => absurd h h'

/-- The weight of a Pauli operator on five qubits, qubit by qubit. -/
private theorem weight_eq_nz (R : Pauli (Fin 5)) :
    R.weight = nz (R.x 0) (R.z 0) + nz (R.x 1) (R.z 1) + nz (R.x 2) (R.z 2) +
      nz (R.x 3) (R.z 3) + nz (R.x 4) (R.z 4) := by
  rw [GenPauli.weight_def, Symp.weight_eq_sum, Fin.sum_univ_five]
  rfl

-- The decision procedure needs a larger instance for the quantifiers over six bits.
set_option synthInstance.maxSize 2048 in
/-- **Letters of the elements acting trivially on one qubit.** If the letters `(u_i, v_i)` at
three qubits are all nontrivial and the letters `X`, `Z`, `Y` each make exactly two of them
nontrivial when multiplied in, the three letters are `X`, `Y`, `Z` in some order. -/
private theorem letters_perm (u₁ v₁ u₂ v₂ u₃ v₃ : F2)
    (h₀ : nz u₁ v₁ + nz u₂ v₂ + nz u₃ v₃ = 3)
    (hX : nz (u₁ + 1) v₁ + nz (u₂ + 1) v₂ + nz (u₃ + 1) v₃ = 2)
    (hZ : nz u₁ (v₁ + 1) + nz u₂ (v₂ + 1) + nz u₃ (v₃ + 1) = 2)
    (hY : nz (u₁ + 1) (v₁ + 1) + nz (u₂ + 1) (v₂ + 1) + nz (u₃ + 1) (v₃ + 1) = 2) :
    (u₁, v₁, u₂, v₂, u₃, v₃) = (1, 0, 1, 1, 0, 1) ∨ (u₁, v₁, u₂, v₂, u₃, v₃) = (1, 0, 0, 1, 1, 1) ∨
      (u₁, v₁, u₂, v₂, u₃, v₃) = (1, 1, 1, 0, 0, 1) ∨
      (u₁, v₁, u₂, v₂, u₃, v₃) = (1, 1, 0, 1, 1, 0) ∨
      (u₁, v₁, u₂, v₂, u₃, v₃) = (0, 1, 1, 0, 1, 1) ∨
      (u₁, v₁, u₂, v₂, u₃, v₃) = (0, 1, 1, 1, 1, 0) := by
  revert u₁ v₁ u₂ v₂ u₃ v₃
  decide

/-- An element of a stabilizer with a nontrivial letter somewhere is not the identity. -/
private theorem ne_one_of_letter {R : Pauli (Fin 5)} {k : Fin 5} (h : R.x k ≠ 0 ∨ R.z k ≠ 0) :
    R ≠ 1 := by
  rintro rfl
  simp at h

/-- Under the weight hypothesis, an element of `S` other than the identity that acts trivially on
the qubit `a` acts nontrivially on every other qubit. -/
private theorem letter_ne_zero_of_mem {S : StabCode (Fin 5)}
    (hw : ∀ P ∈ S, P ≠ 1 → P.weight = 4) {R : Pauli (Fin 5)} (hR : R ∈ S) (hR1 : R ≠ 1)
    {a q : Fin 5} (ha : R.x a = 0 ∧ R.z a = 0) (hq : q ≠ a) : R.x q ≠ 0 ∨ R.z q ≠ 0 := by
  have h := mem_support_of_weight_eq_four (hw R hR hR1) (a := a) (q := q)
    (notMem_support_iff.2 ha) hq
  exact GenPauli.mem_support.1 h

/-- Two different nontrivial binary letters whose sum is nontrivial have symplectic product
one. -/
private theorem F2.det_eq_one_of_ne (x z x' z' : F2) (h : x ≠ 0 ∨ z ≠ 0) (h' : x' ≠ 0 ∨ z' ≠ 0)
    (h'' : x + x' ≠ 0 ∨ z + z' ≠ 0) : z' * x + x' * z = 1 := by
  revert x z x' z'
  decide

/-- An invertible binary block sends a nontrivial letter to a nontrivial letter. -/
private theorem F2.block_ne_zero_iff (a b c d x z : F2) (h : a * d + b * c = 1) :
    (a * x + b * z ≠ 0 ∨ c * x + d * z ≠ 0) ↔ (x ≠ 0 ∨ z ≠ 0) := by
  revert a b c d x z
  decide

/-- **Reduction to a table.** If invertible blocks `a, b, c, d` send, qubit by qubit, four
elements of `S` to the four generators of `FiveQubit513.cyclic` up to phase, then `S` is locally
Clifford equivalent to `FiveQubit513.cyclic`. -/
private theorem lcEquiv_cyclic_of_blocks {S : StabCode (Fin 5)} (hr : S.rank = 4)
    (a b c d : Fin 5 → F2) (hdet : ∀ k, a k * d k + b k * c k = 1)
    (R : Fin 4 → Pauli (Fin 5)) (hR : ∀ i, R i ∈ S)
    (hx : ∀ i k, a k * (R i).x k + b k * (R i).z k = (cyclicGenerators i).x k)
    (hz : ∀ i k, c k * (R i).x k + d k * (R i).z k = (cyclicGenerators i).z k) :
    StabCode.LCEquiv S cyclic := by
  classical
  obtain ⟨ψ, hψ, hψP⟩ := PauliAut.exists_localClifford_blocks a b c d hdet
  rw [StabCode.lcEquiv_iff_exists_hat]
  refine ⟨ψ, hψ, (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm⟩
  · rw [cyclic_isBasis.isGeneratedBy.hat_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨ψ (R i), StabCode.mem_mapAut.2 (by rw [PauliAut.inv_apply_apply]; exact hR i), ?_⟩
    refine Symp.ext_xz ?_ ?_ <;> funext k
    · rw [GenPauli.x_toSymp, GenPauli.x_toSymp, (hψP _ k).1, hx]
    · rw [GenPauli.z_toSymp, GenPauli.z_toSymp, (hψP _ k).2, hz]
  · rw [← StabCode.rank, ← StabCode.rank, rank_cyclic, StabCode.rank_mapAut, hr]

/-- The `x` part of `T` or `1`, chosen by a bit. -/
private theorem cond_x (e : Bool) (T : Pauli (Fin 5)) (k : Fin 5) :
    (cond e T 1).x k = cond e (T.x k) 0 := by
  cases e <;> rfl

/-- The `z` part of `T` or `1`, chosen by a bit. -/
private theorem cond_z (e : Bool) (T : Pauli (Fin 5)) (k : Fin 5) :
    (cond e T 1).z k = cond e (T.z k) 0 := by
  cases e <;> rfl

/-- **Reduction to a closed table.** The hypotheses of `lcEquiv_cyclic_of_blocks` for products
of four elements `A, B, P, Q` of `S`, the products being chosen by the bits `e i`, and the
blocks given by the quadruples `blk k`. -/
private theorem lcEquiv_cyclic_of_table {S : StabCode (Fin 5)} (hr : S.rank = 4)
    {A B P Q : Pauli (Fin 5)} (hA : A ∈ S) (hB : B ∈ S) (hP : P ∈ S) (hQ : Q ∈ S)
    (blk : Fin 5 → F2 × F2 × F2 × F2) (e : Fin 4 → Fin 4 → Bool)
    (h : (∀ k, (blk k).1 * (blk k).2.2.2 + (blk k).2.1 * (blk k).2.2.1 = 1) ∧ ∀ i k,
      (blk k).1 * (cond (e i 0) (A.x k) 0 + cond (e i 1) (B.x k) 0 + cond (e i 2) (P.x k) 0 +
          cond (e i 3) (Q.x k) 0) +
        (blk k).2.1 * (cond (e i 0) (A.z k) 0 + cond (e i 1) (B.z k) 0 +
          cond (e i 2) (P.z k) 0 + cond (e i 3) (Q.z k) 0) = (cyclicGenerators i).x k ∧
      (blk k).2.2.1 * (cond (e i 0) (A.x k) 0 + cond (e i 1) (B.x k) 0 +
          cond (e i 2) (P.x k) 0 + cond (e i 3) (Q.x k) 0) +
        (blk k).2.2.2 * (cond (e i 0) (A.z k) 0 + cond (e i 1) (B.z k) 0 +
          cond (e i 2) (P.z k) 0 + cond (e i 3) (Q.z k) 0) = (cyclicGenerators i).z k) :
    StabCode.LCEquiv S cyclic := by
  have hc : ∀ (b : Bool) {T : Pauli (Fin 5)}, T ∈ S → cond b T 1 ∈ S := by
    intro b T hT
    cases b
    · exact one_mem S
    · exact hT
  refine lcEquiv_cyclic_of_blocks hr (fun k => (blk k).1) (fun k => (blk k).2.1)
    (fun k => (blk k).2.2.1) (fun k => (blk k).2.2.2) h.1
    (fun i => cond (e i 0) A 1 * cond (e i 1) B 1 * cond (e i 2) P 1 * cond (e i 3) Q 1)
    (fun i => mul_mem (mul_mem (mul_mem (hc _ hA) (hc _ hB)) (hc _ hP)) (hc _ hQ))
    (fun i k => ?_) (fun i k => ?_)
  · simp only [GenPauli.mul_x, GenPauli.mul_z, Pi.add_apply, cond_x, cond_z]
    exact (h.2 i k).1
  · simp only [GenPauli.mul_x, GenPauli.mul_z, Pi.add_apply, cond_x, cond_z]
    exact (h.2 i k).2

/-- **The normal form.** A stabilizer satisfying the hypotheses and containing `XXXXI` and
`ZZZZI` up to phase is locally Clifford equivalent to `FiveQubit513.cyclic`. -/
private theorem lcEquiv_cyclic_of_normal {S : StabCode (Fin 5)} (hr : S.rank = 4)
    (hw : ∀ P ∈ S, P ≠ 1 → P.weight = 4) {A B : Pauli (Fin 5)} (hA : A ∈ S) (hB : B ∈ S)
    (hAx : A.x = ![1, 1, 1, 1, 0]) (hAz : A.z = 0) (hBx : B.x = 0)
    (hBz : B.z = ![1, 1, 1, 1, 0]) : StabCode.LCEquiv S cyclic := by
  have key : ∀ R ∈ S, R.x 0 = 0 → R.z 0 = 0 → (R.x 4 ≠ 0 ∨ R.z 4 ≠ 0) →
      (R.x 1, R.z 1, R.x 2, R.z 2, R.x 3, R.z 3) = (1, 0, 1, 1, 0, 1) ∨
      (R.x 1, R.z 1, R.x 2, R.z 2, R.x 3, R.z 3) = (1, 0, 0, 1, 1, 1) ∨
      (R.x 1, R.z 1, R.x 2, R.z 2, R.x 3, R.z 3) = (1, 1, 1, 0, 0, 1) ∨
      (R.x 1, R.z 1, R.x 2, R.z 2, R.x 3, R.z 3) = (1, 1, 0, 1, 1, 0) ∨
      (R.x 1, R.z 1, R.x 2, R.z 2, R.x 3, R.z 3) = (0, 1, 1, 0, 1, 1) ∨
      (R.x 1, R.z 1, R.x 2, R.z 2, R.x 3, R.z 3) = (0, 1, 1, 1, 1, 0) := by
    intro R hR h0x h0z h4
    have h4' := nz_eq_one h4
    have hwt : ∀ T ∈ S, T.x 4 = R.x 4 → T.z 4 = R.z 4 → T.weight = 4 := fun T hT hx hz =>
      hw T hT (ne_one_of_letter (k := 4) (by rwa [hx, hz]))
    have e₀ := hwt R hR rfl rfl
    have e₁ := hwt (R * A) (mul_mem hR hA) (by simp [hAx]) (by simp [hAz])
    have e₂ := hwt (R * B) (mul_mem hR hB) (by simp [hBx]) (by simp [hBz])
    have e₃ := hwt (R * A * B) (mul_mem (mul_mem hR hA) hB)
      (by simp only [GenPauli.mul_x, Pi.add_apply, hAx, hBx]; simp)
      (by simp only [GenPauli.mul_z, Pi.add_apply, hAz, hBz]; simp)
    simp only [weight_eq_nz, GenPauli.mul_x, GenPauli.mul_z, Pi.add_apply, hAx, hAz, hBx, hBz,
      h0x, h0z] at e₀ e₁ e₂ e₃
    refine letters_perm _ _ _ _ _ _ ?_ ?_ ?_ ?_ <;> simp [h4'] at e₀ e₁ e₂ e₃ <;> omega
  obtain ⟨P, hP, hP0x, hP0z, hP4x, hP4z⟩ :=
    exists_mem_letter hr hw (a := 0) (q := 4) (by decide) 0 1
  obtain ⟨Q, hQ, hQ0x, hQ0z, hQ4x, hQ4z⟩ :=
    exists_mem_letter hr hw (a := 0) (q := 4) (by decide) 1 0
  have hPQ : P ≠ Q := fun h => by
    rw [h, hQ4z] at hP4z
    exact absurd hP4z (by decide)
  have hd : ∀ q : Fin 5, q ≠ 0 → P.x q ≠ Q.x q ∨ P.z q ≠ Q.z q := fun q hq =>
    x_ne_or_z_ne_of_notMem_support S hw hP hQ hPQ (notMem_support_iff.2 ⟨hP0x, hP0z⟩)
      (notMem_support_iff.2 ⟨hQ0x, hQ0z⟩) hq
  have hd₁ := hd 1 (by decide)
  have hd₂ := hd 2 (by decide)
  have hd₃ := hd 3 (by decide)
  have hPx : P.x = ![0, P.x 1, P.x 2, P.x 3, 0] := by
    funext k; fin_cases k <;> simp [hP0x, hP4x]
  have hPz : P.z = ![0, P.z 1, P.z 2, P.z 3, 1] := by
    funext k; fin_cases k <;> simp [hP0z, hP4z]
  have hQx : Q.x = ![0, Q.x 1, Q.x 2, Q.x 3, 1] := by
    funext k; fin_cases k <;> simp [hQ0x, hQ4x]
  have hQz : Q.z = ![0, Q.z 1, Q.z 2, Q.z 3, 0] := by
    funext k; fin_cases k <;> simp [hQ0z, hQ4z]
  have kP := key P hP hP0x hP0z (Or.inr (by rw [hP4z]; decide))
  have kQ := key Q hQ hQ0x hQ0z (Or.inl (by rw [hQ4x]; decide))
  rcases kP with h | h | h | h | h | h <;> rcases kQ with h' | h' | h' | h' | h' | h' <;>
    simp only [Prod.mk.injEq] at h h' <;>
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := h <;> obtain ⟨h₁', h₂', h₃', h₄', h₅', h₆'⟩ := h' <;>
    rw [h₁, h₃, h₅] at hPx <;> rw [h₂, h₄, h₆] at hPz <;> rw [h₁', h₃', h₅'] at hQx <;>
    rw [h₂', h₄', h₆'] at hQz <;> rw [h₁, h₂, h₁', h₂'] at hd₁ <;>
    rw [h₃, h₄, h₃', h₄'] at hd₂ <;> rw [h₅, h₆, h₅', h₆'] at hd₃ <;>
    try (exfalso; revert hd₁ hd₂ hd₃; decide)
  · exact lcEquiv_cyclic_of_table hr hA hB hP hQ
      ![(0, 1, 1, 0), (1, 0, 1, 1), (1, 0, 1, 1), (0, 1, 1, 0), (1, 1, 0, 1)]
      ![![false, true, false, false], ![false, false, false, true],
        ![false, true, true, true], ![true, false, true, true]]
      (by rw [hAx, hAz, hBx, hBz, hPx, hPz, hQx, hQz]; decide)
  · exact lcEquiv_cyclic_of_table hr hA hB hP hQ
      ![(0, 1, 1, 0), (1, 0, 1, 1), (1, 0, 1, 1), (0, 1, 1, 0), (0, 1, 1, 1)]
      ![![false, true, false, false], ![false, false, true, true],
        ![false, true, false, true], ![true, false, false, true]]
      (by rw [hAx, hAz, hBx, hBz, hPx, hPz, hQx, hQz]; decide)
  · exact lcEquiv_cyclic_of_table hr hA hB hP hQ
      ![(0, 1, 1, 1), (1, 1, 1, 0), (1, 1, 1, 0), (0, 1, 1, 1), (0, 1, 1, 1)]
      ![![true, true, false, false], ![false, false, true, true],
        ![true, true, false, true], ![true, false, false, true]]
      (by rw [hAx, hAz, hBx, hBz, hPx, hPz, hQx, hQz]; decide)
  · exact lcEquiv_cyclic_of_table hr hA hB hP hQ
      ![(0, 1, 1, 1), (1, 1, 1, 0), (1, 1, 1, 0), (0, 1, 1, 1), (1, 1, 0, 1)]
      ![![true, true, false, false], ![false, false, false, true],
        ![true, true, true, true], ![true, false, true, true]]
      (by rw [hAx, hAz, hBx, hBz, hPx, hPz, hQx, hQz]; decide)
  · exact lcEquiv_cyclic_of_table hr hA hB hP hQ
      ![(0, 1, 1, 1), (1, 1, 1, 0), (1, 1, 1, 0), (0, 1, 1, 1), (1, 0, 1, 1)]
      ![![true, true, false, false], ![false, false, true, true],
        ![true, true, true, false], ![true, false, true, false]]
      (by rw [hAx, hAz, hBx, hBz, hPx, hPz, hQx, hQz]; decide)
  · exact lcEquiv_cyclic_of_table hr hA hB hP hQ
      ![(0, 1, 1, 1), (1, 1, 1, 0), (1, 1, 1, 0), (0, 1, 1, 1), (1, 0, 0, 1)]
      ![![true, true, false, false], ![false, false, false, true],
        ![true, true, true, false], ![true, false, true, false]]
      (by rw [hAx, hAz, hBx, hBz, hPx, hPz, hQx, hQz]; decide)
  · exact lcEquiv_cyclic_of_table hr hA hB hP hQ
      ![(0, 1, 1, 0), (1, 0, 1, 1), (1, 0, 1, 1), (0, 1, 1, 0), (1, 1, 1, 0)]
      ![![false, true, false, false], ![false, false, true, false],
        ![false, true, true, true], ![true, false, true, true]]
      (by rw [hAx, hAz, hBx, hBz, hPx, hPz, hQx, hQz]; decide)
  · exact lcEquiv_cyclic_of_table hr hA hB hP hQ
      ![(0, 1, 1, 0), (1, 0, 1, 1), (1, 0, 1, 1), (0, 1, 1, 0), (0, 1, 1, 0)]
      ![![false, true, false, false], ![false, false, true, false],
        ![false, true, false, true], ![true, false, false, true]]
      (by rw [hAx, hAz, hBx, hBz, hPx, hPz, hQx, hQz]; decide)
  · exact lcEquiv_cyclic_of_table hr hA hB hP hQ
      ![(0, 1, 1, 0), (1, 0, 1, 1), (1, 0, 1, 1), (0, 1, 1, 0), (1, 0, 1, 1)]
      ![![false, true, false, false], ![false, false, true, true],
        ![false, true, true, false], ![true, false, true, false]]
      (by rw [hAx, hAz, hBx, hBz, hPx, hPz, hQx, hQz]; decide)
  · exact lcEquiv_cyclic_of_table hr hA hB hP hQ
      ![(0, 1, 1, 0), (1, 0, 1, 1), (1, 0, 1, 1), (0, 1, 1, 0), (1, 0, 0, 1)]
      ![![false, true, false, false], ![false, false, false, true],
        ![false, true, true, false], ![true, false, true, false]]
      (by rw [hAx, hAz, hBx, hBz, hPx, hPz, hQx, hQz]; decide)
  · exact lcEquiv_cyclic_of_table hr hA hB hP hQ
      ![(0, 1, 1, 1), (1, 1, 1, 0), (1, 1, 1, 0), (0, 1, 1, 1), (1, 1, 1, 0)]
      ![![true, true, false, false], ![false, false, true, false],
        ![true, true, true, true], ![true, false, true, true]]
      (by rw [hAx, hAz, hBx, hBz, hPx, hPz, hQx, hQz]; decide)
  · exact lcEquiv_cyclic_of_table hr hA hB hP hQ
      ![(0, 1, 1, 1), (1, 1, 1, 0), (1, 1, 1, 0), (0, 1, 1, 1), (0, 1, 1, 0)]
      ![![true, true, false, false], ![false, false, true, false],
        ![true, true, false, true], ![true, false, false, true]]
      (by rw [hAx, hAz, hBx, hBz, hPx, hPz, hQx, hQz]; decide)

/-- **A stabilizer on five qubits with sixteen elements, all of weight four except the
identity, is the stabilizer of the five-qubit code up to one-qubit Clifford operations.** No
permutation of the qubits is needed. -/
theorem lcEquiv_cyclic_of_weight (S : StabCode (Fin 5)) (hr : S.rank = 4)
    (hw : ∀ P ∈ S, P ≠ 1 → P.weight = 4) : StabCode.LCEquiv S cyclic := by
  classical
  obtain ⟨A₀, hA₀, hA4x, hA4z, hA0x, -⟩ :=
    exists_mem_letter hr hw (a := 4) (q := 0) (by decide) 1 0
  obtain ⟨B₀, hB₀, hB4x, hB4z, hB0x, hB0z⟩ :=
    exists_mem_letter hr hw (a := 4) (q := 0) (by decide) 0 1
  have hdet₀ : ∀ k, k ≠ 4 → B₀.z k * A₀.x k + B₀.x k * A₀.z k = 1 := by
    intro k hk
    refine F2.det_eq_one_of_ne _ _ _ _
      (letter_ne_zero_of_mem hw hA₀ (ne_one_of_letter (k := 0) (Or.inl (by rw [hA0x]; decide)))
        ⟨hA4x, hA4z⟩ hk)
      (letter_ne_zero_of_mem hw hB₀ (ne_one_of_letter (k := 0) (Or.inr (by rw [hB0z]; decide)))
        ⟨hB4x, hB4z⟩ hk) ?_
    have h := letter_ne_zero_of_mem hw (mul_mem hA₀ hB₀) (ne_one_of_letter (k := 0)
      (Or.inl (by simp [hA0x, hB0x]))) ⟨by simp [hA4x, hB4x], by simp [hA4z, hB4z]⟩ hk
    simpa using h
  have hself : ∀ u v : F2, u * v + v * u = 0 := by decide
  let a : Fin 5 → F2 := fun k => if k = 4 then 1 else B₀.z k
  let b : Fin 5 → F2 := fun k => if k = 4 then 0 else B₀.x k
  let c : Fin 5 → F2 := fun k => if k = 4 then 0 else A₀.z k
  let d : Fin 5 → F2 := fun k => if k = 4 then 1 else A₀.x k
  have hdet : ∀ k, a k * d k + b k * c k = 1 := by
    intro k
    by_cases hk : k = 4
    · simp [a, b, c, d, hk]
    · simp only [a, b, c, d, hk, ↓reduceIte]
      exact hdet₀ k hk
  obtain ⟨ψ, hψ, hψP⟩ := PauliAut.exists_localClifford_blocks a b c d hdet
  have hwψ : ∀ R, (ψ R).weight = R.weight := by
    intro R
    rw [GenPauli.weight_eq_card_support, GenPauli.weight_eq_card_support]
    congr 1
    ext k
    rw [GenPauli.mem_support, GenPauli.mem_support, (hψP R k).1, (hψP R k).2]
    exact F2.block_ne_zero_iff _ _ _ _ _ _ (hdet k)
  refine StabCode.LCEquiv.trans ⟨ψ, hψ, rfl⟩
    (lcEquiv_cyclic_of_normal (A := ψ A₀) (B := ψ B₀) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · rw [StabCode.rank_mapAut, hr]
  · intro R hR hR1
    rw [StabCode.mem_mapAut] at hR
    rw [← PauliAut.apply_inv_apply ψ R, hwψ]
    exact hw _ hR fun h => hR1 (by rw [← PauliAut.apply_inv_apply ψ R, h, map_one])
  · exact StabCode.mem_mapAut.2 (by rw [PauliAut.inv_apply_apply]; exact hA₀)
  · exact StabCode.mem_mapAut.2 (by rw [PauliAut.inv_apply_apply]; exact hB₀)
  · funext k
    rw [(hψP A₀ k).1]
    fin_cases k <;> simp [a, b, hdet₀, hA4x, hA4z]
  · funext k
    rw [(hψP A₀ k).2]
    fin_cases k <;> simp [c, d, hself, hA4x, hA4z]
  · funext k
    rw [(hψP B₀ k).1]
    fin_cases k <;> simp [a, b, hself, hB4x, hB4z]
  · funext k
    rw [(hψP B₀ k).2]
    have hdet₀' : ∀ k, k ≠ 4 → A₀.z k * B₀.x k + A₀.x k * B₀.z k = 1 := fun k hk => by
      rw [← hdet₀ k hk]
      ring
    fin_cases k <;> simp [c, d, hdet₀', hB4x, hB4z]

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
