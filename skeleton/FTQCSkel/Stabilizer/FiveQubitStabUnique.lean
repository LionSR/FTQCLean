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

-- SKEL unit=g08.five_qubit_stab_unique size=M route=five kernels of size 4, 8 or 16 cover 15
/-- **Four elements act trivially on a given qubit.** In a stabilizer on five qubits with
sixteen elements, all of weight four except the identity, exactly four elements (the identity
and three others) have a given qubit outside their support. -/
theorem ncard_notMem_support (S : StabCode (Fin 5)) (hr : S.rank = 4)
    (hw : ∀ P ∈ S, P ≠ 1 → P.weight = 4) (a : Fin 5) :
    {P : Pauli (Fin 5) | P ∈ S ∧ a ∉ P.support}.ncard = 4 := by
  sorry

-- SKEL unit=g08.five_qubit_stab_unique size=S route=`P⁻¹ * P'` has weight four and misses `a`
/-- Two different elements of such a stabilizer that both act trivially on the qubit `a` act
differently on every other qubit. -/
theorem x_ne_or_z_ne_of_notMem_support (S : StabCode (Fin 5))
    (hw : ∀ P ∈ S, P ≠ 1 → P.weight = 4) {P P' : Pauli (Fin 5)} (hP : P ∈ S) (hP' : P' ∈ S)
    (hne : P ≠ P') {a : Fin 5} (ha : a ∉ P.support) (ha' : a ∉ P'.support) {q : Fin 5}
    (hq : q ≠ a) : P.x q ≠ P'.x q ∨ P.z q ≠ P'.z q := by
  sorry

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
