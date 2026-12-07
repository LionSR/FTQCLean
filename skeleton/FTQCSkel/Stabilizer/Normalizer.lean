/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.Stabilizer.Basic

/-!
# The normalizer of a stabilizer

The normalizer `N(S)` of a stabilizer `S` is the group of Pauli operators that commute with
every element of `S`. It contains all phases and `S` itself. In the symplectic space it is the
dual of the isotropic subspace `S.hat`, which gives its dimension and its number of elements.
Two stabilizers have the same classes exactly when one is the conjugate of the other by a
Pauli operator, and the conjugating operator is unique up to `N(S)`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 7 May
2024), Section 3.3 (Definition 3.7, eqs. (3.15)-(3.16)), Section 3.4 (Propositions 3.8 and
3.9) and Section 3.5, pp. 49-57.

## Main definitions

* `StabCode.normalizer`: the Pauli operators commuting with every element of `S`
  (Definition 3.7).

## Main statements

* `StabCode.normalizer_eq_normalizer`: it is the normalizer of `S` in the sense of group theory.
* `StabCode.mem_normalizer_iff_toSymp`: `N(S)` is the symplectic dual of `S.hat`.
* `StabCode.card_normalizer`: `N(S)` has `4 * 2 ^ (n + k)` elements (Proposition 3.9).
* `StabCode.conj_eq_self_iff`, `StabCode.conj_eq_conj_iff`: the conjugates of `S` by Pauli
  operators are indexed by the cosets of `N(S)`.
* `StabCode.hat_eq_iff_exists_conj`: stabilizers with the same classes are conjugate.
* `StabCode.numLogical_eq_zero_iff`: `k = 0` exactly when `N(S)` is `S` up to phases.
-/

open Module

namespace StabCode

variable {ι : Type*} [Fintype ι]

/-- The normalizer `N(S)` of a stabilizer: the Pauli operators that commute with every element
of `S` (Gottesman, Definition 3.7, p. 49). It contains all the phases.

**Book ambiguity:** the book defines `N(S)` as the set of operators commuting with `S` and calls
it the normalizer; this is the centralizer, and the two agree for stabilizers, see
`normalizer_eq_normalizer`. -/
def normalizer (S : StabCode ι) : Subgroup (Pauli ι) :=
  Subgroup.centralizer (S : Set (Pauli ι))

theorem mem_normalizer {S : StabCode ι} {P : Pauli ι} :
    P ∈ S.normalizer ↔ ∀ Q ∈ S, Commute Q P :=
  Iff.rfl

/-- `N(S)` is the symplectic dual of the classes of `S` (Gottesman, Section 3.5, p. 57). -/
theorem mem_normalizer_iff_toSymp {S : StabCode ι} {P : Pauli ι} :
    P ∈ S.normalizer ↔ P.toSymp ∈ Symp.dual S.hat :=
  Pauli.mem_centralizer_iff

/-- Membership in the normalizer depends only on the class of the operator. -/
theorem mem_normalizer_congr {S : StabCode ι} {P Q : Pauli ι} (h : P.toSymp = Q.toSymp) :
    P ∈ S.normalizer ↔ Q ∈ S.normalizer := by
  rw [mem_normalizer_iff_toSymp, mem_normalizer_iff_toSymp, h]

/-- A stabilizer is contained in its normalizer. -/
theorem le_normalizer (S : StabCode ι) : S.toSubgroup ≤ S.normalizer :=
  fun _ hP _ hQ => S.commute hQ hP

theorem mem_normalizer_of_mem {S : StabCode ι} {P : Pauli ι} (hP : P ∈ S) : P ∈ S.normalizer :=
  S.le_normalizer hP

/-- The phases lie in the normalizer. -/
theorem scalar_mem_normalizer (S : StabCode ι) (a : ZMod 4) :
    (GenPauli.scalar a : Pauli ι) ∈ S.normalizer :=
  fun Q _ => (GenPauli.scalar_commute a Q).symm

/-- An operator whose class lies in `S.hat` is in the normalizer. -/
theorem mem_normalizer_of_toSymp_mem_hat {S : StabCode ι} {P : Pauli ι} (h : P.toSymp ∈ S.hat) :
    P ∈ S.normalizer :=
  mem_normalizer_iff_toSymp.2 (S.hat_le_dual h)

/-- The classes of the normalizer form the symplectic dual of `S.hat`. -/
theorem toSympSubmodule_normalizer (S : StabCode ι) :
    Pauli.toSympSubmodule S.normalizer = Symp.dual S.hat := by
  ext v
  rw [Pauli.mem_toSympSubmodule]
  constructor
  · rintro ⟨P, hP, rfl⟩
    exact mem_normalizer_iff_toSymp.1 hP
  · intro h
    refine ⟨GenPauli.ofSymp v, mem_normalizer_iff_toSymp.2 ?_, GenPauli.toSymp_ofSymp v⟩
    rwa [GenPauli.toSymp_ofSymp]

-- SKEL unit=stab.normalizer size=S route=`Subgroup.centralizer_le_normalizer` one way; if `P`
--   normalizes `S` and `Q ∈ S` then `P * Q * P⁻¹` is `Q` or `-Q`, and `-Q ∉ S` (`neg_notMem`)
/-- The group of Pauli operators commuting with a stabilizer is its normalizer in the sense of
group theory (Gottesman, Definition 3.7 and the remark after it, p. 49). -/
theorem normalizer_eq_normalizer (S : StabCode ι) :
    S.normalizer = Subgroup.normalizer (S : Set (Pauli ι)) := by
  sorry

/-- The dimension of the dual of `S.hat` is `n + k`. -/
theorem finrank_dual_hat (S : StabCode ι) :
    finrank F2 (Symp.dual S.hat) = Fintype.card ι + S.numLogical := by
  have h1 := Symp.finrank_add_finrank_dual S.hat
  have h2 := S.rank_add_numLogical
  rw [rank] at h2
  omega

-- SKEL unit=stab.normalizer size=M route=`P ↦ (P.toSymp, P.phase)` is a bijection from
--   `N(S)` to `Symp.dual S.hat × ZMod 4` (`mem_normalizer_iff_toSymp`); `finrank_dual_hat`
--   and `Module.card_eq_pow_finrank`
/-- The normalizer of a stabilizer on `n` qubits with `k` encoded qubits has `4 * 2 ^ (n + k)`
elements (Gottesman, Proposition 3.9, p. 53). -/
theorem card_normalizer (S : StabCode ι) :
    Nat.card S.normalizer = 4 * 2 ^ (Fintype.card ι + S.numLogical) := by
  sorry

-- SKEL unit=stab.normalizer size=S route=`finrank_dual_hat`, `hat_le_dual` and
--   `Submodule.eq_of_le_of_finrank_eq`
/-- A stabilizer encodes no qubit exactly when its normalizer consists of its elements up to
phases, that is, when its classes form a self-dual subspace (Gottesman, Definition 3.13, p. 57). -/
theorem numLogical_eq_zero_iff (S : StabCode ι) :
    S.numLogical = 0 ↔ Symp.dual S.hat = S.hat := by
  sorry

/-! ### Conjugates of a stabilizer -/

-- SKEL unit=stab.normalizer size=S route=`mem_conj_iff`: if `E` commutes with `S` both
--   stabilizers have the same elements; conversely `P ∈ S = S.conj E` and `-P ∉ S` force
--   `Commute E P`
/-- Conjugation by `E` fixes a stabilizer exactly when `E` is in its normalizer
(Gottesman, eqs. (3.15)-(3.16), p. 49). -/
theorem conj_eq_self_iff {S : StabCode ι} {E : Pauli ι} : S.conj E = S ↔ E ∈ S.normalizer := by
  sorry

-- SKEL unit=stab.normalizer size=S route=`mem_conj`: both sides say `F⁻¹ * (E * Q * E⁻¹) * F`
--   runs over `S` when `Q` does
/-- Conjugating twice is conjugating by the product (Gottesman, eqs. (3.15)-(3.16), p. 49). -/
theorem conj_conj (E F : Pauli ι) (S : StabCode ι) : (S.conj E).conj F = S.conj (F * E) := by
  sorry

@[simp] theorem conj_one (S : StabCode ι) : S.conj 1 = S :=
  conj_eq_self_iff.2 (one_mem _)

-- SKEL unit=stab.normalizer size=S route=apply `conj E⁻¹` to both sides and use `conj_conj`,
--   `conj_one`, `conj_eq_self_iff`
/-- Two Pauli operators conjugate a stabilizer to the same stabilizer exactly when they differ
by an element of the normalizer
(Gottesman, Proposition 3.8, p. 52, in terms of the conjugated stabilizers). -/
theorem conj_eq_conj_iff {S : StabCode ι} {E F : Pauli ι} :
    S.conj E = S.conj F ↔ E⁻¹ * F ∈ S.normalizer := by
  sorry

/-- A conjugate of a stabilizer has the same normalizer. -/
theorem normalizer_conj (E : Pauli ι) (S : StabCode ι) :
    (S.conj E).normalizer = S.normalizer := by
  ext P
  rw [mem_normalizer_iff_toSymp, mem_normalizer_iff_toSymp, hat_conj]

-- SKEL unit=stab.normalizer size=M route=for `v ∈ S.hat` let `P v ∈ S` and `Q v ∈ T` be the
--   elements of class `v`; `Q v = P v` or `-P v` (`mem_or_neg_mem_of_isHermitian`), which
--   defines an additive `χ : S.hat → F2`; extend `χ` to a linear form on the whole space and
--   represent it as `Symp.form e ·` by `Symp.form_nondegenerate`; take `E = ofSymp e` and
--   compare with `mem_conj_iff`
/-- Two stabilizers with the same classes differ by the signs of their elements, and every
such change of signs is the conjugation by a Pauli operator (Gottesman, Section 3.4.1, the
discussion of error syndromes, p. 52). -/
theorem exists_conj_eq_of_hat_eq {S T : StabCode ι} (h : S.hat = T.hat) :
    ∃ E : Pauli ι, T = S.conj E := by
  sorry

/-- Two stabilizers have the same classes exactly when they are conjugate by a Pauli
operator. -/
theorem hat_eq_iff_exists_conj {S T : StabCode ι} : S.hat = T.hat ↔ ∃ E : Pauli ι, T = S.conj E :=
  ⟨exists_conj_eq_of_hat_eq, by rintro ⟨E, rfl⟩; exact (hat_conj E S).symm⟩

end StabCode
