/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Group.Subgroup.Defs
import FTQCLean.Pauli.Basic

/-!
# Stabilizers

A stabilizer on the qubits `ι` is a subgroup `S` of the Pauli group that does not contain `-1`.
Such a subgroup is Abelian, so this is the same data as an Abelian subgroup with `-1 ∉ S`. The
book speaks of "the stabilizer code `S`", naming the code by its stabilizer; the structure here is
that group, and the code space `T(S)` is defined from it in the modules on the Hilbert space.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 7 May
2024), Section 3.2, Definition 3.4, p. 46.

## Main definitions

* `StabCode ι`: a subgroup of the Pauli group on `ι` not containing `-1`
  (Gottesman, Definition 3.4).

## Main statements

* `StabCode.commute`: any two elements of a stabilizer commute.
* `StabCode.scalar_mem_iff`: the only phase in a stabilizer is `1`.
-/

/-- A stabilizer on the qubits `ι`: a subgroup of the Pauli group that does not contain `-1`
(Gottesman, Definition 3.4, p. 46). The book asks in addition that the group be Abelian, which
follows from `-1 ∉ S`; see `StabCode.commute`. -/
structure StabCode (ι : Type*) [Fintype ι] where
  /-- The stabilizer, as a subgroup of the Pauli group. -/
  toSubgroup : Subgroup (Pauli ι)
  /-- The stabilizer does not contain `-1`. -/
  neg_one_notMem' : (-1 : Pauli ι) ∉ toSubgroup

namespace StabCode

variable {ι : Type*} [Fintype ι]

instance : SetLike (StabCode ι) (Pauli ι) where
  coe S := S.toSubgroup
  coe_injective S T h := by
    cases S; cases T; congr; exact SetLike.coe_injective h

instance : SubgroupClass (StabCode ι) (Pauli ι) where
  mul_mem {S} _ _ ha hb := S.toSubgroup.mul_mem ha hb
  one_mem S := S.toSubgroup.one_mem
  inv_mem {S} _ ha := S.toSubgroup.inv_mem ha

@[simp] theorem mem_toSubgroup {S : StabCode ι} {P : Pauli ι} : P ∈ S.toSubgroup ↔ P ∈ S :=
  Iff.rfl

@[ext] theorem ext {S T : StabCode ι} (h : ∀ P, P ∈ S ↔ P ∈ T) : S = T :=
  SetLike.ext h

/-- A stabilizer does not contain `-1`. -/
theorem neg_one_notMem (S : StabCode ι) : (-1 : Pauli ι) ∉ S :=
  S.neg_one_notMem'

/-- Any two elements of a stabilizer commute: if they anticommuted, their commutator `-1` would
lie in the stabilizer. This is the Abelian condition of Gottesman, Definition 3.4. -/
theorem commute (S : StabCode ι) {P Q : Pauli ι} (hP : P ∈ S) (hQ : Q ∈ S) : Commute P Q := by
  rcases Pauli.commute_or_mul_eq_neg_mul P Q with h | h
  · exact h
  · exfalso
    apply S.neg_one_notMem
    have h1 : (-1 : Pauli ι) = P * Q * (Q * P)⁻¹ := by
      rw [h, neg_mul, mul_inv_cancel]
    rw [h1]
    exact mul_mem (mul_mem hP hQ) (inv_mem (mul_mem hQ hP))

/-- The Abelian subgroup with `-1 ∉ S` of Gottesman, Definition 3.4, as a stabilizer. The
commutativity hypothesis of the book is not needed and is not asked for. -/
def ofSubgroup (S : Subgroup (Pauli ι)) (h : (-1 : Pauli ι) ∉ S) : StabCode ι :=
  ⟨S, h⟩

@[simp] theorem mem_ofSubgroup {S : Subgroup (Pauli ι)} {h : (-1 : Pauli ι) ∉ S} {P : Pauli ι} :
    P ∈ ofSubgroup S h ↔ P ∈ S :=
  Iff.rfl

/-- The negative of an element of a stabilizer is not in the stabilizer. -/
theorem neg_notMem (S : StabCode ι) {P : Pauli ι} (hP : P ∈ S) : -P ∉ S := by
  intro h
  apply S.neg_one_notMem
  have h1 : (-1 : Pauli ι) = -P * P⁻¹ := by
    rw [neg_mul, mul_inv_cancel]
  rw [h1]
  exact mul_mem h (inv_mem hP)

/-- The only phase contained in a stabilizer is `1`: the phases `±i` square to `-1`. -/
theorem scalar_mem_iff (S : StabCode ι) {k : ZMod 4} : Pauli.scalar k ∈ S ↔ k = 0 := by
  constructor
  · intro h
    by_contra hk
    apply S.neg_one_notMem
    have h2 : (Pauli.scalar (k + k) : Pauli ι) ∈ S := by
      rw [Pauli.scalar_add]; exact mul_mem h h
    have hk' : ∀ l : ZMod 4, l ≠ 0 → l = 1 ∨ l = 2 ∨ l = 3 := by decide
    have h1 : (1 + 1 : ZMod 4) = 2 := by decide
    have h3 : (3 + 3 : ZMod 4) = 2 := by decide
    rw [Pauli.neg_one_eq_scalar]
    rcases hk' k hk with rfl | rfl | rfl
    · rw [← h1]; exact h2
    · exact h
    · rw [← h3]; exact h2
  · rintro rfl
    rw [Pauli.scalar_zero]; exact one_mem S

end StabCode
