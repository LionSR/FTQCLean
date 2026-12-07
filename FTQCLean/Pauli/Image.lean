/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Pauli.Qubit
import Mathlib.Algebra.Module.ZMod
import Mathlib.GroupTheory.Subgroup.Centralizer

/-!
# Subgroups of the Pauli group and subspaces of the symplectic space

A subgroup of a Pauli group, taken up to phase, is the additive subgroup of the symplectic space
formed by the symplectic vectors of its elements; for qubits this is a subspace over `F2`.
Conversely a set of symplectic vectors closed under addition gives the subgroup of all elements
above it. Under this correspondence a subgroup of the qubit Pauli group is commutative exactly
when its subspace is isotropic, and the centralizer of a subgroup corresponds to the dual
subspace. Statements "up to phase" in later layers are made through these two maps.

Source: Gottesman, Section 3.4.3 (Definition 3.11, Definition 3.13 and the discussion after it,
pp. 56-57).

## Main definitions

* `GenPauli.toSympAddSubgroup`: the symplectic vectors of the elements of a subgroup.
* `GenPauli.ofSympAddSubgroup`: all elements whose symplectic vector lies in an additive
  subgroup.
* `Pauli.toSympSubmodule`, `Pauli.ofSympSubmodule`: the same for qubits, with subspaces over
  `F2`.

## Main statements

* `Pauli.commute_iff_isIsotropic`: a subgroup is commutative exactly when its subspace is
  isotropic.
* `Pauli.mem_centralizer_iff`: the centralizer corresponds to the dual subspace.
-/

namespace GenPauli

variable {ι K A : Type*} [Fintype ι] [CommRing K] [AddCommGroup A] {φ : K →+ A}

/-- The symplectic vectors of the elements of a subgroup of a Pauli group. -/
def toSympAddSubgroup (S : Subgroup (GenPauli ι φ)) : AddSubgroup (Symp ι K) where
  carrier := {v | ∃ P ∈ S, P.toSymp = v}
  add_mem' := by
    rintro _ _ ⟨P, hP, rfl⟩ ⟨Q, hQ, rfl⟩
    exact ⟨P * Q, S.mul_mem hP hQ, toSymp_mul P Q⟩
  zero_mem' := ⟨1, S.one_mem, toSymp_one⟩
  neg_mem' := by
    rintro _ ⟨P, hP, rfl⟩
    exact ⟨P⁻¹, S.inv_mem hP, toSymp_inv P⟩

theorem mem_toSympAddSubgroup {S : Subgroup (GenPauli ι φ)} {v : Symp ι K} :
    v ∈ toSympAddSubgroup S ↔ ∃ P ∈ S, P.toSymp = v :=
  Iff.rfl

theorem toSymp_mem_toSympAddSubgroup {S : Subgroup (GenPauli ι φ)} {P : GenPauli ι φ}
    (hP : P ∈ S) : P.toSymp ∈ toSympAddSubgroup S :=
  ⟨P, hP, rfl⟩

/-- The subgroup of all elements of a Pauli group whose symplectic vector lies in a given
additive subgroup. It contains all phases. -/
def ofSympAddSubgroup (V : AddSubgroup (Symp ι K)) : Subgroup (GenPauli ι φ) where
  carrier := {P | P.toSymp ∈ V}
  mul_mem' {P Q} hP hQ := by
    change (P * Q).toSymp ∈ V
    rw [toSymp_mul]
    exact V.add_mem hP hQ
  one_mem' := by
    change (1 : GenPauli ι φ).toSymp ∈ V
    rw [toSymp_one]
    exact V.zero_mem
  inv_mem' {P} hP := by
    change P⁻¹.toSymp ∈ V
    rw [toSymp_inv]
    exact V.neg_mem hP

theorem mem_ofSympAddSubgroup {V : AddSubgroup (Symp ι K)} {P : GenPauli ι φ} :
    P ∈ ofSympAddSubgroup V ↔ P.toSymp ∈ V :=
  Iff.rfl

theorem le_ofSympAddSubgroup_toSympAddSubgroup (S : Subgroup (GenPauli ι φ)) :
    S ≤ ofSympAddSubgroup (toSympAddSubgroup S) :=
  fun _ hP => toSymp_mem_toSympAddSubgroup hP

/-- Taking all elements above an additive subgroup and then their vectors gives the subgroup
back. -/
theorem toSympAddSubgroup_ofSympAddSubgroup (V : AddSubgroup (Symp ι K)) :
    toSympAddSubgroup (ofSympAddSubgroup V : Subgroup (GenPauli ι φ)) = V := by
  ext v
  constructor
  · rintro ⟨P, hP, rfl⟩
    exact hP
  · intro hv
    exact ⟨ofSymp v, by rwa [mem_ofSympAddSubgroup, toSymp_ofSymp], toSymp_ofSymp v⟩

/-- An element lies above the vectors of a subgroup exactly when it is a phase times an element
of the subgroup. -/
theorem mem_ofSympAddSubgroup_toSympAddSubgroup {S : Subgroup (GenPauli ι φ)}
    {P : GenPauli ι φ} :
    P ∈ ofSympAddSubgroup (toSympAddSubgroup S) ↔ ∃ a, ∃ Q ∈ S, P = scalar a * Q := by
  constructor
  · rintro ⟨Q, hQ, hQP⟩
    obtain ⟨a, ha⟩ := toSymp_eq_iff.1 hQP
    exact ⟨a, Q, hQ, ha⟩
  · rintro ⟨a, Q, hQ, rfl⟩
    exact ⟨Q, hQ, (toSymp_eq_iff.2 ⟨a, rfl⟩)⟩

end GenPauli

namespace Pauli

variable {ι : Type*} [Fintype ι]

/-- The subspace of the binary symplectic space formed by the vectors of the elements of a
subgroup of the Pauli group: the subgroup up to phase. -/
def toSympSubmodule (S : Subgroup (Pauli ι)) : Submodule F2 (Symp ι F2) :=
  AddSubgroup.toZModSubmodule 2 (GenPauli.toSympAddSubgroup S)

theorem mem_toSympSubmodule {S : Subgroup (Pauli ι)} {v : Symp ι F2} :
    v ∈ toSympSubmodule S ↔ ∃ P ∈ S, P.toSymp = v :=
  Iff.rfl

theorem toSymp_mem_toSympSubmodule {S : Subgroup (Pauli ι)} {P : Pauli ι} (hP : P ∈ S) :
    P.toSymp ∈ toSympSubmodule S :=
  ⟨P, hP, rfl⟩

/-- The subgroup of all Pauli operators whose vector lies in a subspace of the binary
symplectic space. -/
def ofSympSubmodule (V : Submodule F2 (Symp ι F2)) : Subgroup (Pauli ι) :=
  GenPauli.ofSympAddSubgroup V.toAddSubgroup

theorem mem_ofSympSubmodule {V : Submodule F2 (Symp ι F2)} {P : Pauli ι} :
    P ∈ ofSympSubmodule V ↔ P.toSymp ∈ V :=
  Iff.rfl

theorem toSympSubmodule_mono {S T : Subgroup (Pauli ι)} (h : S ≤ T) :
    toSympSubmodule S ≤ toSympSubmodule T := by
  rintro _ ⟨P, hP, rfl⟩
  exact ⟨P, h hP, rfl⟩

/-- The elements of a subgroup of the Pauli group commute with each other exactly when its
subspace is isotropic (Gottesman, Definition 3.13 and Proposition 3.14, pp. 56-57). -/
theorem commute_iff_isIsotropic {S : Subgroup (Pauli ι)} :
    (∀ P ∈ S, ∀ Q ∈ S, Commute P Q) ↔ Symp.IsIsotropic (toSympSubmodule S) := by
  rw [Symp.isIsotropic_iff]
  constructor
  · rintro h _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩
    exact commute_iff.1 (h P hP Q hQ)
  · intro h P hP Q hQ
    exact commute_iff.2 (h _ (toSymp_mem_toSympSubmodule hP) _ (toSymp_mem_toSympSubmodule hQ))

/-- A Pauli operator commutes with all elements of a subgroup exactly when its vector lies in
the dual of the subspace of the subgroup (Gottesman, Section 3.4.3, p. 57). -/
theorem mem_centralizer_iff {S : Subgroup (Pauli ι)} {P : Pauli ι} :
    P ∈ Subgroup.centralizer (S : Set (Pauli ι)) ↔
      P.toSymp ∈ Symp.dual (toSympSubmodule S) := by
  rw [Subgroup.mem_centralizer_iff, Symp.mem_dual]
  constructor
  · rintro h _ ⟨Q, hQ, rfl⟩
    exact commute_iff.1 (h Q hQ)
  · intro h Q hQ
    exact commute_iff.2 (h _ (toSymp_mem_toSympSubmodule hQ))

end Pauli
