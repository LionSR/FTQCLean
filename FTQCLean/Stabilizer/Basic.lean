/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Pauli.Hermitian
import FTQCLean.Pauli.Image
import FTQCLean.Pauli.Tensor
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Stabilizers

A stabilizer on the qubits `ι` is a subgroup `S` of the Pauli group that does not contain `-1`.
Such a subgroup is Abelian, all its elements are Hermitian, and the map to the symplectic space
`Symp ι F2` is injective on it. Its image `S.hat` is an isotropic subspace; the number `r` of
independent generators is the dimension `S.rank` of that subspace, and the number of encoded
qubits is `S.numLogical`, with `S.rank + S.numLogical` equal to the number of qubits.

The book names a code by its stabilizer; the structure here is that group. Everything in this
file is combinatorial: no complex number occurs. The code space is defined in
`FTQCLean.Stabilizer.Hilbert.CodeSpace`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 7 May
2024), Section 3.3, Definition 3.4 and equation (3.8), pp. 46-48.

## Main definitions

* `StabCode ι`: a subgroup of the Pauli group on `ι` not containing `-1` (Definition 3.4).
* `StabCode.hat`: the subspace of the symplectic space of the classes of its elements.
* `StabCode.rank`, `StabCode.numLogical`: the numbers `r` and `k = n - r`.
* `StabCode.map`: the image of a stabilizer under a homomorphism of Pauli groups preserving
  `-1`; `StabCode.conj` (conjugation by a Pauli, which only changes signs) and
  `StabCode.reindex` (relabelling of the qubits) are special cases.

## Main statements

* `StabCode.commute`, `StabCode.isHermitian`: a stabilizer is Abelian with Hermitian elements.
* `Pauli.neg_one_notMem_iff`: a subgroup avoids `-1` exactly when the identity is its only phase.
* `StabCode.isIsotropic_hat`: the classes of a stabilizer form an isotropic subspace.
* `StabCode.card_eq`: a stabilizer has `2 ^ r` elements (equation (3.8)).
* `StabCode.mem_conj_iff`: conjugation by `E` flips the sign of the elements anticommuting
  with `E`; `StabCode.hat_conj`: it does not change the classes.
-/

open Module

/-- A stabilizer on the qubits `ι`: a subgroup of the Pauli group that does not contain `-1`
(Gottesman, Definition 3.4, p. 46). The book asks in addition that the group be Abelian, which
follows from `-1 ∉ S`; see `StabCode.commute`.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/qubit_stabilizer> -/
structure StabCode (ι : Type*) [Fintype ι] where
  /-- The stabilizer, as a subgroup of the Pauli group. -/
  toSubgroup : Subgroup (Pauli ι)
  /-- The stabilizer does not contain `-1`. -/
  neg_one_notMem' : (-1 : Pauli ι) ∉ toSubgroup

namespace Pauli

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A subgroup of the Pauli group avoids `-1` exactly when its only phase is the identity. -/
theorem neg_one_notMem_iff {S : Subgroup (Pauli ι)} :
    (-1 : Pauli ι) ∉ S ↔ ∀ P ∈ S, P.toSymp = 0 → P = 1 := by
  constructor
  · intro h P hP h0
    rw [GenPauli.toSymp_eq_zero_iff] at h0
    have h2 : (GenPauli.scalar (P.phase + P.phase) : Pauli ι) ∈ S := by
      rw [GenPauli.scalar_add, ← h0]; exact mul_mem hP hP
    have key : ∀ k : ZMod 4, k = 0 ∨ k + k = 2 ∨ k = 2 := by decide
    rcases key P.phase with h1 | h1 | h1
    · rw [h0, h1, GenPauli.scalar_zero]
    · rw [h1, ← GenPauli.neg_one_eq_scalar] at h2; exact absurd h2 h
    · rw [h0, h1, ← GenPauli.neg_one_eq_scalar] at hP; exact absurd hP h
  · intro h hmem
    refine GenPauli.neg_one_ne_one (h _ hmem ?_)
    rw [GenPauli.toSymp_neg, GenPauli.toSymp_one]

/-- A homomorphism between Pauli groups that sends `-1` to `-1` is injective: every nontrivial
normal subgroup of a Pauli group contains `-1` (Gottesman, Definition 3.4, p. 46). -/
theorem injective_of_map_neg_one (f : Pauli ι →* Pauli κ) (hf : f (-1) = -1) :
    Function.Injective f := by
  have hker : (-1 : Pauli ι) ∉ f.ker := by
    rw [MonoidHom.mem_ker, hf]; exact GenPauli.neg_one_ne_one
  have h0 : ∀ P ∈ f.ker, P.toSymp = 0 := by
    intro P hP
    by_cases hc : ∀ Q : Pauli ι, Commute P Q
    · have hcen : P ∈ Subgroup.center (Pauli ι) :=
        Subgroup.mem_center_iff.2 fun Q => (hc Q).symm
      rw [center_eq] at hcen
      obtain ⟨a, rfl⟩ := hcen
      exact GenPauli.toSymp_scalar _
    · push Not at hc
      obtain ⟨Q, hQ⟩ := hc
      have hPQ := (commute_or_mul_eq_neg_mul P Q).resolve_left hQ
      have h1 : (-1 : Pauli ι) = P * Q * (Q * P)⁻¹ := by
        rw [hPQ, neg_mul, mul_inv_cancel]
      exfalso
      apply hker
      rw [h1, MonoidHom.mem_ker, map_mul, map_inv, map_mul, map_mul, MonoidHom.mem_ker.1 hP,
        one_mul, mul_one, mul_inv_cancel]
  exact (injective_iff_map_eq_one f).2 fun P hP =>
    neg_one_notMem_iff.1 hker P hP (h0 P hP)

end Pauli

namespace StabCode

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

instance : SetLike (StabCode ι) (Pauli ι) where
  coe S := S.toSubgroup
  coe_injective S T h := by
    cases S; cases T; congr; exact SetLike.coe_injective h

instance : SubgroupClass (StabCode ι) (Pauli ι) where
  mul_mem {S} _ _ ha hb := S.toSubgroup.mul_mem ha hb
  one_mem S := S.toSubgroup.one_mem
  inv_mem {S} _ ha := S.toSubgroup.inv_mem ha

instance : PartialOrder (StabCode ι) := .ofSetLike (StabCode ι)

@[simp] theorem mem_toSubgroup {S : StabCode ι} {P : Pauli ι} : P ∈ S.toSubgroup ↔ P ∈ S :=
  Iff.rfl

@[simp] theorem coe_toSubgroup (S : StabCode ι) : (S.toSubgroup : Set (Pauli ι)) = S := rfl

@[ext] theorem ext {S T : StabCode ι} (h : ∀ P, P ∈ S ↔ P ∈ T) : S = T :=
  SetLike.ext h

theorem toSubgroup_injective :
    Function.Injective (toSubgroup : StabCode ι → Subgroup (Pauli ι)) := fun _ _ h =>
  SetLike.coe_injective (congrArg (fun H : Subgroup (Pauli ι) => (H : Set (Pauli ι))) h)

/-- A stabilizer does not contain `-1`. -/
theorem neg_one_notMem (S : StabCode ι) : (-1 : Pauli ι) ∉ S :=
  S.neg_one_notMem'

/-- The stabilizer with a given underlying subgroup avoiding `-1` (Gottesman, Definition 3.4,
p. 46). The commutativity hypothesis of the book is not needed and is not asked for. -/
def ofSubgroup (S : Subgroup (Pauli ι)) (h : (-1 : Pauli ι) ∉ S) : StabCode ι :=
  ⟨S, h⟩

@[simp] theorem mem_ofSubgroup {S : Subgroup (Pauli ι)} {h : (-1 : Pauli ι) ∉ S} {P : Pauli ι} :
    P ∈ ofSubgroup S h ↔ P ∈ S :=
  Iff.rfl

/-- The trivial stabilizer, whose code space is the whole space. -/
instance : Bot (StabCode ι) :=
  ⟨⟨⊥, fun h => GenPauli.neg_one_ne_one (Subgroup.mem_bot.1 h)⟩⟩

instance : Inhabited (StabCode ι) := ⟨⊥⟩

@[simp] theorem mem_bot {P : Pauli ι} : P ∈ (⊥ : StabCode ι) ↔ P = 1 :=
  Subgroup.mem_bot

/-- Any two elements of a stabilizer commute: if they anticommuted, their commutator `-1` would
lie in the stabilizer. This is the Abelian condition of Gottesman, Definition 3.4, p. 46. -/
theorem commute (S : StabCode ι) {P Q : Pauli ι} (hP : P ∈ S) (hQ : Q ∈ S) : Commute P Q := by
  rcases Pauli.commute_or_mul_eq_neg_mul P Q with h | h
  · exact h
  · exfalso
    apply S.neg_one_notMem
    have h1 : (-1 : Pauli ι) = P * Q * (Q * P)⁻¹ := by
      rw [h, neg_mul, mul_inv_cancel]
    rw [h1]
    exact mul_mem (mul_mem hP hQ) (inv_mem (mul_mem hQ hP))

/-- The negative of an element of a stabilizer is not in the stabilizer. -/
theorem neg_notMem (S : StabCode ι) {P : Pauli ι} (hP : P ∈ S) : -P ∉ S := by
  intro h
  apply S.neg_one_notMem
  have h1 : (-1 : Pauli ι) = -P * P⁻¹ := by
    rw [neg_mul, mul_inv_cancel]
  rw [h1]
  exact mul_mem h (inv_mem hP)

/-- The only element of a stabilizer with trivial class is the identity. -/
theorem eq_one_of_toSymp_eq_zero (S : StabCode ι) {P : Pauli ι} (hP : P ∈ S)
    (h : P.toSymp = 0) : P = 1 :=
  Pauli.neg_one_notMem_iff.1 S.neg_one_notMem' P hP h

/-- The only phase contained in a stabilizer is `1`. -/
theorem scalar_mem_iff (S : StabCode ι) {a : ZMod 4} :
    (GenPauli.scalar a : Pauli ι) ∈ S ↔ a = 0 := by
  constructor
  · intro h
    exact GenPauli.scalar_eq_one.1 (S.eq_one_of_toSymp_eq_zero h (GenPauli.toSymp_scalar a))
  · rintro rfl
    rw [GenPauli.scalar_zero]; exact one_mem S

/-- Two elements of a stabilizer with the same class are equal: the map to the symplectic space
is injective on a stabilizer. -/
theorem eq_of_toSymp_eq (S : StabCode ι) {P Q : Pauli ι} (hP : P ∈ S) (hQ : Q ∈ S)
    (h : P.toSymp = Q.toSymp) : P = Q := by
  have h1 : (P⁻¹ * Q).toSymp = 0 := by
    rw [GenPauli.toSymp_mul, GenPauli.toSymp_inv, h, neg_add_cancel]
  exact inv_mul_eq_one.1 (S.eq_one_of_toSymp_eq_zero (mul_mem (inv_mem hP) hQ) h1)

/-- Every element of a stabilizer squares to the identity. -/
theorem mul_self (S : StabCode ι) {P : Pauli ι} (hP : P ∈ S) : P * P = 1 :=
  (Pauli.mul_self_eq_one_or P).resolve_right fun h => S.neg_one_notMem (h ▸ mul_mem hP hP)

/-- Every element of a stabilizer is Hermitian. -/
theorem isHermitian (S : StabCode ι) {P : Pauli ι} (hP : P ∈ S) : P.IsHermitian :=
  GenPauli.isHermitian_iff_mul_self.2 (S.mul_self hP)

/-! ### The classes of a stabilizer -/

/-- The classes of the elements of a stabilizer in the symplectic space: the group `Ŝ` of the
book, written additively (Gottesman, Definition 3.2 and Section 3.5, pp. 45, 56). -/
def hat (S : StabCode ι) : Submodule F2 (Symp ι F2) :=
  Pauli.toSympSubmodule S.toSubgroup

theorem mem_hat {S : StabCode ι} {v : Symp ι F2} : v ∈ S.hat ↔ ∃ P ∈ S, P.toSymp = v :=
  Iff.rfl

theorem toSymp_mem_hat {S : StabCode ι} {P : Pauli ι} (hP : P ∈ S) : P.toSymp ∈ S.hat :=
  ⟨P, hP, rfl⟩

/-- A Pauli operator whose class lies in `S.hat` is a phase times an element of `S`, and the
phase is unique. -/
theorem toSymp_mem_hat_iff {S : StabCode ι} {P : Pauli ι} :
    P.toSymp ∈ S.hat ↔ ∃ a : ZMod 4, GenPauli.scalar a * P ∈ S := by
  constructor
  · rintro ⟨Q, hQ, h⟩
    obtain ⟨a, rfl⟩ := GenPauli.toSymp_eq_iff.1 h.symm
    exact ⟨a, hQ⟩
  · rintro ⟨a, ha⟩
    have h := toSymp_mem_hat ha
    rwa [GenPauli.toSymp_mul, GenPauli.toSymp_scalar, zero_add] at h

/-- The classes of a stabilizer form an isotropic subspace (Gottesman, Section 3.5, p. 57). -/
theorem isIsotropic_hat (S : StabCode ι) : Symp.IsIsotropic S.hat :=
  Pauli.commute_iff_isIsotropic.1 fun _ hP _ hQ => S.commute hP hQ

theorem hat_le_dual (S : StabCode ι) : S.hat ≤ Symp.dual S.hat :=
  Symp.isIsotropic_iff_le_dual.1 S.isIsotropic_hat

@[simp] theorem hat_bot : (⊥ : StabCode ι).hat = ⊥ := by
  ext v
  rw [mem_hat, Submodule.mem_bot]
  constructor
  · rintro ⟨P, hP, rfl⟩
    rw [mem_bot.1 hP, GenPauli.toSymp_one]
  · rintro rfl
    exact ⟨1, one_mem _, GenPauli.toSymp_one⟩

/-- The number `r` of independent generators of a stabilizer: the dimension of the space of its
classes (Gottesman, Section 3.3, p. 47). -/
noncomputable def rank (S : StabCode ι) : ℕ := finrank F2 S.hat

/-- The number `k = n - r` of encoded qubits of a stabilizer (Gottesman, Proposition 3.3,
p. 48). Use `rank_add_numLogical` instead of the subtraction. -/
noncomputable def numLogical (S : StabCode ι) : ℕ := Fintype.card ι - S.rank

/-- A stabilizer on `n` qubits has at most `n` independent generators. -/
theorem rank_le_card (S : StabCode ι) : S.rank ≤ Fintype.card ι :=
  S.isIsotropic_hat.finrank_le

/-- `r + k = n`. -/
theorem rank_add_numLogical (S : StabCode ι) : S.rank + S.numLogical = Fintype.card ι :=
  Nat.add_sub_cancel' S.rank_le_card

@[simp] theorem rank_bot : (⊥ : StabCode ι).rank = 0 := by
  rw [rank, hat_bot, finrank_bot]

/-- A stabilizer with `r` independent generators has `2 ^ r` elements (Gottesman, eq. (3.8),
p. 47). -/
theorem card_eq (S : StabCode ι) : Nat.card S = 2 ^ S.rank := by
  classical
  have e : S ≃ S.hat := Equiv.ofBijective (fun P => ⟨P.val.toSymp, toSymp_mem_hat P.property⟩)
    ⟨fun P Q h => Subtype.ext (S.eq_of_toSymp_eq P.property Q.property (congrArg Subtype.val h)),
      fun ⟨_, P, hP, h⟩ => ⟨⟨P, hP⟩, Subtype.ext h⟩⟩
  have : Fintype S.hat := Fintype.ofFinite _
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F2),
    ZMod.card, rank]

/-- A Hermitian Pauli operator whose class lies in `S.hat` is in `S` up to sign
(Gottesman, Definition 3.2, p. 45). -/
theorem mem_or_neg_mem_of_isHermitian {S : StabCode ι} {P : Pauli ι} (hP : P.IsHermitian)
    (h : P.toSymp ∈ S.hat) : P ∈ S ∨ -P ∈ S := by
  obtain ⟨a, ha⟩ := toSymp_mem_hat_iff.1 h
  have hH := Pauli.isHermitian_iff_phase.1 (S.isHermitian ha)
  have hP' := Pauli.isHermitian_iff_phase.1 hP
  rw [GenPauli.scalar_mul_eq] at hH
  simp only at hH
  have key : a = 0 ∨ a = 2 := by
    have h2 : a + a + (P.phase + P.phase) = 0 + (P.phase + P.phase) := by
      calc a + a + (P.phase + P.phase) = a + P.phase + (a + P.phase) := by abel
        _ = 0 + (P.phase + P.phase) := by rw [hH, hP', zero_add]
    have hb : ∀ b : ZMod 4, b + b = 0 → b = 0 ∨ b = 2 := by decide
    exact hb a (add_right_cancel h2)
  rcases key with rfl | rfl
  · left; rwa [GenPauli.scalar_zero, one_mul] at ha
  · right; rwa [GenPauli.neg_eq_scalar_mul]

/-- Stabilizers are ordered by inclusion, and so are their classes. -/
theorem hat_mono {S T : StabCode ι} (h : S ≤ T) : S.hat ≤ T.hat :=
  Pauli.toSympSubmodule_mono fun _ hP => h hP

/-- A stabilizer contained in another one with the same classes is equal to it
(Gottesman, eq. (3.8), p. 47). -/
theorem eq_of_le_of_hat_le {S T : StabCode ι} (h : S ≤ T) (h' : T.hat ≤ S.hat) : S = T := by
  refine le_antisymm h fun P hP => ?_
  obtain ⟨Q, hQ, hQP⟩ := h' (toSymp_mem_hat hP)
  rwa [← T.eq_of_toSymp_eq (h hQ) hP hQP]

/-! ### Images of stabilizers -/

/-- The image of a stabilizer under a homomorphism of Pauli groups that sends `-1` to `-1`.
Such a homomorphism is injective (`Pauli.injective_of_map_neg_one`). Conjugation by a Pauli
operator, relabelling of the qubits, the action of a Clifford operation and the encoding of
the Pauli group of an outer code into the logical operators of an inner code are of this form. -/
def map (f : Pauli ι →* Pauli κ) (hf : f (-1) = -1) (S : StabCode ι) : StabCode κ where
  toSubgroup := S.toSubgroup.map f
  neg_one_notMem' := by
    rintro ⟨P, hP, h⟩
    rw [← hf] at h
    exact S.neg_one_notMem (Pauli.injective_of_map_neg_one f hf h ▸ hP)

@[simp] theorem mem_map {f : Pauli ι →* Pauli κ} {hf : f (-1) = -1} {S : StabCode ι}
    {Q : Pauli κ} : Q ∈ S.map f hf ↔ ∃ P ∈ S, f P = Q :=
  Iff.rfl

theorem map_mem_map {f : Pauli ι →* Pauli κ} {hf : f (-1) = -1} {S : StabCode ι} {P : Pauli ι}
    (hP : P ∈ S) : f P ∈ S.map f hf :=
  ⟨P, hP, rfl⟩

/-- The image of a stabilizer has the same number of independent generators
(Gottesman, eq. (3.8), p. 47). -/
theorem rank_map (f : Pauli ι →* Pauli κ) (hf : f (-1) = -1) (S : StabCode ι) :
    (S.map f hf).rank = S.rank := by
  have h : Nat.card (S.map f hf) = Nat.card S := Nat.card_congr
    (S.toSubgroup.equivMapOfInjective f (Pauli.injective_of_map_neg_one f hf)).toEquiv.symm
  rw [card_eq, card_eq] at h
  exact Nat.pow_right_injective le_rfl h

/-- The conjugate `E S E⁻¹` of a stabilizer by a Pauli operator `E`. It has the same classes as
`S` and differs from `S` only by the signs of the elements that anticommute with `E`
(Gottesman, eqs. (3.15)-(3.16), p. 49). -/
def conj (E : Pauli ι) (S : StabCode ι) : StabCode ι :=
  S.map (MulAut.conj E).toMonoidHom (by simp)

theorem mem_conj {E : Pauli ι} {S : StabCode ι} {P : Pauli ι} :
    P ∈ S.conj E ↔ E⁻¹ * P * E ∈ S := by
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    have h : E⁻¹ * (MulAut.conj E).toMonoidHom Q * E = Q := by
      simp [MulAut.conj_apply, mul_assoc]
    rwa [h]
  · intro h
    refine ⟨E⁻¹ * P * E, h, ?_⟩
    simp [MulAut.conj_apply, mul_assoc]

/-- Conjugation by `E` keeps the elements of the stabilizer that commute with `E` and replaces
the others by their negatives (Gottesman, eqs. (3.15)-(3.16), p. 49). -/
theorem mem_conj_iff {E : Pauli ι} {S : StabCode ι} {P : Pauli ι} :
    P ∈ S.conj E ↔ (Commute E P ∧ P ∈ S) ∨ (¬ Commute E P ∧ -P ∈ S) := by
  rw [mem_conj]
  rcases Pauli.commute_or_mul_eq_neg_mul E P with hc | hc
  · rw [mul_assoc, ← hc.eq, ← mul_assoc, inv_mul_cancel, one_mul]
    simp [hc]
  · have hc' : P * E = -(E * P) := by rw [hc, neg_neg]
    have hn : ¬ Commute E P := fun h' => GenPauli.neg_ne_self (P * E) (h'.eq ▸ hc).symm
    rw [mul_assoc, hc', mul_neg, ← mul_assoc, inv_mul_cancel, one_mul]
    simp [hn]

/-- Conjugation by a Pauli operator does not change the classes of a stabilizer
(Gottesman, eqs. (3.15)-(3.16), p. 49). -/
@[simp] theorem hat_conj (E : Pauli ι) (S : StabCode ι) : (S.conj E).hat = S.hat := by
  have key : ∀ (A P : Pauli ι), (A * P * A⁻¹).toSymp = P.toSymp := fun A P => by
    rw [GenPauli.toSymp_mul, GenPauli.toSymp_mul, GenPauli.toSymp_inv]; abel
  ext v
  simp only [mem_hat, mem_conj]
  constructor
  · rintro ⟨P, hP, rfl⟩
    exact ⟨_, hP, by simp⟩
  · rintro ⟨P, hP, rfl⟩
    exact ⟨E * P * E⁻¹, by simp [mul_assoc, hP], key E P⟩

@[simp] theorem rank_conj (E : Pauli ι) (S : StabCode ι) : (S.conj E).rank = S.rank := by
  rw [rank, hat_conj, rank]

@[simp] theorem numLogical_conj (E : Pauli ι) (S : StabCode ι) :
    (S.conj E).numLogical = S.numLogical := by
  rw [numLogical, rank_conj, numLogical]

/-- The stabilizer on the qubits `κ` obtained by relabelling the qubits along `e : ι ≃ κ`. -/
def reindex (e : ι ≃ κ) (S : StabCode ι) : StabCode κ :=
  S.map (GenPauli.reindex e).toMonoidHom
    (by rw [GenPauli.neg_one_eq_scalar, GenPauli.neg_one_eq_scalar]; rfl)

@[simp] theorem mem_reindex {e : ι ≃ κ} {S : StabCode ι} {Q : Pauli κ} :
    Q ∈ S.reindex e ↔ (GenPauli.reindex e).symm Q ∈ S := by
  constructor
  · rintro ⟨P, hP, rfl⟩
    have h : (GenPauli.reindex e).symm ((GenPauli.reindex e).toMonoidHom P) = P :=
      (GenPauli.reindex e).symm_apply_apply P
    rwa [h]
  · intro h
    exact ⟨_, h, (GenPauli.reindex e).apply_symm_apply Q⟩

end StabCode
