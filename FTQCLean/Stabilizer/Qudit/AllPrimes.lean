/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Pauli.QuditFull
import FTQCLean.Stabilizer.Bounds.CodeCounting
import FTQCLean.Stabilizer.Distance
import FTQCLean.Stabilizer.Qudit.Prime

/-!
# Qudit stabilizer codes for every prime, including qubits

A qudit stabilizer on `n` qudits of prime dimension `p` is a subgroup of the qudit Pauli group
containing no nontrivial phase (Gottesman, Definition 8.2, p. 127). With the phases of
`FullQuditPauli p ι` (powers of `ω` for odd `p`, of `i` for `p = 2`) this definition,
`FullQuditStabCode p ι`, covers every prime uniformly:

* for odd `p` it is `QuditStabCode p ι` (`FullQuditStabCode.equivQuditStabCode`);
* for `p = 2` it is the qubit stabilizer `StabCode ι` of Definition 3.4
  (`FullQuditStabCode.equivStabCode`).

Both correspondences keep the symplectic subspace `S.hat`, hence the number of generators, the
number of logical qudits and the distance. Every isotropic subspace over `ZMod p` is the
symplectic subspace of a qudit stabilizer, for every prime `p`
(`FullQuditStabCode.exists_hat_eq`); for `QuditStabCode` this holds only for odd `p`, since at
`p = 2` its phases are `±1` and no element of order two lies above `(1 | 1)`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 7 May
2024), Section 3.3 (Definition 3.4), Section 8.1 (Definitions 8.1, 8.2), Theorem 8.2; for the
phases at even dimension, arXiv:quant-ph/9802007, Section 2, and arXiv:quant-ph/0408190,
Section II.

## Main definitions

* `FullQuditStabCode p ι`: a subgroup of `FullQuditPauli p ι` with no nontrivial phase.
* `FullQuditStabCode.hat`, `rank`, `numLogical`, `normalizer`, `DistGE`, `distance`.
* `FullQuditStabCode.equivQuditStabCode` (odd `p`), `FullQuditStabCode.equivStabCode`
  (`p = 2`).
* `FullQuditStabCode.ofIsotropic`.

## Main statements

* `FullQuditStabCode.commute`, `isIsotropic_hat`, `rank_add_numLogical`, `card_eq`.
* `FullQuditStabCode.hat_equivQuditStabCode`, `distance_equivQuditStabCode`,
  `hat_equivStabCode`, `numLogical_equivStabCode`, `distance_equivStabCode`.
* `FullQuditStabCode.exists_hat_eq`, `hat_ofIsotropic`, `rank_ofIsotropic`.
-/

open Module

/-- A qudit stabilizer on the sites `ι` of prime dimension `p`: a subgroup of the qudit Pauli
group `FullQuditPauli p ι`, with phases `ω^k` for odd `p` and `i^k` for `p = 2`, containing no
nontrivial phase (Gottesman, Definition 8.2, p. 127, and Definition 3.4, p. 46, for `p = 2`).

Error Correction Zoo: <https://errorcorrectionzoo.org/c/qudit_stabilizer> -/
structure FullQuditStabCode (p : ℕ) [Fact p.Prime] (ι : Type*) [Fintype ι] where
  /-- The stabilizer, as a subgroup of the qudit Pauli group. -/
  toSubgroup : Subgroup (FullQuditPauli p ι)
  /-- The stabilizer contains no nontrivial phase. -/
  trivial_scalar : ∀ a : ZMod (quditPhaseModulus p),
    (GenPauli.scalar a : FullQuditPauli p ι) ∈ toSubgroup → a = 0

namespace FullQuditStabCode

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι]

instance : SetLike (FullQuditStabCode p ι) (FullQuditPauli p ι) where
  coe S := S.toSubgroup
  coe_injective S T h := by
    cases S; cases T; congr; exact SetLike.coe_injective h

instance : SubgroupClass (FullQuditStabCode p ι) (FullQuditPauli p ι) where
  mul_mem {S} _ _ ha hb := S.toSubgroup.mul_mem ha hb
  one_mem S := S.toSubgroup.one_mem
  inv_mem {S} _ ha := S.toSubgroup.inv_mem ha

instance : PartialOrder (FullQuditStabCode p ι) := .ofSetLike (FullQuditStabCode p ι)

@[simp] theorem mem_toSubgroup {S : FullQuditStabCode p ι} {P : FullQuditPauli p ι} :
    P ∈ S.toSubgroup ↔ P ∈ S :=
  Iff.rfl

@[ext] theorem ext {S T : FullQuditStabCode p ι} (h : ∀ P, P ∈ S ↔ P ∈ T) : S = T :=
  SetLike.ext h

/-- The only phase contained in a qudit stabilizer is `1`. -/
theorem scalar_mem_iff (S : FullQuditStabCode p ι) {a : ZMod (quditPhaseModulus p)} :
    (GenPauli.scalar a : FullQuditPauli p ι) ∈ S ↔ a = 0 :=
  ⟨S.trivial_scalar a, fun h => by rw [h, GenPauli.scalar_zero]; exact one_mem S⟩

/-- The only element of a qudit stabilizer with trivial symplectic vector is the identity. -/
theorem eq_one_of_toSymp_eq_zero (S : FullQuditStabCode p ι) {P : FullQuditPauli p ι}
    (hP : P ∈ S) (h : P.toSymp = 0) : P = 1 := by
  have hsc := GenPauli.toSymp_eq_zero_iff.1 h
  have ha : P.phase = 0 := S.trivial_scalar P.phase (hsc ▸ hP)
  rw [hsc, ha, GenPauli.scalar_zero]

/-- Any two elements of a qudit stabilizer commute: their commutator is the phase
`ω^(form P Q)`, which lies in `S` (Gottesman, Definition 8.2, p. 127). -/
theorem commute (S : FullQuditStabCode p ι) {P Q : FullQuditPauli p ι} (hP : P ∈ S)
    (hQ : Q ∈ S) : Commute P Q := by
  rw [FullQuditPauli.commute_iff, ← map_eq_zero_iff _ (quditPhase_injective p)]
  apply S.trivial_scalar
  have hcomm : (GenPauli.scalar (quditPhase p (Symp.form P.toSymp Q.toSymp)) :
      FullQuditPauli p ι) = P * Q * (Q * P)⁻¹ := by
    rw [FullQuditPauli.mul_eq_scalar_mul_mul P Q, mul_inv_cancel_right]
  rw [hcomm]
  exact mul_mem (mul_mem hP hQ) (inv_mem (mul_mem hQ hP))

/-- Two elements of a qudit stabilizer with the same symplectic vector are equal. -/
theorem eq_of_toSymp_eq (S : FullQuditStabCode p ι) {P Q : FullQuditPauli p ι} (hP : P ∈ S)
    (hQ : Q ∈ S) (h : P.toSymp = Q.toSymp) : P = Q := by
  have h1 : (P⁻¹ * Q).toSymp = 0 := by
    rw [GenPauli.toSymp_mul, GenPauli.toSymp_inv, h, neg_add_cancel]
  exact inv_mul_eq_one.1 (S.eq_one_of_toSymp_eq_zero (mul_mem (inv_mem hP) hQ) h1)

/-! ### Symplectic subspace, rank and logical qudits -/

/-- The `(ZMod p)`-subspace of the symplectic vectors of the elements of a qudit stabilizer. -/
def hat (S : FullQuditStabCode p ι) : Submodule (ZMod p) (Symp ι (ZMod p)) :=
  AddSubgroup.toZModSubmodule p (GenPauli.toSympAddSubgroup S.toSubgroup)

theorem mem_hat {S : FullQuditStabCode p ι} {v : Symp ι (ZMod p)} :
    v ∈ S.hat ↔ ∃ P ∈ S, P.toSymp = v :=
  Iff.rfl

theorem toSymp_mem_hat {S : FullQuditStabCode p ι} {P : FullQuditPauli p ι} (hP : P ∈ S) :
    P.toSymp ∈ S.hat :=
  ⟨P, hP, rfl⟩

/-- The symplectic subspace of a qudit stabilizer is isotropic. -/
theorem isIsotropic_hat (S : FullQuditStabCode p ι) : Symp.IsIsotropic S.hat := by
  rw [Symp.isIsotropic_iff]
  rintro _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩
  exact FullQuditPauli.commute_iff.1 (S.commute hP hQ)

/-- The number `r` of independent generators: the dimension of `S.hat`. -/
noncomputable def rank (S : FullQuditStabCode p ι) : ℕ :=
  finrank (ZMod p) S.hat

/-- The number `k = n - r` of encoded qudits. -/
noncomputable def numLogical (S : FullQuditStabCode p ι) : ℕ :=
  Fintype.card ι - S.rank

theorem rank_le_card (S : FullQuditStabCode p ι) : S.rank ≤ Fintype.card ι :=
  S.isIsotropic_hat.finrank_le

/-- `r + k = n`. -/
theorem rank_add_numLogical (S : FullQuditStabCode p ι) :
    S.rank + S.numLogical = Fintype.card ι :=
  Nat.add_sub_cancel' S.rank_le_card

/-- A qudit stabilizer with `r` independent generators has `p ^ r` elements. -/
theorem card_eq (S : FullQuditStabCode p ι) : Nat.card S = p ^ S.rank := by
  classical
  have e : S ≃ S.hat := Equiv.ofBijective (fun P => ⟨P.val.toSymp, toSymp_mem_hat P.property⟩)
    ⟨fun P Q h => Subtype.ext (S.eq_of_toSymp_eq P.property Q.property (congrArg Subtype.val h)),
      fun ⟨_, P, hP, h⟩ => ⟨⟨P, hP⟩, Subtype.ext h⟩⟩
  have : Fintype S.hat := Fintype.ofFinite _
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p),
    ZMod.card, rank]

/-! ### Normalizer and distance -/

/-- The normalizer `N(S)`: the centralizer of `S` in the qudit Pauli group. -/
def normalizer (S : FullQuditStabCode p ι) : Subgroup (FullQuditPauli p ι) :=
  Subgroup.centralizer (S : Set (FullQuditPauli p ι))

/-- `N(S)` consists of the operators whose symplectic vector lies in the symplectic dual of
`S.hat`. -/
theorem mem_normalizer_iff_toSymp {S : FullQuditStabCode p ι} {P : FullQuditPauli p ι} :
    P ∈ S.normalizer ↔ P.toSymp ∈ Symp.dual S.hat := by
  rw [normalizer, Subgroup.mem_centralizer_iff, Symp.mem_dual]
  constructor
  · rintro h _ ⟨Q, hQ, rfl⟩
    exact FullQuditPauli.commute_iff.1 (h Q hQ)
  · intro h Q hQ
    exact FullQuditPauli.commute_iff.2 (h _ (toSymp_mem_hat hQ))

/-- The distance is at least `d`: every operator in `N(S)` of weight less than `d` belongs to
`S` up to phase (Gottesman, Theorem 8.2, p. 127). -/
def DistGE (S : FullQuditStabCode p ι) (d : ℕ) : Prop :=
  ∀ P ∈ S.normalizer, P.weight < d → P.toSymp ∈ S.hat

/-- The distance of a qudit stabilizer: the least weight of an element of `N(S)` outside `S` up
to phase, or `⊤` when `k = 0`. -/
noncomputable def distance (S : FullQuditStabCode p ι) : ℕ∞ :=
  ⨅ v : {v : Symp ι (ZMod p) // v ∈ Symp.dual S.hat ∧ v ∉ S.hat}, (Symp.weight v.val : ℕ∞)

/-- The distance condition in the symplectic space. -/
theorem distGE_iff_symp {S : FullQuditStabCode p ι} {d : ℕ} :
    S.DistGE d ↔ ∀ v ∈ Symp.dual S.hat, Symp.weight v < d → v ∈ S.hat := by
  constructor
  · intro h v hv hw
    have h1 := h (GenPauli.ofSymp v)
      (mem_normalizer_iff_toSymp.2 (by rwa [GenPauli.toSymp_ofSymp]))
      (by rwa [GenPauli.weight_def, GenPauli.toSymp_ofSymp])
    rwa [GenPauli.toSymp_ofSymp] at h1
  · intro h P hP hw
    exact h _ (mem_normalizer_iff_toSymp.1 hP) hw

/-- `d ≤ S.distance` exactly when `S.DistGE d`. -/
theorem le_distance_iff {S : FullQuditStabCode p ι} {d : ℕ} :
    (d : ℕ∞) ≤ S.distance ↔ S.DistGE d := by
  rw [distance, le_iInf_iff, distGE_iff_symp]
  constructor
  · intro h v hv hw
    by_contra hn
    exact absurd (Nat.cast_le.1 (h ⟨v, hv, hn⟩)) (not_le.2 hw)
  · rintro h ⟨v, hv, hn⟩
    exact Nat.cast_le.2 (not_lt.1 fun hw => hn (h v hv hw))

/-! ### Odd primes: the qudit stabilizers of `QuditStabCode` -/

section Odd

/-- For odd `p`, a qudit stabilizer in `FullQuditPauli p ι` is a `QuditStabCode`. -/
def toQuditStabCode (hp : Odd p) (S : FullQuditStabCode p ι) : QuditStabCode p ι where
  toSubgroup := S.toSubgroup.map (FullQuditPauli.equivQuditPauli hp).toMonoidHom
  trivial_scalar a ha := by
    rw [Subgroup.mem_map_equiv, FullQuditPauli.equivQuditPauli,
      GenPauli.phaseEquiv_symm_scalar] at ha
    exact (FullQuditPauli.phaseEquivOfOdd hp).symm.map_eq_zero_iff.1 (S.trivial_scalar _ ha)

/-- For odd `p`, a `QuditStabCode` is a qudit stabilizer in `FullQuditPauli p ι`. -/
def ofQuditStabCode (hp : Odd p) (S : QuditStabCode p ι) : FullQuditStabCode p ι where
  toSubgroup := S.toSubgroup.map (FullQuditPauli.equivQuditPauli hp).symm.toMonoidHom
  trivial_scalar a ha := by
    rw [Subgroup.mem_map_equiv, MulEquiv.symm_symm, FullQuditPauli.equivQuditPauli,
      GenPauli.phaseEquiv_scalar] at ha
    exact (FullQuditPauli.phaseEquivOfOdd hp).map_eq_zero_iff.1 (S.trivial_scalar _ ha)

/-- **For odd `p` the qudit stabilizers are those of `QuditStabCode`** (Gottesman,
Definition 8.2, p. 127). -/
def equivQuditStabCode (hp : Odd p) : FullQuditStabCode p ι ≃ QuditStabCode p ι where
  toFun := toQuditStabCode hp
  invFun := ofQuditStabCode hp
  left_inv S := by
    ext P
    change P ∈ (S.toSubgroup.map _).map _ ↔ P ∈ S.toSubgroup
    rw [Subgroup.mem_map_equiv, MulEquiv.symm_symm, Subgroup.mem_map_equiv,
      MulEquiv.symm_apply_apply]
  right_inv S := by
    ext P
    change P ∈ (S.toSubgroup.map _).map _ ↔ P ∈ S.toSubgroup
    rw [Subgroup.mem_map_equiv, Subgroup.mem_map_equiv, MulEquiv.symm_symm,
      MulEquiv.apply_symm_apply]

/-- The correspondence keeps the symplectic subspace. -/
@[simp] theorem hat_equivQuditStabCode (hp : Odd p) (S : FullQuditStabCode p ι) :
    (equivQuditStabCode hp S).hat = S.hat := by
  ext v
  rw [QuditStabCode.mem_hat, mem_hat]
  constructor
  · rintro ⟨P, hP, rfl⟩
    obtain ⟨Q, hQ, rfl⟩ := Subgroup.mem_map.1 hP
    exact ⟨Q, hQ, rfl⟩
  · rintro ⟨P, hP, rfl⟩
    exact ⟨_, Subgroup.mem_map_of_mem _ hP, rfl⟩

@[simp] theorem rank_equivQuditStabCode (hp : Odd p) (S : FullQuditStabCode p ι) :
    (equivQuditStabCode hp S).rank = S.rank := by
  rw [QuditStabCode.rank, hat_equivQuditStabCode, rank]

@[simp] theorem numLogical_equivQuditStabCode (hp : Odd p) (S : FullQuditStabCode p ι) :
    (equivQuditStabCode hp S).numLogical = S.numLogical := by
  rw [QuditStabCode.numLogical, rank_equivQuditStabCode, numLogical]

@[simp] theorem distance_equivQuditStabCode (hp : Odd p) (S : FullQuditStabCode p ι) :
    (equivQuditStabCode hp S).distance = S.distance := by
  rw [QuditStabCode.distance, hat_equivQuditStabCode, distance]

end Odd

/-! ### Qubits: the stabilizers of `StabCode` -/

section Two

omit [Fact p.Prime]

/-- A qudit stabilizer for `p = 2` is a qubit stabilizer. -/
def toStabCode (S : FullQuditStabCode 2 ι) : StabCode ι where
  toSubgroup := S.toSubgroup.map FullQuditPauli.equivPauli.toMonoidHom
  neg_one_notMem' h := by
    rw [Subgroup.mem_map_equiv, FullQuditPauli.equivPauli_symm_neg_one] at h
    exact absurd (S.trivial_scalar _ h) (by decide)

/-- A qubit stabilizer is a qudit stabilizer for `p = 2`. -/
def ofStabCode (S : StabCode ι) : FullQuditStabCode 2 ι where
  toSubgroup := S.toSubgroup.map FullQuditPauli.equivPauli.symm.toMonoidHom
  trivial_scalar a ha := by
    rw [Subgroup.mem_map_equiv, MulEquiv.symm_symm, FullQuditPauli.equivPauli,
      GenPauli.phaseEquiv_scalar] at ha
    exact FullQuditPauli.phaseEquivTwo.map_eq_zero_iff.1 ((S.scalar_mem_iff).1 ha)

/-- **The qudit stabilizers for `p = 2` are the qubit stabilizers** (Gottesman, Definition 8.2,
p. 127, for `p = 2`, and Definition 3.4, p. 46). -/
def equivStabCode : FullQuditStabCode 2 ι ≃ StabCode ι where
  toFun := toStabCode
  invFun := ofStabCode
  left_inv S := by
    ext P
    change P ∈ (S.toSubgroup.map _).map _ ↔ P ∈ S.toSubgroup
    rw [Subgroup.mem_map_equiv, MulEquiv.symm_symm, Subgroup.mem_map_equiv,
      MulEquiv.symm_apply_apply]
  right_inv S := by
    refine StabCode.ext fun P => ?_
    change P ∈ (S.toSubgroup.map _).map _ ↔ P ∈ S.toSubgroup
    rw [Subgroup.mem_map_equiv, Subgroup.mem_map_equiv, MulEquiv.symm_symm,
      MulEquiv.apply_symm_apply]

/-- The correspondence keeps the symplectic subspace. -/
@[simp] theorem hat_equivStabCode (S : FullQuditStabCode 2 ι) :
    (equivStabCode S).hat = S.hat := by
  ext v
  rw [StabCode.mem_hat, mem_hat]
  constructor
  · rintro ⟨P, hP, rfl⟩
    obtain ⟨Q, hQ, rfl⟩ := Subgroup.mem_map.1 hP
    exact ⟨Q, hQ, rfl⟩
  · rintro ⟨P, hP, rfl⟩
    exact ⟨_, Subgroup.mem_map_of_mem _ hP, rfl⟩

@[simp] theorem rank_equivStabCode (S : FullQuditStabCode 2 ι) :
    (equivStabCode S).rank = S.rank := by
  rw [StabCode.rank, hat_equivStabCode, rank]

@[simp] theorem numLogical_equivStabCode (S : FullQuditStabCode 2 ι) :
    (equivStabCode S).numLogical = S.numLogical := by
  rw [StabCode.numLogical, rank_equivStabCode, numLogical]

@[simp] theorem distance_equivStabCode (S : FullQuditStabCode 2 ι) :
    (equivStabCode S).distance = S.distance := by
  rw [StabCode.distance, hat_equivStabCode, distance]

end Two

/-! ### Every isotropic subspace is a stabilizer -/

/-- **Every isotropic subspace is the symplectic subspace of a qudit stabilizer**, for every
prime `p` (Gottesman, Section 8.2, after Definition 8.2; Section 3.4.3 for `p = 2`). For odd `p`
the lifts `X^x Z^z` of a basis generate a stabilizer (`QuditStabCode.exists_hat_eq`); for `p = 2`
the Hermitian lifts `i^(z · x) X^x Z^z` do (`StabCode.exists_hat_eq`). -/
theorem exists_hat_eq (W : Submodule (ZMod p) (Symp ι (ZMod p))) (hW : Symp.IsIsotropic W) :
    ∃ S : FullQuditStabCode p ι, S.hat = W := by
  rcases (Fact.out : p.Prime).eq_two_or_odd' with rfl | hp
  · obtain ⟨T, hT⟩ := StabCode.exists_hat_eq hW
    exact ⟨equivStabCode.symm T, by rw [← hat_equivStabCode, Equiv.apply_symm_apply, hT]⟩
  · obtain ⟨T, hT⟩ := QuditStabCode.exists_hat_eq hp W hW
    exact ⟨(equivQuditStabCode hp).symm T,
      by rw [← hat_equivQuditStabCode hp, Equiv.apply_symm_apply, hT]⟩

/-- A qudit stabilizer whose symplectic subspace is the isotropic subspace `W`. -/
noncomputable def ofIsotropic (W : Submodule (ZMod p) (Symp ι (ZMod p)))
    (hW : Symp.IsIsotropic W) : FullQuditStabCode p ι :=
  (exists_hat_eq W hW).choose

@[simp] theorem hat_ofIsotropic (W : Submodule (ZMod p) (Symp ι (ZMod p)))
    (hW : Symp.IsIsotropic W) : (ofIsotropic W hW).hat = W :=
  (exists_hat_eq W hW).choose_spec

@[simp] theorem rank_ofIsotropic (W : Submodule (ZMod p) (Symp ι (ZMod p)))
    (hW : Symp.IsIsotropic W) : (ofIsotropic W hW).rank = finrank (ZMod p) W := by
  rw [rank, hat_ofIsotropic]

end FullQuditStabCode
