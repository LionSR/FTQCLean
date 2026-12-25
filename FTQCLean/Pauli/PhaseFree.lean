/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/

import FTQCLean.Pauli.Image
import FTQCLean.Pauli.Weight
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Subgroups of a Pauli group without nontrivial phases

A stabilizer is a subgroup of a Pauli group whose only phase is the identity (Gottesman,
Definitions 3.4, 8.2 and 8.6). What follows from this condition alone is the same for qubits, for
qudits of prime dimension and for registers over a finite field, and it is proved here once for
the Pauli group `GenPauli ι φ`: such a subgroup is commutative, the map to the symplectic space
is injective on it, and its centralizer is its normalizer.

The structures `StabCode`, `QuditStabCode`, `FieldStabCode` and `EvenFieldStabCode` specialize
these statements. The corresponding facts about code spaces are in
`FTQCLean.Stabilizer.Hilbert.FixedSpace`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March
2026), Sections 3.2-3.4 and 8.1-8.2.

## Main definitions

* `GenPauli.PhaseFree S`: the only phase in the subgroup `S` is the identity.

## Main statements

* `GenPauli.PhaseFree.commute`, `GenPauli.PhaseFree.eq_of_toSymp_eq`,
  `GenPauli.PhaseFree.card_toSympAddSubgroup`, `GenPauli.PhaseFree.centralizer_eq_normalizer`.
* `GenPauli.toSymp_mem_toSympAddSubgroup_iff`: the symplectic vector of `P` comes from `S` exactly
  when `P` is in `S` up to a phase.
* `GenPauli.forall_weight_lt_iff`: a distance condition on `E⁻¹ * F` for `E`, `F` of weight at
  most `t`.
-/

/-- A symplectic vector of weight at most `2 * t` is `-a + b` for two vectors `a` and `b` of
weight at most `t`: restrict it to a set of at most `t` sites of its support and to the
complement of that set. -/
theorem Symp.exists_neg_add_eq_of_weight_le {ι K : Type*} [Fintype ι] [Ring K] [DecidableEq K]
    {v : Symp ι K} {t : ℕ} (hv : Symp.weight v ≤ 2 * t) :
    ∃ a b : Symp ι K, Symp.weight a ≤ t ∧ Symp.weight b ≤ t ∧ -a + b = v := by
  classical
  obtain ⟨s, hs, hcard⟩ :=
    Finset.exists_subset_card_eq (min_le_right t (Symp.support v).card)
  refine ⟨-Symp.restrict (s : Set ι) v, v - Symp.restrict (s : Set ι) v, ?_, ?_, by abel⟩
  · rw [Symp.weight_neg, Symp.weight]
    refine (Finset.card_le_card fun i hi => ?_).trans (hcard.le.trans (min_le_left _ _))
    by_contra his
    have hi' := Symp.mem_support.1 hi
    simp [show i ∉ (s : Set ι) from his] at hi'
  · rw [Symp.weight]
    refine (Finset.card_le_card (t := Symp.support v \ s) fun i hi => ?_).trans ?_
    · have hi' := Symp.mem_support.1 hi
      rw [Finset.mem_sdiff]
      by_cases his : i ∈ s
      · simp [show i ∈ (s : Set ι) from his] at hi'
      · refine ⟨Symp.mem_support.2 ?_, his⟩
        simpa [show i ∉ (s : Set ι) from his] using hi'
    · rw [Finset.card_sdiff_of_subset hs, hcard]
      rw [Symp.weight] at hv
      omega

namespace GenPauli

variable {ι K A : Type*} [Fintype ι] [CommRing K] [AddCommGroup A] {φ : K →+ A}

/-! ### Symplectic vectors of a subgroup -/

/-- The symplectic vector of a Pauli operator comes from the subgroup `S` exactly when the
operator is in `S` up to a phase. -/
theorem toSymp_mem_toSympAddSubgroup_iff {S : Subgroup (GenPauli ι φ)} {P : GenPauli ι φ} :
    P.toSymp ∈ toSympAddSubgroup S ↔ ∃ a : A, scalar a * P ∈ S := by
  constructor
  · rintro ⟨Q, hQ, h⟩
    obtain ⟨a, rfl⟩ := toSymp_eq_iff.1 h.symm
    exact ⟨a, hQ⟩
  · rintro ⟨a, ha⟩
    have h := toSymp_mem_toSympAddSubgroup ha
    rwa [toSymp_mul, toSymp_scalar, zero_add] at h

@[simp] theorem toSympAddSubgroup_bot :
    toSympAddSubgroup (⊥ : Subgroup (GenPauli ι φ)) = ⊥ := by
  ext v
  simp [mem_toSympAddSubgroup, eq_comm]

/-- A subgroup of a Pauli group is free of phases when its only phase is the identity. -/
def PhaseFree (S : Subgroup (GenPauli ι φ)) : Prop :=
  ∀ a : A, (scalar a : GenPauli ι φ) ∈ S → a = 0

namespace PhaseFree

variable {S T : Subgroup (GenPauli ι φ)} {P Q : GenPauli ι φ}

/-- The only element with trivial symplectic vector is the identity. -/
theorem eq_one_of_toSymp_eq_zero (hS : PhaseFree S) (hP : P ∈ S) (h : P.toSymp = 0) : P = 1 := by
  have hsc := toSymp_eq_zero_iff.1 h
  rw [hsc, hS P.phase (hsc ▸ hP), scalar_zero]

/-- Any two elements commute, since their commutator is a phase (Gottesman, Definitions 3.4 and
8.6 and Proposition 8.5, pp. 46, 132-133). -/
theorem commute (hS : PhaseFree S) (hP : P ∈ S) (hQ : Q ∈ S) : Commute P Q := by
  rw [commute_iff]
  apply hS
  rw [← mul_inv_cancel_right (scalar _) (Q * P), ← mul_eq_scalar_mul_mul P Q]
  exact mul_mem (mul_mem hP hQ) (inv_mem (mul_mem hQ hP))

/-- Two elements with the same symplectic vector are equal. -/
theorem eq_of_toSymp_eq (hS : PhaseFree S) (hP : P ∈ S) (hQ : Q ∈ S)
    (h : P.toSymp = Q.toSymp) : P = Q :=
  inv_mul_eq_one.1 (hS.eq_one_of_toSymp_eq_zero (mul_mem (inv_mem hP) hQ)
    (by rw [toSymp_mul, toSymp_inv, h, neg_add_cancel]))

/-- The subgroup has as many elements as symplectic vectors (Gottesman, eq. (3.8), p. 47). -/
theorem card_toSympAddSubgroup (hS : PhaseFree S) :
    Nat.card (toSympAddSubgroup S) = Nat.card S :=
  (Nat.card_congr (Equiv.ofBijective
    (fun P : S => (⟨P.val.toSymp, P.val, P.property, rfl⟩ : toSympAddSubgroup S))
    ⟨fun P Q h => Subtype.ext (hS.eq_of_toSymp_eq P.property Q.property (congrArg Subtype.val h)),
      fun ⟨_, P, hP, h⟩ => ⟨⟨P, hP⟩, Subtype.ext h⟩⟩)).symm

/-- A subgroup of a phase-free subgroup with the same symplectic vectors is equal to it. -/
theorem eq_of_le_of_toSymp_le (hT : PhaseFree T) (h : S ≤ T)
    (h' : toSympAddSubgroup T ≤ toSympAddSubgroup S) : S = T := by
  refine le_antisymm h fun P hP => ?_
  obtain ⟨Q, hQ, hQP⟩ := h' (toSymp_mem_toSympAddSubgroup hP)
  rwa [← hT.eq_of_toSymp_eq (h hQ) hP hQP]

/-- The centralizer is the normalizer in the sense of group theory (Gottesman, Definition 3.7
and the remark after it, p. 49). -/
theorem centralizer_eq_normalizer (hS : PhaseFree S) :
    Subgroup.centralizer (S : Set (GenPauli ι φ)) =
      Subgroup.normalizer (S : Set (GenPauli ι φ)) := by
  refine le_antisymm (Subgroup.centralizer_le_normalizer _) fun P hP Q hQ => ?_
  have hPQ : P * Q * P⁻¹ ∈ S := (Subgroup.mem_normalizer_iff.1 hP Q).1 hQ
  refine (commute_iff.2 (hS _ ?_)).symm
  have h := mul_mem hPQ (inv_mem hQ)
  rwa [mul_assoc, ← mul_inv_rev, mul_eq_scalar_mul_mul P Q, mul_inv_cancel_right] at h

end PhaseFree

/-! ### Weights -/

variable [DecidableEq K]

/-- A condition on the operators of weight less than `d` that depends only on the symplectic
vector is a condition on symplectic vectors. -/
theorem forall_weight_lt_iff_symp {p q : Symp ι K → Prop} {d : ℕ} :
    (∀ P : GenPauli ι φ, p P.toSymp → P.weight < d → q P.toSymp) ↔
      ∀ v, p v → Symp.weight v < d → q v :=
  ((toSymp_surjective (φ := φ)).forall
    (p := fun v => p v → Symp.weight v < d → q v)).symm

/-- An operator of weight at most `2 * t` is, up to a phase, `E⁻¹ * F` for two operators of
weight at most `t`, and the class of `E⁻¹ * F` is that of the operator. -/
theorem exists_inv_mul_toSymp_eq {P : GenPauli ι φ} {t : ℕ} (hP : P.weight ≤ 2 * t) :
    ∃ E F : GenPauli ι φ, E.weight ≤ t ∧ F.weight ≤ t ∧ (E⁻¹ * F).toSymp = P.toSymp := by
  obtain ⟨a, b, ha, hb, hab⟩ := Symp.exists_neg_add_eq_of_weight_le (weight_def P ▸ hP)
  exact ⟨ofSymp a, ofSymp b, by rwa [weight_def, toSymp_ofSymp],
    by rwa [weight_def, toSymp_ofSymp], by simpa using hab⟩

/-- The weight of `E⁻¹ * F` is at most the sum of the weights. -/
theorem weight_inv_mul_le (E F : GenPauli ι φ) : (E⁻¹ * F).weight ≤ E.weight + F.weight := by
  simpa using weight_mul_le E⁻¹ F

/-- A condition on symplectic vectors holds for the operators of weight at most `2 * t` exactly
when it holds for the products `E⁻¹ * F` of two operators of weight at most `t`. -/
theorem forall_weight_lt_iff {p : Symp ι K → Prop} {t : ℕ} :
    (∀ P : GenPauli ι φ, P.weight < 2 * t + 1 → p P.toSymp) ↔
      ∀ E F : GenPauli ι φ, E.weight ≤ t → F.weight ≤ t → p (E⁻¹ * F).toSymp := by
  constructor
  · exact fun h E F hE hF => h _ (by have := weight_inv_mul_le E F; omega)
  · intro h P hP
    obtain ⟨E, F, hE, hF, hEF⟩ := exists_inv_mul_toSymp_eq (Nat.le_of_lt_succ hP)
    exact hEF ▸ h E F hE hF

/-- A phase-free subgroup has a nonidentity element of weight at most `2 * t` exactly when two
operators of weight at most `t` with different classes differ by an element of it up to phase
(Gottesman, Proposition 3.6, p. 51). -/
theorem PhaseFree.exists_weight_le_iff {S : Subgroup (GenPauli ι φ)} (hS : PhaseFree S) {t : ℕ} :
    (∃ P ∈ S, P ≠ 1 ∧ P.weight ≤ 2 * t) ↔ ∃ E F : GenPauli ι φ, E.weight ≤ t ∧ F.weight ≤ t ∧
      E.toSymp ≠ F.toSymp ∧ (E⁻¹ * F).toSymp ∈ toSympAddSubgroup S := by
  constructor
  · rintro ⟨P, hP, h1, hw⟩
    obtain ⟨E, F, hE, hF, hEF⟩ := exists_inv_mul_toSymp_eq hw
    refine ⟨E, F, hE, hF, fun he => h1 (hS.eq_one_of_toSymp_eq_zero hP ?_),
      hEF ▸ toSymp_mem_toSympAddSubgroup hP⟩
    rw [← hEF, toSymp_mul, toSymp_inv, he, neg_add_cancel]
  · rintro ⟨E, F, hE, hF, hne, P, hP, hPEF⟩
    refine ⟨P, hP, fun h1 => hne ?_, ?_⟩
    · rw [h1, toSymp_one, toSymp_mul, toSymp_inv] at hPEF
      exact neg_add_eq_zero.1 hPEF.symm
    · rw [weight_congr hPEF]
      exact (weight_inv_mul_le E F).trans (by omega)

end GenPauli
