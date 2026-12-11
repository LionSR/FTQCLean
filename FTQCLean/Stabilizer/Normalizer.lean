/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Basic
import Mathlib.FieldTheory.Finiteness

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

/-- The group of Pauli operators commuting with a stabilizer is its normalizer in the sense of
group theory (Gottesman, Definition 3.7 and the remark after it, p. 49). -/
theorem normalizer_eq_normalizer (S : StabCode ι) :
    S.normalizer = Subgroup.normalizer (S : Set (Pauli ι)) := by
  refine le_antisymm (Subgroup.centralizer_le_normalizer _) fun P hP Q hQ => ?_
  have hPQ : P * Q * P⁻¹ ∈ S := (Subgroup.mem_normalizer_iff.1 hP Q).1 hQ
  rcases Pauli.commute_or_mul_eq_neg_mul P Q with h | h
  · exact h.symm
  · rw [h, neg_mul, mul_inv_cancel_right] at hPQ
    exact absurd hPQ (S.neg_notMem hQ)

/-- The dimension of the dual of `S.hat` is `n + k`. -/
theorem finrank_dual_hat (S : StabCode ι) :
    finrank F2 (Symp.dual S.hat) = Fintype.card ι + S.numLogical := by
  have h1 := Symp.finrank_add_finrank_dual S.hat
  have h2 := S.rank_add_numLogical
  rw [rank] at h2
  omega

/-- The normalizer of a stabilizer on `n` qubits with `k` encoded qubits has `4 * 2 ^ (n + k)`
elements (Gottesman, Proposition 3.9, p. 53). -/
theorem card_normalizer (S : StabCode ι) :
    Nat.card S.normalizer = 4 * 2 ^ (Fintype.card ι + S.numLogical) := by
  let e : S.normalizer ≃ Symp.dual S.hat × ZMod 4 :=
    { toFun := fun P => (⟨P.val.toSymp, mem_normalizer_iff_toSymp.1 P.property⟩, P.val.phase)
      invFun := fun p => ⟨GenPauli.scalar p.2 * GenPauli.ofSymp p.1.val,
        mem_normalizer_iff_toSymp.2 (by simp [p.1.property])⟩
      left_inv := fun P => Subtype.ext (GenPauli.eq_scalar_mul_ofSymp P.val).symm
      right_inv := fun p => Prod.ext (Subtype.ext (by simp)) (by simp [GenPauli.scalar_mul_eq]) }
  rw [Nat.card_congr e, Nat.card_prod, Module.natCard_eq_pow_finrank (K := F2),
    finrank_dual_hat, Nat.card_zmod, Nat.card_zmod, mul_comm]

/-- A stabilizer encodes no qubit exactly when its normalizer consists of its elements up to
phases, that is, when its classes form a self-dual subspace (Gottesman, Definition 3.13, p. 57). -/
theorem numLogical_eq_zero_iff (S : StabCode ι) :
    S.numLogical = 0 ↔ Symp.dual S.hat = S.hat := by
  have h1 := S.finrank_dual_hat
  have h2 := S.rank_add_numLogical
  rw [rank] at h2
  constructor
  · intro h
    exact (Submodule.eq_of_le_of_finrank_eq S.hat_le_dual (by omega)).symm
  · intro h
    rw [h] at h1
    omega

/-! ### Conjugates of a stabilizer -/

/-- Conjugation by `E` fixes a stabilizer exactly when `E` is in its normalizer
(Gottesman, eqs. (3.15)-(3.16), p. 49). -/
theorem conj_eq_self_iff {S : StabCode ι} {E : Pauli ι} : S.conj E = S ↔ E ∈ S.normalizer := by
  constructor
  · intro h Q hQ
    have hQ' : Q ∈ S.conj E := h.symm ▸ hQ
    rcases mem_conj_iff.1 hQ' with ⟨hc, _⟩ | ⟨_, hn⟩
    · exact hc.symm
    · exact absurd hn (S.neg_notMem hQ)
  · intro hE
    ext P
    rw [mem_conj_iff]
    constructor
    · rintro (⟨_, hP⟩ | ⟨hc, hn⟩)
      · exact hP
      · exact absurd ((GenPauli.commute_congr rfl (GenPauli.toSymp_neg P)).1 (hE _ hn).symm) hc
    · intro hP
      exact Or.inl ⟨(hE P hP).symm, hP⟩

/-- Conjugating twice is conjugating by the product (Gottesman, eqs. (3.15)-(3.16), p. 49). -/
theorem conj_conj (E F : Pauli ι) (S : StabCode ι) : (S.conj E).conj F = S.conj (F * E) := by
  ext P
  rw [mem_conj, mem_conj, mem_conj, mul_inv_rev]
  simp only [mul_assoc]

@[simp] theorem conj_one (S : StabCode ι) : S.conj 1 = S :=
  conj_eq_self_iff.2 (one_mem _)

/-- Two Pauli operators conjugate a stabilizer to the same stabilizer exactly when they differ
by an element of the normalizer
(Gottesman, Proposition 3.8, p. 52, in terms of the conjugated stabilizers). -/
theorem conj_eq_conj_iff {S : StabCode ι} {E F : Pauli ι} :
    S.conj E = S.conj F ↔ E⁻¹ * F ∈ S.normalizer := by
  rw [← conj_eq_self_iff]
  constructor
  · intro h
    rw [← conj_conj, ← h, conj_conj, inv_mul_cancel, conj_one]
  · intro h
    calc S.conj E = (S.conj (E⁻¹ * F)).conj E := by rw [h]
      _ = S.conj F := by rw [conj_conj, mul_inv_cancel_left]

/-- A conjugate of a stabilizer has the same normalizer. -/
theorem normalizer_conj (E : Pauli ι) (S : StabCode ι) :
    (S.conj E).normalizer = S.normalizer := by
  ext P
  rw [mem_normalizer_iff_toSymp, mem_normalizer_iff_toSymp, hat_conj]

/-- If two stabilizers have the same classes, every element of the first one lies in the second
one up to sign. -/
theorem mem_or_neg_mem_of_hat_eq {S T : StabCode ι} (h : S.hat = T.hat) {P : Pauli ι}
    (hP : P ∈ S) : P ∈ T ∨ -P ∈ T :=
  mem_or_neg_mem_of_isHermitian (S.isHermitian hP) (h ▸ toSymp_mem_hat hP)

/-- If two stabilizers `S` and `T` have the same classes, there is a linear form on the
symplectic space vanishing at the class of an element of `S` exactly when that element lies
in `T`: the signs by which `T` differs from `S` form a linear form on `S.hat`, extended to the
whole space. -/
theorem exists_linearForm_of_hat_eq {S T : StabCode ι} (h : S.hat = T.hat) :
    ∃ g : Symp ι F2 →ₗ[F2] F2, ∀ {P : Pauli ι}, P ∈ S → (g P.toSymp = 0 ↔ P ∈ T) := by
  classical
  obtain ⟨p, hp⟩ : ∃ p : Symp ι F2 → Prop, ∀ v, p v ↔ ∃ P ∈ S, P ∈ T ∧ P.toSymp = v :=
    ⟨_, fun _ => Iff.rfl⟩
  have key : ∀ {P : Pauli ι}, P ∈ S → (p P.toSymp ↔ P ∈ T) := fun {P} hP => by
    rw [hp]
    refine ⟨?_, fun hT => ⟨P, hP, hT, rfl⟩⟩
    rintro ⟨Q, hQ, hQT, hQP⟩
    exact S.eq_of_toSymp_eq hQ hP hQP ▸ hQT
  have hnot : ∀ {R : Pauli ι}, -R ∈ T → R ∉ T := fun hR h' => T.neg_notMem h' hR
  let χ : S.hat →+ F2 := AddMonoidHom.mk' (fun v => if p v then 0 else 1) (by
    rintro ⟨_, P, hP, rfl⟩ ⟨_, Q, hQ, rfl⟩
    change (if p (P.toSymp + Q.toSymp) then (0 : F2) else 1) =
      (if p P.toSymp then 0 else 1) + (if p Q.toSymp then 0 else 1)
    rw [← GenPauli.toSymp_mul, key (mul_mem hP hQ), key hP, key hQ]
    rcases mem_or_neg_mem_of_hat_eq h hP with hP' | hP' <;>
      rcases mem_or_neg_mem_of_hat_eq h hQ with hQ' | hQ'
    · simp [hP', hQ', mul_mem hP' hQ']
    · have : P * Q ∉ T := hnot (by rw [← mul_neg]; exact mul_mem hP' hQ')
      simp [hP', hnot hQ', this]
    · have : P * Q ∉ T := hnot (by rw [← neg_mul]; exact mul_mem hP' hQ')
      simp [hnot hP', hQ', this]
    · have : P * Q ∈ T := by rw [← neg_mul_neg]; exact mul_mem hP' hQ'
      simp only [this, hnot hP', hnot hQ', ite_true, ite_false]
      decide)
  obtain ⟨g, hg⟩ := LinearMap.exists_extend (χ.toZModLinearMap 2)
  refine ⟨g, fun {P} hP => ?_⟩
  have h1 : g P.toSymp = χ ⟨P.toSymp, toSymp_mem_hat hP⟩ :=
    LinearMap.congr_fun hg ⟨P.toSymp, toSymp_mem_hat hP⟩
  rw [h1]
  change (if p P.toSymp then (0 : F2) else 1) = 0 ↔ _
  rw [← key hP]
  split_ifs with hc
  · exact iff_of_true rfl hc
  · exact iff_of_false (by decide) hc

/-- Two stabilizers with the same classes differ by the signs of their elements, and every
such change of signs is the conjugation by a Pauli operator (Gottesman, Section 3.4.1, the
discussion of error syndromes, p. 52). -/
theorem exists_conj_eq_of_hat_eq {S T : StabCode ι} (h : S.hat = T.hat) :
    ∃ E : Pauli ι, T = S.conj E := by
  obtain ⟨g, hg⟩ := exists_linearForm_of_hat_eq h
  let e := (Symp.form.toDual Symp.form_nondegenerate).symm g
  have hc : ∀ Q : Pauli ι, Commute (GenPauli.ofSymp e) Q ↔ g Q.toSymp = 0 := fun Q => by
    rw [Pauli.commute_iff, GenPauli.toSymp_ofSymp,
      ← LinearMap.BilinForm.toDual_def Symp.form_nondegenerate,
      LinearEquiv.apply_symm_apply]
  refine ⟨GenPauli.ofSymp e, ext fun Q => ?_⟩
  rw [mem_conj_iff, hc]
  constructor
  · intro hQ
    rcases mem_or_neg_mem_of_hat_eq h.symm hQ with hS | hS
    · exact Or.inl ⟨(hg hS).2 hQ, hS⟩
    · refine Or.inr ⟨fun h0 => T.neg_notMem hQ ((hg hS).1 ?_), hS⟩
      rwa [GenPauli.toSymp_neg]
  · rintro (⟨h0, hS⟩ | ⟨h0, hS⟩)
    · exact (hg hS).1 h0
    · rcases mem_or_neg_mem_of_hat_eq h hS with hT | hT
      · exact absurd ((hg hS).2 hT) (by rwa [GenPauli.toSymp_neg])
      · rwa [neg_neg] at hT

/-- Two stabilizers have the same classes exactly when they are conjugate by a Pauli
operator. -/
theorem hat_eq_iff_exists_conj {S T : StabCode ι} : S.hat = T.hat ↔ ∃ E : Pauli ι, T = S.conj E :=
  ⟨exists_conj_eq_of_hat_eq, by rintro ⟨E, rfl⟩; exact (hat_conj E S).symm⟩

end StabCode
