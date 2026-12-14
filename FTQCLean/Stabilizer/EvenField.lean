/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.PrimePower

/-!
# Stabilizer codes over Galois qudits of characteristic two

Stabilizer codes on registers of dimension `q = 2 ^ m`, whose Pauli group is
`EvenFieldPauli F ι` over the field `F = GF(2 ^ m)`: `i^k X^β Z^γ` with `β γ : ι → GF(q)`,
`k : ZMod 4`, and `Z^γ X^β = (-1)^(tr (γ β)) X^β Z^γ` (Definition 8.3 for even `q`: the extra
phase `η = i`). This file is the characteristic-two counterpart of
`FTQCLean.Stabilizer.PrimePower`, whose `GF(q)` stabilizers live in `FieldPauli p F ι`, the
book's group only for odd `q`.

* A **`GF(2 ^ m)` stabilizer** is a subgroup of `EvenFieldPauli F ι` containing no nontrivial
  phase `i^k I` (Definition 8.6, `EvenFieldStabCode`). It is abelian, because the commutator of
  two Pauli operators is `(-1)^(tr (form P Q))`. Its symplectic image `S.hat` is a
  `GF(2)`-subspace of `GF(q)^n × GF(q)^n` isotropic for the trace form, and `|S| = 2 ^ r`.
* The **code space** is the space of states fixed by `S`; the group average of `S` is its
  orthogonal projector, so `dim T(S) * |S| = q ^ n` (`finrank_codeSpace_mul_card`), and
  `S(T(S)) = S` (Proposition 8.5, `evenFieldPauliStabilizer_codeSpace`). A Pauli operator is
  detectable exactly when it lies outside the normalizer or in `S` up to phase, so the
  Hilbert-space distance is the symplectic distance (`distance_codeSpace`).
* **True stabilizers** (Definition 8.7) have a `GF(q)`-linear symplectic image; a true
  stabilizer of `GF(q)`-dimension `r` encodes `n - r` registers of dimension `q`
  (`finrank_codeSpace_of_isTrue`).
* **Every isotropic subspace is a stabilizer** (`EvenFieldStabCode.exists_hat_eq`). In odd
  characteristic the Weyl operators `ω^(tr (z x) / 2) X^x Z^z` of an isotropic subspace form a
  group; in characteristic two `2` is not invertible and there is no such canonical choice of
  phases. Instead, the operators `P` with `P² = I` above an isotropic subspace `W` form an
  elementary abelian `2`-group `H` containing `-I`, a vector space over `GF(2)`; any complement
  of the line `{I, -I}` in `H` is a stabilizer with symplectic image `W`.

  **Book erratum:** the discussion after Theorem 8.6 (p. 133) says that for prime-power
  dimensions "all Paulis have order `p`". For even `q` this fails: `(X^β Z^γ)² = (-1)^(tr (γ β))`,
  so `X^β Z^γ` has order four when `tr (γ β) = 1`; the lift `i^(tr (z · x)) X^x Z^z`
  (`EvenFieldPauli.hermLift`) is the one of order two.
* The **CSS construction** over `GF(2 ^ m)` (Theorem 8.7, `EvenFieldStabCode.ofCSS`) and the
  **polynomial codes** over `GF(2 ^ m)` (Definition 8.9, Theorem 8.8,
  `EvenFieldStabCode.polynomialCode`): true `[[n, k₁ + k₂ - n, ≥ min d₁ d₂]]_q` and
  nondegenerate `[[n, k₂, min (n - k₁ + 1) (k₁ - k₂ + 1)]]_q` codes. The distance of a
  stabilizer depends only on its symplectic image (`distance_eq_of_hat_eq`), so these distance
  statements are transported from the computations of `FTQCLean.Stabilizer.PrimePower`, which
  are carried out on symplectic vectors.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March
2026), Section 8.1.2 (Definition 8.3, eqs. (8.30)-(8.39)), Section 8.2 (Definitions 8.6, 8.7,
Proposition 8.5, Theorem 8.6 and the discussion of prime-power dimensions after it), and
Section 8.3 (Theorem 8.7, Definition 8.9, Theorem 8.8).

## Main definitions

* `EvenFieldPauli.fixedSpace`, `QCode.evenFieldPauliStabilizer` (`S(Q)` of eq. (8.50)).
* `EvenFieldStabCode F ι`: `GF(2 ^ m)` stabilizers (Definition 8.6); `QCode.evenFieldStabCode`.
* `EvenFieldStabCode.hat`, `rank`, `normalizer`, `codeSpace`, `projector`, `DistGE`,
  `distance`, `IsDegenerate`.
* `EvenFieldStabCode.IsTrue`, `hatF`, `rankF`, `numLogicalF` (Definition 8.7).
* `EvenFieldPauli.hermLift`: the lift `i^(tr (z · x)) X^x Z^z` of a symplectic vector, which
  squares to the identity.
* `EvenFieldStabCode.ofIsotropic`, `EvenFieldStabCode.ofIsotropicF`.
* `EvenFieldStabCode.ofCSS` (Theorem 8.7), `EvenFieldStabCode.polynomialCode` (Definition 8.9).

## Main statements

* `EvenFieldStabCode.commute`, `EvenFieldStabCode.card_eq`, `trace_form_eq_zero`.
* `EvenFieldStabCode.projector_eq_projMatrix`, `finrank_codeSpace_mul_card`,
  `finrank_codeSpace`: `dim T(S) * |S| = q ^ n`, `dim T(S) = 2 ^ (m n - r)`.
* `QCode.evenFieldStabCode`, `EvenFieldStabCode.evenFieldPauliStabilizer_codeSpace`:
  Proposition 8.5.
* `EvenFieldStabCode.toMatrix_mem_detectable_iff`, `distance_codeSpace`: Theorem 8.6 for
  `GF(2 ^ m)`.
* `EvenFieldStabCode.finrank_codeSpace_of_isTrue`: `dim T(S) = q ^ (n - r)`.
* `EvenFieldStabCode.exists_hat_eq`, `hat_ofIsotropic`, `hatF_ofIsotropicF`.
* `EvenFieldStabCode.distGE_iff_of_hat_eq`, `distance_eq_of_hat_eq`,
  `isDegenerate_iff_of_hat_eq`: the combinatorial data depend only on the symplectic image.
* `EvenFieldStabCode.numLogicalF_ofCSS_add`, `min_minDist_le_distance_ofCSS`,
  `hasParams_codeSpace_ofCSS`: Theorem 8.7 over `GF(2 ^ m)`.
* `EvenFieldStabCode.distance_polynomialCode`, `not_isDegenerate_polynomialCode`,
  `hasParams_codeSpace_polynomialCode`: Theorem 8.8 over `GF(2 ^ m)`.
-/

open Finset Matrix Module

noncomputable section

/-! ### Matrices, fixed spaces and the stabilizer of a subspace -/

namespace EvenFieldPauli

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix of a phase `i^a`. -/
theorem toMatrix_scalar (a : ZMod 4) :
    toMatrix (GenPauli.scalar a : EvenFieldPauli F ι) =
      Pauli.phaseChar a • (1 : Matrix (ι → F) (ι → F) ℂ) :=
  GenPauli.toMatrix_scalar _ a

/-- The adjoint of the matrix of a Pauli operator is the matrix of its inverse. -/
theorem conjTranspose_toMatrix (P : EvenFieldPauli F ι) : (toMatrix P)ᴴ = toMatrix P⁻¹ :=
  GenPauli.conjTranspose_toMatrix _ P

/-- The trace of a Pauli matrix over a field of characteristic two is zero unless the operator
is a phase `i^k`, in which case it is `|F| ^ n i^k`. -/
theorem trace_toMatrix (P : EvenFieldPauli F ι) :
    (toMatrix P).trace =
      if P.toSymp = 0 then
        (Fintype.card F : ℂ) ^ Fintype.card ι * Pauli.phaseChar P.phase else 0 :=
  GenPauli.trace_toMatrix _ (isPrimitive_phaseChar_trace F) P

/-- Exchanging two Pauli matrices costs the sign `(-1)^(tr (form P Q))`. -/
theorem toMatrix_mul_comm (P Q : EvenFieldPauli F ι) :
    toMatrix P * toMatrix Q =
      Pauli.phaseChar (F2.toPhase (Algebra.trace (ZMod 2) F (Symp.form P.toSymp Q.toSymp))) •
        (toMatrix Q * toMatrix P) :=
  GenPauli.toMatrix_mul_comm _ P Q

/-- The space of states fixed by every Pauli operator in the set `T`. -/
def fixedSpace (T : Set (EvenFieldPauli F ι)) : QCode (ι → F) where
  carrier := {ψ | ∀ P ∈ T, toMatrix P *ᵥ ψ = ψ}
  add_mem' := by
    intro a b ha hb P hP
    rw [Matrix.mulVec_add, ha P hP, hb P hP]
  zero_mem' := fun P _ => Matrix.mulVec_zero _
  smul_mem' := by
    intro c a ha P hP
    rw [Matrix.mulVec_smul, ha P hP]

theorem mem_fixedSpace {T : Set (EvenFieldPauli F ι)} {ψ : (ι → F) → ℂ} :
    ψ ∈ fixedSpace T ↔ ∀ P ∈ T, toMatrix P *ᵥ ψ = ψ :=
  Iff.rfl

theorem fixedSpace_anti {T T' : Set (EvenFieldPauli F ι)} (h : T ⊆ T') :
    fixedSpace T' ≤ fixedSpace T :=
  fun _ hψ P hP => hψ P (h hP)

/-- No nonzero state is fixed by a nontrivial phase `i^a I`. -/
theorem fixedSpace_eq_bot_of_scalar_mem {T : Set (EvenFieldPauli F ι)} {a : ZMod 4}
    (ha : a ≠ 0) (h : (GenPauli.scalar a : EvenFieldPauli F ι) ∈ T) : fixedSpace T = ⊥ := by
  refine eq_bot_iff.2 fun ψ hψ => ?_
  have h1 := hψ (GenPauli.scalar a) h
  rw [toMatrix_scalar, Matrix.smul_mulVec, Matrix.one_mulVec] at h1
  have hne : Pauli.phaseChar a ≠ 1 := fun h' =>
    ha (Pauli.phaseChar_injective (h'.trans (AddChar.map_zero_eq_one Pauli.phaseChar).symm))
  have hsub : (Pauli.phaseChar a - 1) • ψ = 0 := by
    rw [sub_smul, one_smul, h1, sub_self]
  exact (Submodule.mem_bot ℂ).2 ((smul_eq_zero.1 hsub).resolve_left (sub_ne_zero.2 hne))

/-- The Pauli matrices over `F` of weight at most `t` span the operators on at most `t`
registers. -/
theorem span_toMatrix_weight_le (t : ℕ) :
    Submodule.span ℂ (toMatrix '' {P : EvenFieldPauli F ι | P.weight ≤ t}) =
      ManyBody.weightAtMostOperators (fun _ : ι => F) t :=
  GenPauli.span_toMatrix_weight_le Pauli.phaseChar (isPrimitive_phaseChar_trace F) t

end EvenFieldPauli

namespace QCode

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A code on registers of dimension `2 ^ m` has distance at least `d` exactly when every Pauli
operator over `F` of weight less than `d` is detectable. -/
theorem distGE_iff_evenFieldPauli {Q : QCode (ι → F)} {d : ℕ} :
    DistGE (X := fun _ : ι => F) Q d ↔
      ∀ P : EvenFieldPauli F ι, P.weight < d → EvenFieldPauli.toMatrix P ∈ detectable Q := by
  cases d with
  | zero => exact ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ => distGE_zero Q⟩
  | succ d =>
    rw [distGE_succ_iff_siteErrors_le, ← EvenFieldPauli.span_toMatrix_weight_le,
      Submodule.span_le]
    constructor
    · intro h P hP
      exact h ⟨P, Nat.le_of_lt_succ hP, rfl⟩
    · rintro h _ ⟨P, hP, rfl⟩
      exact h P (Nat.lt_succ_of_le hP)

/-- The `GF(2 ^ m)` stabilizer `S(Q)` of a subspace `Q`: the Pauli operators over `F` fixing
every state of `Q` (Gottesman, Definition 8.6, eq. (8.50), p. 132). -/
def evenFieldPauliStabilizer (Q : QCode (ι → F)) : Subgroup (EvenFieldPauli F ι) where
  carrier := {P | ∀ ψ ∈ Q, EvenFieldPauli.toMatrix P *ᵥ ψ = ψ}
  mul_mem' := by
    intro P P' hP hP' ψ hψ
    rw [map_mul, ← Matrix.mulVec_mulVec, hP' ψ hψ, hP ψ hψ]
  one_mem' := by
    intro ψ _
    rw [map_one, Matrix.one_mulVec]
  inv_mem' := by
    intro P hP ψ hψ
    have h : EvenFieldPauli.toMatrix P⁻¹ *ᵥ (EvenFieldPauli.toMatrix P *ᵥ ψ) = ψ := by
      rw [Matrix.mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mulVec]
    rwa [hP ψ hψ] at h

theorem mem_evenFieldPauliStabilizer {Q : QCode (ι → F)} {P : EvenFieldPauli F ι} :
    P ∈ evenFieldPauliStabilizer Q ↔ ∀ ψ ∈ Q, EvenFieldPauli.toMatrix P *ᵥ ψ = ψ :=
  Iff.rfl

theorem le_fixedSpace_evenFieldPauliStabilizer (Q : QCode (ι → F)) :
    Q ≤ EvenFieldPauli.fixedSpace (evenFieldPauliStabilizer Q : Set (EvenFieldPauli F ι)) :=
  fun ψ hψ _ hP => hP ψ hψ

/-- A nontrivial phase stabilizes `Q` only if `Q = ⊥`. -/
theorem scalar_mem_evenFieldPauliStabilizer_iff {Q : QCode (ι → F)} {a : ZMod 4} (ha : a ≠ 0) :
    (GenPauli.scalar a : EvenFieldPauli F ι) ∈ evenFieldPauliStabilizer Q ↔ Q = ⊥ := by
  constructor
  · intro h
    exact eq_bot_iff.2 ((le_fixedSpace_evenFieldPauliStabilizer Q).trans
      (EvenFieldPauli.fixedSpace_eq_bot_of_scalar_mem ha h).le)
  · rintro rfl ψ hψ
    rw [(Submodule.mem_bot ℂ).1 hψ, Matrix.mulVec_zero]

end QCode

/-! ### `GF(2 ^ m)` stabilizers -/

/-- A `GF(2 ^ m)` stabilizer on the registers `ι` over a field `F` of characteristic two: a
subgroup of `EvenFieldPauli F ι` containing no nontrivial phase `i^a I` (Gottesman,
Definition 8.6, p. 132, for even `q`). Commutativity follows (`EvenFieldStabCode.commute`). -/
structure EvenFieldStabCode (F : Type*) [Field F] [Algebra (ZMod 2) F] (ι : Type*)
    [Fintype ι] where
  /-- The stabilizer, as a subgroup of the Pauli group over `F`. -/
  toSubgroup : Subgroup (EvenFieldPauli F ι)
  /-- The stabilizer contains no nontrivial phase. -/
  trivial_scalar : ∀ a : ZMod 4, (GenPauli.scalar a : EvenFieldPauli F ι) ∈ toSubgroup → a = 0

namespace QCode

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Gottesman Proposition 8.5, first part** (p. 133), for even `q`: the stabilizer `S(Q)` of
a nonzero subspace is a `GF(2 ^ m)` stabilizer. -/
def evenFieldStabCode (Q : QCode (ι → F)) (hQ : Q ≠ ⊥) : EvenFieldStabCode F ι where
  toSubgroup := evenFieldPauliStabilizer Q
  trivial_scalar a ha := by
    by_contra h0
    exact hQ ((scalar_mem_evenFieldPauliStabilizer_iff h0).1 ha)

end QCode

namespace EvenFieldStabCode

variable {F : Type*} [Field F] [Algebra (ZMod 2) F] {ι : Type*} [Fintype ι]

instance : SetLike (EvenFieldStabCode F ι) (EvenFieldPauli F ι) where
  coe S := S.toSubgroup
  coe_injective S T h := by
    cases S; cases T; congr; exact SetLike.coe_injective h

instance : SubgroupClass (EvenFieldStabCode F ι) (EvenFieldPauli F ι) where
  mul_mem {S} _ _ ha hb := S.toSubgroup.mul_mem ha hb
  one_mem S := S.toSubgroup.one_mem
  inv_mem {S} _ ha := S.toSubgroup.inv_mem ha

instance : PartialOrder (EvenFieldStabCode F ι) := .ofSetLike (EvenFieldStabCode F ι)

@[simp] theorem mem_toSubgroup {S : EvenFieldStabCode F ι} {P : EvenFieldPauli F ι} :
    P ∈ S.toSubgroup ↔ P ∈ S :=
  Iff.rfl

@[ext] theorem ext {S T : EvenFieldStabCode F ι} (h : ∀ P, P ∈ S ↔ P ∈ T) : S = T :=
  SetLike.ext h

theorem toSubgroup_injective :
    Function.Injective
      (toSubgroup : EvenFieldStabCode F ι → Subgroup (EvenFieldPauli F ι)) :=
  fun _ _ h =>
    SetLike.coe_injective
      (congrArg (fun H : Subgroup (EvenFieldPauli F ι) => (H : Set (EvenFieldPauli F ι))) h)

/-- The trivial stabilizer, whose code space is the whole Hilbert space. -/
instance : Bot (EvenFieldStabCode F ι) :=
  ⟨⟨⊥, fun _ ha => GenPauli.scalar_eq_one.1 (Subgroup.mem_bot.1 ha)⟩⟩

@[simp] theorem mem_bot {P : EvenFieldPauli F ι} : P ∈ (⊥ : EvenFieldStabCode F ι) ↔ P = 1 :=
  Subgroup.mem_bot

/-- The only element of a `GF(2 ^ m)` stabilizer with trivial symplectic vector is the
identity. -/
theorem eq_one_of_toSymp_eq_zero (S : EvenFieldStabCode F ι) {P : EvenFieldPauli F ι}
    (hP : P ∈ S) (h : P.toSymp = 0) : P = 1 := by
  have hsc := GenPauli.toSymp_eq_zero_iff.1 h
  have ha : P.phase = 0 := S.trivial_scalar P.phase (hsc ▸ hP)
  rw [hsc, ha, GenPauli.scalar_zero]

/-- A `GF(2 ^ m)` stabilizer is abelian: the commutator of two of its elements is the sign
`(-1)^(tr (form P Q))`, which must be trivial since `-I ∉ S` (Gottesman, Definition 8.6 and
Proposition 8.5, pp. 132-133). -/
theorem commute (S : EvenFieldStabCode F ι) {P Q : EvenFieldPauli F ι} (hP : P ∈ S)
    (hQ : Q ∈ S) : Commute P Q := by
  rw [GenPauli.commute_iff]
  apply S.trivial_scalar
  have hcomm : (GenPauli.scalar
      ((F2.toPhase.comp (Algebra.trace (ZMod 2) F).toAddMonoidHom)
        (Symp.form P.toSymp Q.toSymp)) : EvenFieldPauli F ι) = P * Q * (Q * P)⁻¹ := by
    rw [GenPauli.mul_eq_scalar_mul_mul P Q, mul_inv_cancel_right]
  rw [hcomm]
  exact mul_mem (mul_mem hP hQ) (inv_mem (mul_mem hQ hP))

/-- Two elements of a `GF(2 ^ m)` stabilizer with the same symplectic vector are equal. -/
theorem eq_of_toSymp_eq (S : EvenFieldStabCode F ι) {P Q : EvenFieldPauli F ι} (hP : P ∈ S)
    (hQ : Q ∈ S) (h : P.toSymp = Q.toSymp) : P = Q := by
  have h1 : (P⁻¹ * Q).toSymp = 0 := by
    rw [GenPauli.toSymp_mul, GenPauli.toSymp_inv, h, neg_add_cancel]
  exact inv_mul_eq_one.1 (S.eq_one_of_toSymp_eq_zero (mul_mem (inv_mem hP) hQ) h1)

/-! #### The symplectic image -/

/-- The symplectic image of a `GF(2 ^ m)` stabilizer, as a `GF(2)`-subspace of
`GF(q)^n × GF(q)^n`. -/
def hat (S : EvenFieldStabCode F ι) : Submodule (ZMod 2) (Symp ι F) :=
  AddSubgroup.toZModSubmodule 2 (GenPauli.toSympAddSubgroup S.toSubgroup)

theorem mem_hat {S : EvenFieldStabCode F ι} {v : Symp ι F} :
    v ∈ S.hat ↔ ∃ P ∈ S, P.toSymp = v :=
  Iff.rfl

theorem toSymp_mem_hat {S : EvenFieldStabCode F ι} {P : EvenFieldPauli F ι} (hP : P ∈ S) :
    P.toSymp ∈ S.hat :=
  ⟨P, hP, rfl⟩

/-- A Pauli operator has symplectic vector in `S.hat` iff it lies in `S` up to a phase. -/
theorem toSymp_mem_hat_iff {S : EvenFieldStabCode F ι} {P : EvenFieldPauli F ι} :
    P.toSymp ∈ S.hat ↔ ∃ a : ZMod 4, GenPauli.scalar a * P ∈ S := by
  constructor
  · rintro ⟨Q, hQ, h⟩
    obtain ⟨a, rfl⟩ := GenPauli.toSymp_eq_iff.1 h.symm
    exact ⟨a, hQ⟩
  · rintro ⟨a, ha⟩
    have h := toSymp_mem_hat ha
    rwa [GenPauli.toSymp_mul, GenPauli.toSymp_scalar, zero_add] at h

/-- The symplectic image of a `GF(2 ^ m)` stabilizer is isotropic for the trace form
(Gottesman, eq. (8.39), p. 130). -/
theorem trace_form_eq_zero (S : EvenFieldStabCode F ι) {v w : Symp ι F} (hv : v ∈ S.hat)
    (hw : w ∈ S.hat) : Algebra.trace (ZMod 2) F (Symp.form v w) = 0 := by
  obtain ⟨P, hP, rfl⟩ := hv
  obtain ⟨Q, hQ, rfl⟩ := hw
  exact EvenFieldPauli.commute_iff.1 (S.commute hP hQ)

theorem hat_mono {S T : EvenFieldStabCode F ι} (h : S ≤ T) : S.hat ≤ T.hat := by
  rintro _ ⟨P, hP, rfl⟩
  exact ⟨P, h hP, rfl⟩

/-- A stabilizer contained in another with the same symplectic image is equal to it. -/
theorem eq_of_le_of_hat_le {S T : EvenFieldStabCode F ι} (h : S ≤ T) (h' : T.hat ≤ S.hat) :
    S = T := by
  refine le_antisymm h fun P hP => ?_
  obtain ⟨Q, hQ, hQP⟩ := h' (toSymp_mem_hat hP)
  rwa [← T.eq_of_toSymp_eq (h hQ) hP hQP]

@[simp] theorem hat_bot : (⊥ : EvenFieldStabCode F ι).hat = ⊥ := by
  ext v
  rw [mem_hat, Submodule.mem_bot]
  constructor
  · rintro ⟨P, hP, rfl⟩
    rw [mem_bot.1 hP, GenPauli.toSymp_one]
  · rintro rfl
    exact ⟨1, one_mem _, GenPauli.toSymp_one⟩

/-- The number `r` of independent generators of a `GF(2 ^ m)` stabilizer, counted over `GF(2)`:
the `GF(2)`-dimension of its symplectic image. -/
noncomputable def rank (S : EvenFieldStabCode F ι) : ℕ :=
  Module.finrank (ZMod 2) S.hat

/-- The normalizer `N(S)`: the Pauli operators commuting with every element of `S`
(Gottesman, eq. (8.52), p. 132). -/
def normalizer (S : EvenFieldStabCode F ι) : Subgroup (EvenFieldPauli F ι) :=
  Subgroup.centralizer (S : Set (EvenFieldPauli F ι))

theorem mem_normalizer {S : EvenFieldStabCode F ι} {P : EvenFieldPauli F ι} :
    P ∈ S.normalizer ↔ ∀ Q ∈ S, Commute Q P :=
  Iff.rfl

/-- A `GF(2 ^ m)` stabilizer with `r` independent generators over `GF(2)` has `2 ^ r`
elements. -/
theorem card_eq [Finite F] (S : EvenFieldStabCode F ι) : Nat.card S = 2 ^ S.rank := by
  classical
  have e : S ≃ S.hat := Equiv.ofBijective (fun P => ⟨P.val.toSymp, toSymp_mem_hat P.property⟩)
    ⟨fun P Q h => Subtype.ext (S.eq_of_toSymp_eq P.property Q.property (congrArg Subtype.val h)),
      fun ⟨_, P, hP, h⟩ => ⟨⟨P, hP⟩, Subtype.ext h⟩⟩
  rw [Nat.card_congr e, Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod, rank]

theorem card_ne_zero [Finite F] (S : EvenFieldStabCode F ι) : (Nat.card S : ℂ) ≠ 0 := by
  rw [S.card_eq]
  exact_mod_cast (pow_pos two_pos S.rank).ne'

/-- `N(S)` corresponds to the orthogonal of `S.hat` for the trace form. -/
theorem mem_normalizer_iff_toSymp {S : EvenFieldStabCode F ι} {P : EvenFieldPauli F ι} :
    P ∈ S.normalizer ↔ P.toSymp ∈ Symp.traceDual 2 S.hat := by
  rw [mem_normalizer, Symp.mem_traceDual]
  constructor
  · rintro h _ ⟨Q, hQ, rfl⟩
    exact EvenFieldPauli.commute_iff.1 (h Q hQ)
  · intro h Q hQ
    exact EvenFieldPauli.commute_iff.2 (h _ (toSymp_mem_hat hQ))

theorem mem_normalizer_congr {S : EvenFieldStabCode F ι} {P Q : EvenFieldPauli F ι}
    (h : P.toSymp = Q.toSymp) : P ∈ S.normalizer ↔ Q ∈ S.normalizer := by
  rw [mem_normalizer_iff_toSymp, mem_normalizer_iff_toSymp, h]

theorem hat_le_traceDual (S : EvenFieldStabCode F ι) : S.hat ≤ Symp.traceDual 2 S.hat :=
  fun _ hv _ hw => S.trace_form_eq_zero hw hv

theorem le_normalizer (S : EvenFieldStabCode F ι) : S.toSubgroup ≤ S.normalizer :=
  fun _ hP _ hQ => S.commute hQ hP

variable [DecidableEq F]

/-- Combinatorial distance predicate: every element of `N(S)` of weight less than `d` lies in
`S` up to phase; weights count `q`-dimensional registers (Gottesman, text after Theorem 8.6,
p. 133). -/
def DistGE (S : EvenFieldStabCode F ι) (d : ℕ) : Prop :=
  ∀ P ∈ S.normalizer, P.weight < d → P.toSymp ∈ S.hat

/-- The combinatorial distance: the least weight of an element of `N(S)` outside `S` up to
phase, or `⊤` if there is none. -/
def distance (S : EvenFieldStabCode F ι) : ℕ∞ :=
  ⨅ v : {v : Symp ι F // v ∈ Symp.traceDual 2 S.hat ∧ v ∉ S.hat}, (Symp.weight v.val : ℕ∞)

theorem distGE_iff_symp {S : EvenFieldStabCode F ι} {d : ℕ} :
    S.DistGE d ↔ ∀ v ∈ Symp.traceDual 2 S.hat, Symp.weight v < d → v ∈ S.hat := by
  constructor
  · intro h v hv hw
    have h1 := h (GenPauli.ofSymp v)
      (mem_normalizer_iff_toSymp.2 (by rwa [GenPauli.toSymp_ofSymp]))
      (by rwa [GenPauli.weight_def, GenPauli.toSymp_ofSymp])
    rwa [GenPauli.toSymp_ofSymp] at h1
  · intro h P hP hw
    exact h _ (mem_normalizer_iff_toSymp.1 hP) hw

theorem le_distance_iff {S : EvenFieldStabCode F ι} {d : ℕ} :
    (d : ℕ∞) ≤ S.distance ↔ S.DistGE d := by
  rw [distance, le_iInf_iff, distGE_iff_symp]
  constructor
  · intro h v hv hw
    by_contra hn
    exact absurd (Nat.cast_le.1 (h ⟨v, hv, hn⟩)) (not_le.2 hw)
  · rintro h ⟨v, hv, hn⟩
    exact Nat.cast_le.2 (not_lt.1 fun hw => hn (h v hv hw))

/-- The distance is at most the weight of every element of the trace dual outside `S.hat`. -/
theorem distance_le_weight {S : EvenFieldStabCode F ι} {v : Symp ι F}
    (hv : v ∈ Symp.traceDual 2 S.hat) (hn : v ∉ S.hat) : S.distance ≤ Symp.weight v :=
  iInf_le (fun v : {v : Symp ι F // v ∈ Symp.traceDual 2 S.hat ∧ v ∉ S.hat} =>
    (Symp.weight v.val : ℕ∞)) ⟨v, hv, hn⟩

/-- A `GF(2 ^ m)` stabilizer is degenerate when it contains a nonidentity element of weight
below its distance. -/
def IsDegenerate (S : EvenFieldStabCode F ι) : Prop :=
  ∃ P ∈ S, P ≠ 1 ∧ (P.weight : ℕ∞) < S.distance

section Hilbert

variable [Fintype F] [DecidableEq ι]

/-- The code space `T(S)` of a `GF(2 ^ m)` stabilizer: the states fixed by all its elements
(Gottesman, eq. (8.51), p. 132). -/
def codeSpace (S : EvenFieldStabCode F ι) : QCode (ι → F) :=
  EvenFieldPauli.fixedSpace (S : Set (EvenFieldPauli F ι))

theorem mem_codeSpace {S : EvenFieldStabCode F ι} {ψ : (ι → F) → ℂ} :
    ψ ∈ S.codeSpace ↔ ∀ P ∈ S, EvenFieldPauli.toMatrix P *ᵥ ψ = ψ :=
  Iff.rfl

theorem codeSpace_anti {S T : EvenFieldStabCode F ι} (h : S ≤ T) :
    T.codeSpace ≤ S.codeSpace :=
  EvenFieldPauli.fixedSpace_anti h

@[simp] theorem codeSpace_bot : (⊥ : EvenFieldStabCode F ι).codeSpace = ⊤ := by
  refine eq_top_iff.2 fun ψ _ P hP => ?_
  rw [mem_bot.1 hP, map_one, Matrix.one_mulVec]

open Classical in
/-- The group average of the matrices of a `GF(2 ^ m)` stabilizer (Gottesman, eq. (8.54),
p. 132). -/
def projector (S : EvenFieldStabCode F ι) : Matrix (ι → F) (ι → F) ℂ :=
  (Nat.card S : ℂ)⁻¹ • ∑ P ∈ Finset.univ.filter (· ∈ S), EvenFieldPauli.toMatrix P

private theorem eq_projMatrix_of_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Submodule ℂ (n → ℂ)} {P : Matrix n n ℂ} (hH : P.IsHermitian)
    (hmem : ∀ ψ, P *ᵥ ψ ∈ Q) (hfix : ∀ ψ ∈ Q, P *ᵥ ψ = ψ) :
    P = Q.projMatrix := by
  apply Matrix.mulVecLin_injective
  refine LinearMap.ext fun φ => ?_
  simp only [Matrix.mulVecLin_apply]
  refine Matrix.eq_of_forall_star_dotProduct_eq (hmem φ) (Q.projMatrix_mulVec_mem φ)
    fun ψ hψ => ?_
  rw [Matrix.star_dotProduct_mulVec, hH.eq, hfix ψ hψ, Q.star_dotProduct_projMatrix_mulVec hψ]

/-- The group average of a `GF(2 ^ m)` stabilizer is the orthogonal projector onto its code
space (Gottesman, eq. (8.54), p. 132). -/
theorem projector_eq_projMatrix (S : EvenFieldStabCode F ι) :
    S.projector = S.codeSpace.projMatrix := by
  classical
  have hcard_eq : (Finset.univ.filter (· ∈ S)).card = Nat.card S := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine eq_projMatrix_of_isHermitian ?_ ?_ ?_
  · rw [projector, Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
    have hstar : star ((Nat.card S : ℂ)⁻¹) = (Nat.card S : ℂ)⁻¹ := by simp
    rw [hstar]
    refine congrArg _ (Finset.sum_bij (fun P _ => P⁻¹) ?_ ?_ ?_ ?_)
    · intro P hP
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, inv_mem (Finset.mem_filter.1 hP).2⟩
    · intro _ _ _ _ h
      exact inv_injective h
    · intro R hR
      exact ⟨R⁻¹, Finset.mem_filter.2 ⟨Finset.mem_univ _, inv_mem (Finset.mem_filter.1 hR).2⟩,
        inv_inv R⟩
    · intro P _
      exact EvenFieldPauli.conjTranspose_toMatrix P
  · intro ψ Q hQ
    have hmul : EvenFieldPauli.toMatrix Q * S.projector = S.projector := by
      rw [projector, Matrix.mul_smul, Matrix.mul_sum]
      congr 1
      refine Finset.sum_bij (fun P _ => Q * P) ?_ ?_ ?_ ?_
      · intro P hP
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, mul_mem hQ (Finset.mem_filter.1 hP).2⟩
      · intro _ _ _ _ h
        exact mul_left_cancel h
      · intro R hR
        exact ⟨Q⁻¹ * R, Finset.mem_filter.2
          ⟨Finset.mem_univ _, mul_mem (inv_mem hQ) (Finset.mem_filter.1 hR).2⟩, by simp⟩
      · intro P _
        rw [map_mul]
    rw [Matrix.mulVec_mulVec, hmul]
  · intro ψ hψ
    rw [projector, Matrix.smul_mulVec, Matrix.sum_mulVec]
    have hsum : ∑ P ∈ Finset.univ.filter (· ∈ S), EvenFieldPauli.toMatrix P *ᵥ ψ =
        (Nat.card S : ℂ) • ψ := by
      calc ∑ P ∈ Finset.univ.filter (· ∈ S), EvenFieldPauli.toMatrix P *ᵥ ψ
          = ∑ _P ∈ Finset.univ.filter (· ∈ S), ψ :=
            Finset.sum_congr rfl fun P hP => hψ P (Finset.mem_filter.1 hP).2
        _ = (Finset.univ.filter (· ∈ S)).card • ψ := Finset.sum_const _
        _ = (Nat.card S : ℂ) • ψ := by rw [hcard_eq, Nat.cast_smul_eq_nsmul]
    rw [hsum, smul_smul, inv_mul_cancel₀ S.card_ne_zero, one_smul]

/-- **Dimension of the code space**: `dim T(S) * |S| = q ^ n` (Gottesman, Proposition 8.5 and
the discussion after Theorem 8.6, pp. 132-133, for even `q`). -/
theorem finrank_codeSpace_mul_card (S : EvenFieldStabCode F ι) :
    Module.finrank ℂ S.codeSpace * Nat.card S = Fintype.card F ^ Fintype.card ι := by
  classical
  have htr := congrArg Matrix.trace S.projector_eq_projMatrix
  rw [Submodule.trace_projMatrix, projector, Matrix.trace_smul, smul_eq_mul, Matrix.trace_sum]
    at htr
  have hsum : ∑ P ∈ Finset.univ.filter (· ∈ S), (EvenFieldPauli.toMatrix P).trace =
      (Fintype.card F : ℂ) ^ Fintype.card ι := by
    rw [Finset.sum_eq_single (1 : EvenFieldPauli F ι)]
    · rw [map_one, Matrix.trace_one, Fintype.card_fun, Nat.cast_pow]
    · intro P hP hP1
      rw [EvenFieldPauli.trace_toMatrix, ite_eq_right]
      intro h0
      exact hP1 (S.eq_one_of_toSymp_eq_zero (Finset.mem_filter.1 hP).2 h0)
    · intro h1
      exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, one_mem S⟩) h1
  rw [hsum] at htr
  have hmul : (Module.finrank ℂ S.codeSpace : ℂ) * (Nat.card S : ℂ) =
      (Fintype.card F : ℂ) ^ Fintype.card ι := by
    rw [← htr, mul_comm ((Nat.card S : ℂ)⁻¹), mul_assoc, inv_mul_cancel₀ S.card_ne_zero,
      mul_one]
  exact_mod_cast hmul

/-- The code space of a `GF(2 ^ m)` stabilizer is nonzero. -/
theorem codeSpace_ne_bot (S : EvenFieldStabCode F ι) : S.codeSpace ≠ ⊥ := by
  intro h
  have h1 := S.finrank_codeSpace_mul_card
  rw [h, finrank_bot, zero_mul] at h1
  exact (pow_pos Fintype.card_pos _).ne h1

/-- The dimension of the code space in units of `2`: if `|F| = 2 ^ m`, then
`dim T(S) = 2 ^ (m n - r)` and `r ≤ m n` (Gottesman, discussion after Theorem 8.6, p. 133). -/
theorem finrank_codeSpace (S : EvenFieldStabCode F ι) :
    S.rank ≤ Module.finrank (ZMod 2) F * Fintype.card ι ∧
      Module.finrank ℂ S.codeSpace =
        2 ^ (Module.finrank (ZMod 2) F * Fintype.card ι - S.rank) := by
  have h := S.finrank_codeSpace_mul_card
  rw [S.card_eq, ← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod 2),
    Nat.card_zmod, ← pow_mul] at h
  have hdvd : 2 ^ S.rank ∣ 2 ^ (Module.finrank (ZMod 2) F * Fintype.card ι) :=
    ⟨_, by rw [← h, mul_comm]⟩
  have hle := (Nat.pow_dvd_pow_iff_le_right one_lt_two).1 hdvd
  refine ⟨hle, ?_⟩
  rw [← Nat.sub_add_cancel hle, pow_add] at h
  exact Nat.eq_of_mul_eq_mul_right (pow_pos two_pos _) h

/-- **Gottesman Proposition 8.5, second part** (p. 133), for even `q`: the stabilizer of the
code space of a `GF(2 ^ m)` stabilizer is the stabilizer itself, `S(T(S)) = S`. -/
theorem evenFieldPauliStabilizer_codeSpace (S : EvenFieldStabCode F ι) :
    QCode.evenFieldPauliStabilizer S.codeSpace = S.toSubgroup := by
  classical
  let S' : EvenFieldStabCode F ι := QCode.evenFieldStabCode S.codeSpace S.codeSpace_ne_bot
  have hle : S.toSubgroup ≤ S'.toSubgroup := fun P hP ψ hψ => hψ P hP
  have hcs : S'.codeSpace = S.codeSpace :=
    le_antisymm (codeSpace_anti hle) (QCode.le_fixedSpace_evenFieldPauliStabilizer S.codeSpace)
  have hcard : Nat.card S'.toSubgroup = Nat.card S.toSubgroup := by
    have h1 := S.finrank_codeSpace_mul_card
    have h2 := S'.finrank_codeSpace_mul_card
    rw [hcs] at h2
    have hpos : 0 < Module.finrank ℂ S.codeSpace :=
      Nat.pos_of_ne_zero fun h0 => S.codeSpace_ne_bot (Submodule.finrank_eq_zero.1 h0)
    exact Nat.eq_of_mul_eq_mul_left hpos (h2.trans h1.symm)
  exact (Subgroup.eq_of_le_of_card_ge hle hcard.le).symm

/-- A `GF(2 ^ m)` stabilizer is determined by its code space. -/
theorem codeSpace_injective :
    Function.Injective (codeSpace : EvenFieldStabCode F ι → QCode (ι → F)) := fun S T h =>
  toSubgroup_injective (by
    rw [← evenFieldPauliStabilizer_codeSpace S, h, evenFieldPauliStabilizer_codeSpace])

/-- Elements of the normalizer preserve the code space. -/
theorem toMatrix_mulVec_mem_codeSpace {S : EvenFieldStabCode F ι} {N : EvenFieldPauli F ι}
    (hN : N ∈ S.normalizer) {ψ : (ι → F) → ℂ} (hψ : ψ ∈ S.codeSpace) :
    EvenFieldPauli.toMatrix N *ᵥ ψ ∈ S.codeSpace := by
  intro Q hQ
  rw [Matrix.mulVec_mulVec, (GenPauli.toMatrix_commute Pauli.phaseChar (hN Q hQ)).eq,
    ← Matrix.mulVec_mulVec, hψ Q hQ]

/-- **Detectable Pauli errors** of a `GF(2 ^ m)` stabilizer code: a Pauli operator is
detectable by `T(S)` exactly when it lies outside `N(S)` or in `S` up to phase (Gottesman,
Theorem 8.6 and the discussion of prime-power dimensions after it, pp. 132-133). -/
theorem toMatrix_mem_detectable_iff {S : EvenFieldStabCode F ι} {P : EvenFieldPauli F ι} :
    EvenFieldPauli.toMatrix P ∈ QCode.detectable S.codeSpace ↔
      (P ∈ S.normalizer → P.toSymp ∈ S.hat) := by
  classical
  constructor
  · rintro ⟨c, hc⟩ hP
    have hact : ∀ φ ∈ S.codeSpace, EvenFieldPauli.toMatrix P *ᵥ φ = c • φ := fun φ hφ =>
      Matrix.eq_of_forall_star_dotProduct_eq (toMatrix_mulVec_mem_codeSpace hP hφ)
        (S.codeSpace.smul_mem c hφ) fun ψ hψ => by
          rw [hc ψ hψ φ hφ, dotProduct_smul, smul_eq_mul]
    have hc_ne : c ≠ 0 := by
      intro hc0
      obtain ⟨ψ₀, hψ₀, hψ₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot S.codeSpace_ne_bot
      have h0 : EvenFieldPauli.toMatrix P *ᵥ ψ₀ = 0 := by rw [hact ψ₀ hψ₀, hc0, zero_smul]
      have h1 : ψ₀ = 0 := by
        calc ψ₀ = EvenFieldPauli.toMatrix (P⁻¹ * P) *ᵥ ψ₀ := by
              rw [inv_mul_cancel, map_one, one_mulVec]
          _ = EvenFieldPauli.toMatrix P⁻¹ *ᵥ (EvenFieldPauli.toMatrix P *ᵥ ψ₀) := by
              rw [map_mul, ← Matrix.mulVec_mulVec]
          _ = 0 := by rw [h0, Matrix.mulVec_zero]
      exact hψ₀_ne h1
    have hmul : EvenFieldPauli.toMatrix P * S.projector = c • S.projector := by
      apply Matrix.mulVecLin_injective
      refine LinearMap.ext fun ψ => ?_
      simp only [Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec]
      exact hact _ (S.projector_eq_projMatrix ▸ S.codeSpace.projMatrix_mulVec_mem ψ)
    by_contra hnot
    have htr := congrArg Matrix.trace hmul
    rw [Matrix.trace_smul, smul_eq_mul] at htr
    conv_rhs at htr => rw [S.projector_eq_projMatrix, Submodule.trace_projMatrix]
    have htr0 : (EvenFieldPauli.toMatrix P * S.projector).trace = 0 := by
      rw [projector, Matrix.mul_smul, Matrix.mul_sum, Matrix.trace_smul, smul_eq_mul,
        Matrix.trace_sum]
      have hsum0 : ∑ Q ∈ Finset.univ.filter (· ∈ S),
          (EvenFieldPauli.toMatrix P * EvenFieldPauli.toMatrix Q).trace = 0 := by
        refine Finset.sum_eq_zero fun Q hQ => ?_
        rw [← map_mul, EvenFieldPauli.trace_toMatrix, ite_eq_right]
        intro hsymp
        have hP_eq : P.toSymp = Q⁻¹.toSymp := by
          rw [GenPauli.toSymp_mul] at hsymp
          rw [GenPauli.toSymp_inv]
          exact eq_neg_of_add_eq_zero_left hsymp
        exact hnot (hP_eq ▸ toSymp_mem_hat (inv_mem (Finset.mem_filter.1 hQ).2))
      rw [hsum0, mul_zero]
    rw [htr0] at htr
    have hdim : (Module.finrank ℂ S.codeSpace : ℂ) ≠ 0 := by
      rw [Nat.cast_ne_zero]
      exact fun h0 => S.codeSpace_ne_bot (Submodule.finrank_eq_zero.1 h0)
    exact mul_ne_zero hc_ne hdim htr.symm
  · intro h
    by_cases hP : P ∈ S.normalizer
    · obtain ⟨a, ha⟩ := toSymp_mem_hat_iff.1 (h hP)
      refine ⟨Pauli.phaseChar (-a), fun ψ _ φ hφ => ?_⟩
      have hPa : P = GenPauli.scalar (-a) * (GenPauli.scalar a * P) := by
        rw [← mul_assoc, ← GenPauli.scalar_add, neg_add_cancel, GenPauli.scalar_zero, one_mul]
      rw [hPa, map_mul, EvenFieldPauli.toMatrix_scalar, Matrix.smul_mul, Matrix.one_mul,
        Matrix.smul_mulVec, hφ _ ha, dotProduct_smul, smul_eq_mul]
    · rw [mem_normalizer] at hP
      push Not at hP
      obtain ⟨Q, hQ, hnc⟩ := hP
      have hform : Algebra.trace (ZMod 2) F (Symp.form Q.toSymp P.toSymp) ≠ 0 :=
        mt EvenFieldPauli.commute_iff.2 hnc
      set ω : ℂ := Pauli.phaseChar
        (F2.toPhase (Algebra.trace (ZMod 2) F (Symp.form Q.toSymp P.toSymp)))
      have hω_ne : ω ≠ 1 := fun h1 =>
        hform (F2.toPhase_eq_zero.1 (Pauli.phaseChar_injective
          (h1.trans (AddChar.map_zero_eq_one Pauli.phaseChar).symm)))
      refine ⟨0, fun ψ hψ φ hφ => ?_⟩
      rw [zero_mul]
      have hQpsi : (EvenFieldPauli.toMatrix Q)ᴴ *ᵥ ψ = ψ := by
        rw [EvenFieldPauli.conjTranspose_toMatrix]
        exact hψ Q⁻¹ (inv_mem hQ)
      have heq : star ψ ⬝ᵥ (EvenFieldPauli.toMatrix P *ᵥ φ) =
          ω * (star ψ ⬝ᵥ (EvenFieldPauli.toMatrix P *ᵥ φ)) := by
        calc star ψ ⬝ᵥ (EvenFieldPauli.toMatrix P *ᵥ φ)
            = star ((EvenFieldPauli.toMatrix Q)ᴴ *ᵥ ψ) ⬝ᵥ
                (EvenFieldPauli.toMatrix P *ᵥ φ) := by rw [hQpsi]
          _ = star ψ ⬝ᵥ (EvenFieldPauli.toMatrix Q *ᵥ (EvenFieldPauli.toMatrix P *ᵥ φ)) :=
                (Matrix.star_dotProduct_mulVec _ _ _).symm
          _ = star ψ ⬝ᵥ ((EvenFieldPauli.toMatrix Q * EvenFieldPauli.toMatrix P) *ᵥ φ) := by
                rw [Matrix.mulVec_mulVec]
          _ = star ψ ⬝ᵥ ((ω • (EvenFieldPauli.toMatrix P * EvenFieldPauli.toMatrix Q)) *ᵥ φ) := by
                rw [EvenFieldPauli.toMatrix_mul_comm]
          _ = ω * (star ψ ⬝ᵥ (EvenFieldPauli.toMatrix P *ᵥ
                (EvenFieldPauli.toMatrix Q *ᵥ φ))) := by
                rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, dotProduct_smul, smul_eq_mul]
          _ = ω * (star ψ ⬝ᵥ (EvenFieldPauli.toMatrix P *ᵥ φ)) := by rw [hφ Q hQ]
      have hsub : (ω - 1) * (star ψ ⬝ᵥ (EvenFieldPauli.toMatrix P *ᵥ φ)) = 0 := by
        rw [sub_mul, one_mul, ← heq, sub_self]
      exact (mul_eq_zero.1 hsub).resolve_left (sub_ne_zero.2 hω_ne)

/-- The Hilbert-space distance predicate of `T(S)` agrees with `S.DistGE`. -/
theorem distGE_codeSpace_iff {S : EvenFieldStabCode F ι} {d : ℕ} :
    QCode.DistGE (X := fun _ : ι => F) S.codeSpace d ↔ S.DistGE d := by
  rw [QCode.distGE_iff_evenFieldPauli]
  exact forall_congr' fun _ => ⟨fun h hP hw => toMatrix_mem_detectable_iff.1 (h hw) hP,
    fun h hw => toMatrix_mem_detectable_iff.2 fun hP => h hP hw⟩

/-- **The distance of a `GF(2 ^ m)` stabilizer code** (Gottesman, Theorem 8.6 and the
discussion after it, pp. 132-133): the Hilbert-space distance of `T(S)` on `q`-dimensional
registers is the least weight of an element of `N(S)` outside `S` up to phase. -/
theorem distance_codeSpace (S : EvenFieldStabCode F ι) :
    QCode.distance (X := fun _ : ι => F) S.codeSpace = S.distance := by
  refine le_antisymm (ENat.forall_natCast_le_iff_le.1 fun d hd => ?_)
    (ENat.forall_natCast_le_iff_le.1 fun d hd => ?_)
  · exact le_distance_iff.2 (distGE_codeSpace_iff.1 (QCode.le_distance_iff.1 hd))
  · exact QCode.le_distance_iff.2 (distGE_codeSpace_iff.2 (le_distance_iff.1 hd))

end Hilbert

omit [DecidableEq F] in
/-- The number of `GF(2)`-generators of a `GF(2 ^ m)` stabilizer is at most `m n`. -/
theorem rank_le [Finite F] (S : EvenFieldStabCode F ι) :
    S.rank ≤ Module.finrank (ZMod 2) F * Fintype.card ι := by
  classical
  cases nonempty_fintype F
  exact S.finrank_codeSpace.1

end EvenFieldStabCode

/-! ### True `GF(2 ^ m)` stabilizers (Definition 8.7) -/

namespace EvenFieldStabCode

variable {F : Type*} [Field F] [Algebra (ZMod 2) F] {ι : Type*} [Fintype ι]

/-- A `GF(2 ^ m)` stabilizer is **true** when its symplectic image is closed under
multiplication by the scalars of `GF(q)` (Gottesman, Definition 8.7, p. 133). -/
def IsTrue (S : EvenFieldStabCode F ι) : Prop :=
  ∀ v ∈ S.hat, ∀ c : F, c • v ∈ S.hat

/-- The symplectic image of a true stabilizer, as a `GF(q)`-subspace. -/
def hatF (S : EvenFieldStabCode F ι) (hS : S.IsTrue) : Submodule F (Symp ι F) where
  carrier := S.hat
  add_mem' := S.hat.add_mem
  zero_mem' := S.hat.zero_mem
  smul_mem' c v hv := hS v hv c

theorem mem_hatF {S : EvenFieldStabCode F ι} {hS : S.IsTrue} {v : Symp ι F} :
    v ∈ S.hatF hS ↔ v ∈ S.hat :=
  Iff.rfl

theorem restrictScalars_hatF (S : EvenFieldStabCode F ι) (hS : S.IsTrue) :
    (S.hatF hS).restrictScalars (ZMod 2) = S.hat :=
  rfl

/-- The number of independent generators of a true stabilizer counted over `GF(q)`. -/
def rankF (S : EvenFieldStabCode F ι) (hS : S.IsTrue) : ℕ :=
  Module.finrank F (S.hatF hS)

/-- The number `n - r` of encoded `q`-dimensional registers of a true stabilizer. -/
def numLogicalF (S : EvenFieldStabCode F ι) (hS : S.IsTrue) : ℕ :=
  Fintype.card ι - S.rankF hS

variable [Finite F]

/-- The symplectic image of a true stabilizer is isotropic for the `GF(q)` symplectic form
(Gottesman, Definition 8.7 and the remark after Theorem 8.7, pp. 133 and 136). -/
theorem isIsotropic_hatF (S : EvenFieldStabCode F ι) (hS : S.IsTrue) :
    Symp.IsIsotropic (S.hatF hS) :=
  (Symp.restrictScalars_le_traceDual_iff (p := 2) _).1 fun _ hv _ hw =>
    S.trace_form_eq_zero hw hv

/-- For a true stabilizer, the symplectic image of the normalizer is the `GF(q)` symplectic
dual of the image of `S`. -/
theorem traceDual_hat_of_isTrue (S : EvenFieldStabCode F ι) (hS : S.IsTrue) :
    Symp.traceDual 2 S.hat = (Symp.dual (S.hatF hS)).restrictScalars (ZMod 2) := by
  rw [← restrictScalars_hatF S hS, Symp.traceDual_restrictScalars]

/-- `r = m r_q`: the `GF(2)`-rank of a true stabilizer is `m = [GF(q) : GF(2)]` times its
`GF(q)`-rank (Gottesman, discussion after Theorem 8.6, p. 133). -/
theorem rank_eq_mul_rankF (S : EvenFieldStabCode F ι) (hS : S.IsTrue) :
    S.rank = Module.finrank (ZMod 2) F * S.rankF hS := by
  let e : (S.hatF hS).restrictScalars (ZMod 2) ≃ₗ[ZMod 2] S.hatF hS :=
    { AddEquiv.refl _ with map_smul' := fun _ _ => rfl }
  rw [rank, rankF, ← restrictScalars_hatF S hS, e.finrank_eq, Module.finrank_mul_finrank]

/-- A true stabilizer has at most `n` generators over `GF(q)`. -/
theorem rankF_le (S : EvenFieldStabCode F ι) (hS : S.IsTrue) :
    S.rankF hS ≤ Fintype.card ι := by
  have h := S.rank_le
  rw [S.rank_eq_mul_rankF hS] at h
  exact Nat.le_of_mul_le_mul_left h Module.finrank_pos

theorem rankF_add_numLogicalF (S : EvenFieldStabCode F ι) (hS : S.IsTrue) :
    S.rankF hS + S.numLogicalF hS = Fintype.card ι :=
  Nat.add_sub_cancel' (S.rankF_le hS)

/-- **Dimension of a true `GF(2 ^ m)` stabilizer code** (Gottesman, Definition 8.7 and the
discussion after Theorem 8.6, p. 133): a true stabilizer with `r` generators over `GF(q)` on
`n` registers encodes `k = n - r` registers, `dim T(S) = q ^ (n - r)`. -/
theorem finrank_codeSpace_of_isTrue [Fintype F] [DecidableEq F] [DecidableEq ι]
    (S : EvenFieldStabCode F ι) (hS : S.IsTrue) :
    Module.finrank ℂ S.codeSpace = Fintype.card F ^ S.numLogicalF hS := by
  have hq : Fintype.card F = 2 ^ Module.finrank (ZMod 2) F := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  rw [S.finrank_codeSpace.2, S.rank_eq_mul_rankF hS, ← Nat.mul_sub, pow_mul, hq]
  rfl

end EvenFieldStabCode

/-! ### Stabilizers from isotropic subspaces -/

namespace EvenFieldPauli

variable {F : Type*} [Field F] [Algebra (ZMod 2) F] {ι : Type*} [Fintype ι]

/-- In characteristic two every element is its own negative. -/
theorem add_self_eq_zero (a : F) : a + a = 0 := by
  rw [← two_mul, show (2 : F) = algebraMap (ZMod 2) F 2 from (map_ofNat _ 2).symm,
    show (2 : ZMod 2) = 0 from rfl, map_zero, zero_mul]

/-- The lift of a bit to a phase exponent: `0 ↦ 0`, `1 ↦ 1`. -/
def bitToPhase (t : ZMod 2) : ZMod 4 := (t.val : ZMod 4)

theorem bitToPhase_add_bitToPhase_add_toPhase (t : ZMod 2) :
    bitToPhase t + bitToPhase t + F2.toPhase t = 0 := by
  revert t
  decide

/-- The Pauli operator `i^(tr (z · x)) X^x Z^z` attached to a symplectic vector `(x | z)`: the
choice of phase making it square to the identity (`hermLift_mul_self`). -/
def hermLift (v : Symp ι F) : EvenFieldPauli F ι :=
  ⟨Symp.x v, Symp.z v, bitToPhase (Algebra.trace (ZMod 2) F (Symp.z v ⬝ᵥ Symp.x v))⟩

@[simp] theorem toSymp_hermLift (v : Symp ι F) : (hermLift v).toSymp = v :=
  Symp.mk_x_z v

/-- The lift `i^(tr (z · x)) X^x Z^z` squares to the identity. -/
theorem hermLift_mul_self (v : Symp ι F) : hermLift v * hermLift v = 1 := by
  ext1
  · change Symp.x v + Symp.x v = 0
    funext j
    exact add_self_eq_zero (Symp.x v j)
  · change Symp.z v + Symp.z v = 0
    funext j
    exact add_self_eq_zero (Symp.z v j)
  · exact bitToPhase_add_bitToPhase_add_toPhase _

/-- The Pauli operators squaring to the identity whose symplectic vectors lie in an isotropic
subspace `W` form a subgroup: they commute, so products of involutions are involutions. -/
def involutions (W : Submodule (ZMod 2) (Symp ι F)) (hW : W ≤ Symp.traceDual 2 W) :
    Subgroup (EvenFieldPauli F ι) where
  carrier := {P | P.toSymp ∈ W ∧ P * P = 1}
  mul_mem' := by
    rintro P Q ⟨hP, hP2⟩ ⟨hQ, hQ2⟩
    refine ⟨?_, ?_⟩
    · rw [GenPauli.toSymp_mul]
      exact W.add_mem hP hQ
    · have hc : Commute P Q := commute_iff.2 (hW hQ _ hP)
      rw [mul_assoc, ← mul_assoc Q, ← hc.eq, mul_assoc, hQ2, mul_one, hP2]
  one_mem' := ⟨by rw [GenPauli.toSymp_one]; exact W.zero_mem, one_mul 1⟩
  inv_mem' := by
    rintro P ⟨hP, hP2⟩
    rw [inv_eq_of_mul_eq_one_right hP2]
    exact ⟨hP, hP2⟩

theorem mem_involutions {W : Submodule (ZMod 2) (Symp ι F)} {hW : W ≤ Symp.traceDual 2 W}
    {P : EvenFieldPauli F ι} : P ∈ involutions W hW ↔ P.toSymp ∈ W ∧ P * P = 1 :=
  Iff.rfl

theorem commute_of_mem_involutions {W : Submodule (ZMod 2) (Symp ι F)}
    {hW : W ≤ Symp.traceDual 2 W} {P Q : EvenFieldPauli F ι} (hP : P ∈ involutions W hW)
    (hQ : Q ∈ involutions W hW) : Commute P Q :=
  commute_iff.2 (hW hQ.1 _ hP.1)

end EvenFieldPauli

namespace EvenFieldStabCode

open EvenFieldPauli

variable {F : Type*} [Field F] [Algebra (ZMod 2) F] {ι : Type*} [Fintype ι]

/-- **Every isotropic subspace is the image of a stabilizer.** For every `GF(2)`-subspace `W` of
`GF(q)^n × GF(q)^n` isotropic for the trace form there is a `GF(2 ^ m)` stabilizer with
symplectic image `W` (Gottesman, Section 8.2.1, for even `q`).

In characteristic two there is no canonical choice of phases as in odd characteristic (the Weyl
operators need `2⁻¹`). The involutions above `W` form an elementary abelian `2`-group `H`, a
vector space over `GF(2)`, in which the operators above `0` form the line `{I, -I}`; a
complement of this line is a stabilizer, and it maps onto `W` since every vector of `W` has a
lift in `H` (`EvenFieldPauli.hermLift`). -/
theorem exists_hat_eq (W : Submodule (ZMod 2) (Symp ι F)) (hW : W ≤ Symp.traceDual 2 W) :
    ∃ S : EvenFieldStabCode F ι, S.hat = W := by
  classical
  set H := involutions W hW
  let : CommGroup H :=
    { (inferInstance : Group H) with
      mul_comm := fun a b => Subtype.ext (commute_of_mem_involutions a.property b.property).eq }
  let : Module (ZMod 2) (Additive H) := AddCommGroup.zmodModule fun x => by
    rw [two_nsmul]
    change Additive.ofMul (x.toMul * x.toMul) = Additive.ofMul 1
    exact congrArg Additive.ofMul (Subtype.ext x.toMul.property.2)
  let f0 : Additive H →+ Symp ι F :=
    { toFun := fun a => (a.toMul : EvenFieldPauli F ι).toSymp
      map_zero' := GenPauli.toSymp_one
      map_add' := fun a b => GenPauli.toSymp_mul _ _ }
  let f : Additive H →ₗ[ZMod 2] Symp ι F := f0.toZModLinearMap 2
  have hf : ∀ a, f a = (a.toMul : EvenFieldPauli F ι).toSymp := fun _ => rfl
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.ker f)
  let T : Subgroup (EvenFieldPauli F ι) :=
    (AddSubgroup.toSubgroup C.toAddSubgroup).map H.subtype
  have hmemT : ∀ P, P ∈ T ↔ ∃ x : H, Additive.ofMul x ∈ C ∧ (x : EvenFieldPauli F ι) = P :=
    fun P => Iff.rfl
  refine ⟨⟨T, fun a ha => ?_⟩, ?_⟩
  · obtain ⟨x, hxC, hx⟩ := (hmemT _).1 ha
    have hxK : Additive.ofMul x ∈ LinearMap.ker f := by
      rw [LinearMap.mem_ker, hf]
      change (x : EvenFieldPauli F ι).toSymp = 0
      rw [hx, GenPauli.toSymp_scalar]
    have h0 : Additive.ofMul x = 0 := by
      have := hC.inf_eq_bot
      exact (Submodule.mem_bot (ZMod 2)).1 (this ▸ Submodule.mem_inf.2 ⟨hxK, hxC⟩)
    have h1 : x = 1 := Additive.ofMul.injective h0
    rw [h1] at hx
    exact GenPauli.scalar_eq_one.1 hx.symm
  · ext v
    constructor
    · rintro ⟨P, hP, rfl⟩
      obtain ⟨x, -, rfl⟩ := (hmemT P).1 hP
      exact x.property.1
    · intro hv
      let h : H := ⟨hermLift v, by rw [mem_involutions, toSymp_hermLift]; exact
        ⟨hv, hermLift_mul_self v⟩⟩
      have htop : Additive.ofMul h ∈ C ⊔ LinearMap.ker f := by
        rw [sup_comm, hC.sup_eq_top]
        exact Submodule.mem_top
      obtain ⟨c, hc, k, hk, hck⟩ := Submodule.mem_sup.1 htop
      refine ⟨(c.toMul : EvenFieldPauli F ι), (hmemT _).2 ⟨c.toMul, hc, rfl⟩, ?_⟩
      have h1 := congrArg f hck
      rw [map_add, LinearMap.mem_ker.1 hk, add_zero, hf, hf] at h1
      rw [h1]
      exact toSymp_hermLift v

/-- A `GF(2 ^ m)` stabilizer with symplectic image a given isotropic `GF(2)`-subspace. -/
noncomputable def ofIsotropic (W : Submodule (ZMod 2) (Symp ι F))
    (hW : W ≤ Symp.traceDual 2 W) : EvenFieldStabCode F ι :=
  Classical.choose (exists_hat_eq W hW)

@[simp] theorem hat_ofIsotropic (W : Submodule (ZMod 2) (Symp ι F))
    (hW : W ≤ Symp.traceDual 2 W) : (ofIsotropic W hW).hat = W :=
  Classical.choose_spec (exists_hat_eq W hW)

variable [Finite F]

/-- **True stabilizers from `GF(q)`-isotropic subspaces.** Every `GF(q)`-subspace isotropic for
the `GF(q)` symplectic form is the symplectic image of a true `GF(2 ^ m)` stabilizer
(Gottesman, Definition 8.7, p. 133). -/
noncomputable def ofIsotropicF (W : Submodule F (Symp ι F)) (hW : Symp.IsIsotropic W) :
    EvenFieldStabCode F ι :=
  ofIsotropic (W.restrictScalars (ZMod 2))
    ((Symp.restrictScalars_le_traceDual_iff (p := 2) W).2 hW)

theorem hat_ofIsotropicF (W : Submodule F (Symp ι F)) (hW : Symp.IsIsotropic W) :
    (ofIsotropicF W hW).hat = W.restrictScalars (ZMod 2) :=
  hat_ofIsotropic _ _

theorem isTrue_ofIsotropicF (W : Submodule F (Symp ι F)) (hW : Symp.IsIsotropic W) :
    (ofIsotropicF W hW).IsTrue := by
  intro v hv c
  rw [hat_ofIsotropicF] at hv ⊢
  exact W.smul_mem c hv

theorem hatF_ofIsotropicF (W : Submodule F (Symp ι F)) (hW : Symp.IsIsotropic W) :
    (ofIsotropicF W hW).hatF (isTrue_ofIsotropicF W hW) = W := by
  ext v
  rw [mem_hatF, hat_ofIsotropicF, Submodule.restrictScalars_mem]

theorem rankF_ofIsotropicF (W : Submodule F (Symp ι F)) (hW : Symp.IsIsotropic W) :
    (ofIsotropicF W hW).rankF (isTrue_ofIsotropicF W hW) = Module.finrank F W := by
  rw [rankF, hatF_ofIsotropicF]

end EvenFieldStabCode

/-! ### The combinatorial data depend only on the symplectic image -/

namespace FieldStabCode

variable {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Algebra (ZMod p) F] {ι : Type*}
  [Fintype ι] [DecidableEq F]

/-- A `GF(q)` stabilizer is degenerate iff its symplectic image contains a nonzero vector of
weight below the distance. -/
theorem isDegenerate_iff_symp (S : FieldStabCode p F ι) :
    S.IsDegenerate ↔ ∃ v ∈ S.hat, v ≠ 0 ∧ (Symp.weight v : ℕ∞) < S.distance := by
  constructor
  · rintro ⟨P, hP, hP1, hw⟩
    exact ⟨P.toSymp, toSymp_mem_hat hP, fun h => hP1 (S.eq_one_of_toSymp_eq_zero hP h), hw⟩
  · rintro ⟨v, ⟨P, hP, rfl⟩, hv, hw⟩
    exact ⟨P, hP, fun h => hv (by rw [h, GenPauli.toSymp_one]), hw⟩

end FieldStabCode

namespace EvenFieldStabCode

variable {F : Type*} [Field F] [Algebra (ZMod 2) F] {ι : Type*} [Fintype ι] [DecidableEq F]

/-- A `GF(2 ^ m)` stabilizer is degenerate iff its symplectic image contains a nonzero vector
of weight below the distance. -/
theorem isDegenerate_iff_symp (S : EvenFieldStabCode F ι) :
    S.IsDegenerate ↔ ∃ v ∈ S.hat, v ≠ 0 ∧ (Symp.weight v : ℕ∞) < S.distance := by
  constructor
  · rintro ⟨P, hP, hP1, hw⟩
    exact ⟨P.toSymp, toSymp_mem_hat hP, fun h => hP1 (S.eq_one_of_toSymp_eq_zero hP h), hw⟩
  · rintro ⟨v, ⟨P, hP, rfl⟩, hv, hw⟩
    exact ⟨P, hP, fun h => hv (by rw [h, GenPauli.toSymp_one]), hw⟩

/-- The distance predicate depends only on the symplectic image: it agrees with that of any
stabilizer in `FieldPauli 2 F ι` with the same image. The latter group, with phases `±1` only,
is not the book's Pauli group for even `q`; it serves here to transport combinatorial
computations carried out on symplectic vectors. -/
theorem distGE_iff_of_hat_eq {S : EvenFieldStabCode F ι} {T : FieldStabCode 2 F ι}
    (h : S.hat = T.hat) {d : ℕ} : S.DistGE d ↔ T.DistGE d := by
  rw [distGE_iff_symp, FieldStabCode.distGE_iff_symp, h]

/-- The distance depends only on the symplectic image. -/
theorem distance_eq_of_hat_eq {S : EvenFieldStabCode F ι} {T : FieldStabCode 2 F ι}
    (h : S.hat = T.hat) : S.distance = T.distance := by
  rw [distance, FieldStabCode.distance, h]

/-- Degeneracy depends only on the symplectic image. -/
theorem isDegenerate_iff_of_hat_eq {S : EvenFieldStabCode F ι} {T : FieldStabCode 2 F ι}
    (h : S.hat = T.hat) : S.IsDegenerate ↔ T.IsDegenerate := by
  rw [isDegenerate_iff_symp, FieldStabCode.isDegenerate_iff_symp, distance_eq_of_hat_eq h, h]

end EvenFieldStabCode

/-! ### The CSS construction over `GF(2 ^ m)` (Theorem 8.7) -/

namespace EvenFieldStabCode

variable {F : Type*} [Field F] [Algebra (ZMod 2) F] {ι : Type*} [Fintype ι]

/-- **The `GF(2 ^ m)` CSS code** (Gottesman, Section 8.3.1 and Theorem 8.7, p. 135): for
linear codes `C₁, C₂` over `GF(q)` with `C₁^⊥ ≤ C₂`, the stabilizer generated by all
`⊗ Z^γ_j`, `γ ∈ C₁^⊥`, and all `⊗ X^η_j`, `η ∈ C₂^⊥`: the operators `X^η Z^γ` with trivial
phase. -/
def ofCSS {C₁ C₂ : LinearCode F ι} (h : C₁.dual ≤ C₂) : EvenFieldStabCode F ι where
  toSubgroup :=
    { carrier := {P | P.x ∈ C₂.dual ∧ P.z ∈ C₁.dual ∧ P.phase = 0}
      mul_mem' := fun {P Q} hP hQ => by
        refine ⟨C₂.dual.add_mem hP.1 hQ.1, C₁.dual.add_mem hP.2.1 hQ.2.1, ?_⟩
        rw [GenPauli.mul_phase, hP.2.2, hQ.2.2, LinearCode.mem_dual.1 hQ.1 _ (h hP.2.1)]
        simp
      one_mem' := ⟨C₂.dual.zero_mem, C₁.dual.zero_mem, rfl⟩
      inv_mem' := fun {P} hP => by
        refine ⟨C₂.dual.neg_mem hP.1, C₁.dual.neg_mem hP.2.1, ?_⟩
        rw [GenPauli.inv_phase, hP.2.2, LinearCode.mem_dual.1 hP.1 _ (h hP.2.1)]
        simp }
  trivial_scalar _ ha := ha.2.2

theorem mem_ofCSS {C₁ C₂ : LinearCode F ι} {h : C₁.dual ≤ C₂} {P : EvenFieldPauli F ι} :
    P ∈ ofCSS h ↔ P.x ∈ C₂.dual ∧ P.z ∈ C₁.dual ∧ P.phase = 0 :=
  Iff.rfl

/-- The symplectic image of the CSS code is the CSS subspace `C₂^⊥ × C₁^⊥`. -/
theorem hat_ofCSS {C₁ C₂ : LinearCode F ι} (h : C₁.dual ≤ C₂) :
    (ofCSS h).hat = (Symp.cssSubspace C₁ C₂).restrictScalars (ZMod 2) := by
  ext v
  rw [Submodule.restrictScalars_mem, Symp.mem_cssSubspace]
  constructor
  · rintro ⟨P, hP, rfl⟩
    exact ⟨hP.1, hP.2.1⟩
  · rintro ⟨hx, hz⟩
    exact ⟨GenPauli.ofSymp v, ⟨hx, hz, rfl⟩, GenPauli.toSymp_ofSymp v⟩

/-- The CSS code over `GF(2 ^ m)` has the same symplectic image as the CSS code of
`FTQCLean.Stabilizer.PrimePower` built in `FieldPauli 2 F ι`. -/
theorem hat_ofCSS_eq {C₁ C₂ : LinearCode F ι} (h : C₁.dual ≤ C₂) :
    (ofCSS h).hat = (FieldStabCode.ofCSS (p := 2) h).hat := by
  rw [hat_ofCSS, FieldStabCode.hat_ofCSS]

/-- The CSS code is a true `GF(2 ^ m)` stabilizer code (Gottesman, proof of Theorem 8.7,
p. 136). -/
theorem isTrue_ofCSS {C₁ C₂ : LinearCode F ι} (h : C₁.dual ≤ C₂) : (ofCSS h).IsTrue := by
  intro v hv c
  rw [hat_ofCSS] at hv ⊢
  exact (Symp.cssSubspace C₁ C₂).smul_mem c hv

theorem hatF_ofCSS {C₁ C₂ : LinearCode F ι} (h : C₁.dual ≤ C₂) :
    (ofCSS h).hatF (isTrue_ofCSS h) = Symp.cssSubspace C₁ C₂ := by
  ext v
  rw [mem_hatF, hat_ofCSS, Submodule.restrictScalars_mem]

/-- The `GF(q)`-rank of the CSS code: `(n - k₁) + (n - k₂)` generators (Gottesman, proof of
Theorem 8.7, p. 136). -/
theorem rankF_ofCSS {C₁ C₂ : LinearCode F ι} (h : C₁.dual ≤ C₂) :
    (ofCSS h).rankF (isTrue_ofCSS h) + Module.finrank F C₁ + Module.finrank F C₂ =
      2 * Fintype.card ι := by
  rw [rankF, hatF_ofCSS]
  exact Symp.finrank_cssSubspace C₁ C₂

variable [Finite F]

/-- **Gottesman Theorem 8.7, number of encoded registers** (p. 136), over `GF(2 ^ m)`: the CSS
code of an `[n, k₁]_q` code and an `[n, k₂]_q` code encodes `k₁ + k₂ - n` registers. -/
theorem numLogicalF_ofCSS_add {C₁ C₂ : LinearCode F ι} (h : C₁.dual ≤ C₂) :
    (ofCSS h).numLogicalF (isTrue_ofCSS h) + Fintype.card ι =
      Module.finrank F C₁ + Module.finrank F C₂ := by
  have h1 := rankF_ofCSS h
  have h2 := (ofCSS h).rankF_add_numLogicalF (isTrue_ofCSS h)
  omega

/-- The normalizer of the CSS code: `(x | z)` with `x ∈ C₁`, `z ∈ C₂`. -/
theorem mem_traceDual_hat_ofCSS {C₁ C₂ : LinearCode F ι} (h : C₁.dual ≤ C₂) {v : Symp ι F} :
    v ∈ Symp.traceDual 2 (ofCSS h).hat ↔ Symp.x v ∈ C₁ ∧ Symp.z v ∈ C₂ := by
  rw [hat_ofCSS_eq]
  exact FieldStabCode.mem_traceDual_hat_ofCSS h

variable [DecidableEq F]

/-- **Gottesman Theorem 8.7, distance** (p. 136), over `GF(2 ^ m)`: the CSS code has distance
at least `d` as soon as every word of `C₁` outside `C₂^⊥` and every word of `C₂` outside `C₁^⊥`
has weight at least `d`. -/
theorem distGE_ofCSS {C₁ C₂ : LinearCode F ι} (h : C₁.dual ≤ C₂) {d : ℕ}
    (hX : ∀ x ∈ C₁, x ∉ C₂.dual → d ≤ hammingNorm x)
    (hZ : ∀ z ∈ C₂, z ∉ C₁.dual → d ≤ hammingNorm z) : (ofCSS h).DistGE d := by
  rw [distGE_iff_of_hat_eq (hat_ofCSS_eq h)]
  exact FieldStabCode.distGE_ofCSS h hX hZ

/-- **Gottesman Theorem 8.7** (p. 135), over `GF(2 ^ m)`: the distance of the CSS code of an
`[n, k₁, d₁]_q` code and an `[n, k₂, d₂]_q` code is at least `min d₁ d₂`. -/
theorem min_minDist_le_distance_ofCSS {C₁ C₂ : LinearCode F ι} (h : C₁.dual ≤ C₂) :
    min (ClassicalCode.minDist (C₁ : Set (ι → F))) (ClassicalCode.minDist (C₂ : Set (ι → F))) ≤
      (ofCSS h).distance := by
  rw [distance_eq_of_hat_eq (hat_ofCSS_eq h)]
  exact FieldStabCode.min_minDist_le_distance_ofCSS h

/-- **Gottesman Theorem 8.7, Hilbert space** (p. 135), over `GF(2 ^ m)`: the code space has
dimension `q ^ (k₁ + k₂ - n)`. -/
theorem finrank_codeSpace_ofCSS [Fintype F] [DecidableEq ι] {C₁ C₂ : LinearCode F ι}
    (h : C₁.dual ≤ C₂) :
    Module.finrank ℂ (ofCSS h).codeSpace =
      Fintype.card F ^ (Module.finrank F C₁ + Module.finrank F C₂ - Fintype.card ι) := by
  rw [finrank_codeSpace_of_isTrue _ (isTrue_ofCSS h)]
  congr 1
  have := numLogicalF_ofCSS_add h
  omega

/-- **Gottesman Theorem 8.7** (p. 135) over `GF(2 ^ m)`, as a statement about quantum codes:
the code space of the CSS code is an `[[n, k₁ + k₂ - n, d]]_q` code. -/
theorem hasParams_codeSpace_ofCSS [Fintype F] [DecidableEq ι] {C₁ C₂ : LinearCode F ι}
    (h : C₁.dual ≤ C₂) {d : ℕ}
    (hX : ∀ x ∈ C₁, x ∉ C₂.dual → d ≤ hammingNorm x)
    (hZ : ∀ z ∈ C₂, z ∉ C₁.dual → d ≤ hammingNorm z) :
    QCode.HasParams (X := fun _ : ι => F) (ofCSS h).codeSpace
      (Fintype.card F ^ (Module.finrank F C₁ + Module.finrank F C₂ - Fintype.card ι)) d :=
  ⟨finrank_codeSpace_ofCSS h, distGE_codeSpace_iff.2 (distGE_ofCSS h hX hZ)⟩

end EvenFieldStabCode

/-! ### Polynomial codes over `GF(2 ^ m)` (Definition 8.9, Theorem 8.8) -/

namespace EvenFieldStabCode

open LinearCode

variable {F : Type} [Field F] [Algebra (ZMod 2) F] {ι : Type} [Fintype ι]

/-- **The polynomial code** with parameters `(n, k₁, k₂)` over `GF(2 ^ m)` (Gottesman,
Definition 8.9, p. 136): the CSS code of the Reed-Solomon code `C₁` of dimension `k₁` at the
distinct nonzero nodes `α`, and of the code `C₂` dual to the evaluations of the polynomials of
degree less than `k₁` with vanishing coefficients below `x ^ k₂`. -/
def polynomialCode (α : ι → F) (h0 : ∀ i, α i ≠ 0) (k₁ k₂ : ℕ) (hk : k₂ ≤ k₁) :
    EvenFieldStabCode F ι :=
  ofCSS (dual_reedSolomon_le_dual α h0 hk)

variable {α : ι → F} {h0 : ∀ i, α i ≠ 0} {k₁ k₂ : ℕ} {hk : k₂ ≤ k₁}

theorem isTrue_polynomialCode : (polynomialCode α h0 k₁ k₂ hk).IsTrue :=
  isTrue_ofCSS _

theorem hat_polynomialCode_eq :
    (polynomialCode α h0 k₁ k₂ hk).hat =
      (FieldStabCode.polynomialCode (p := 2) α h0 k₁ k₂ hk).hat :=
  hat_ofCSS_eq _

/-- The polynomial code over `GF(2 ^ m)` encodes `k₂` registers (Gottesman, Theorem 8.8 and
the text after Definition 8.9, p. 137). -/
theorem numLogicalF_polynomialCode [Finite F] (hinj : Function.Injective α)
    (hn : k₁ ≤ Fintype.card ι) :
    (polynomialCode α h0 k₁ k₂ hk).numLogicalF isTrue_polynomialCode = k₂ := by
  have h := numLogicalF_ofCSS_add (dual_reedSolomon_le_dual α h0 hk)
  have h1 := finrank_reedSolomon hinj hn
  have h2 := LinearCode.finrank_dual_add_finrank (lowVanishingCode α h0 k₁ k₂)
  rw [finrank_lowVanishingCode hinj h0 (by omega)] at h2
  change (polynomialCode α h0 k₁ k₂ hk).numLogicalF isTrue_polynomialCode +
    Fintype.card ι = _ at h
  omega

/-- The code space of the polynomial code has dimension `q ^ k₂`. -/
theorem finrank_codeSpace_polynomialCode [Fintype F] [DecidableEq F] [DecidableEq ι]
    (hinj : Function.Injective α) (hn : k₁ ≤ Fintype.card ι) :
    Module.finrank ℂ (polynomialCode α h0 k₁ k₂ hk).codeSpace = Fintype.card F ^ k₂ := by
  rw [finrank_codeSpace_of_isTrue _ isTrue_polynomialCode, numLogicalF_polynomialCode hinj hn]

/-- **Gottesman Theorem 8.8** (p. 137) over `GF(2 ^ m)`: for `1 ≤ k₂ ≤ k₁ ≤ n`, the polynomial
code has distance exactly `min (n - k₁ + 1) (k₁ - k₂ + 1)`. -/
theorem distance_polynomialCode [Finite F] [DecidableEq F] (hinj : Function.Injective α)
    (hk2 : 1 ≤ k₂) (hn : k₁ ≤ Fintype.card ι) :
    (polynomialCode α h0 k₁ k₂ hk).distance =
      (min (Fintype.card ι - k₁ + 1) (k₁ - k₂ + 1) : ℕ) := by
  rw [distance_eq_of_hat_eq hat_polynomialCode_eq]
  exact FieldStabCode.distance_polynomialCode hinj hk2 hn

/-- **The polynomial code over `GF(2 ^ m)` is nondegenerate** (Gottesman, Theorem 8.8,
p. 137). -/
theorem not_isDegenerate_polynomialCode [Finite F] [DecidableEq F]
    (hinj : Function.Injective α) (hk2 : 1 ≤ k₂) (hn : k₁ ≤ Fintype.card ι) :
    ¬ (polynomialCode α h0 k₁ k₂ hk).IsDegenerate := by
  rw [isDegenerate_iff_of_hat_eq hat_polynomialCode_eq]
  exact FieldStabCode.not_isDegenerate_polynomialCode hinj hk2 hn

/-- **Gottesman Theorem 8.8** (p. 137) over `GF(2 ^ m)`, as a statement about quantum codes:
the polynomial code is an `[[n, k₂, min (n - k₁ + 1) (k₁ - k₂ + 1)]]_q` code. -/
theorem hasParams_codeSpace_polynomialCode [Fintype F] [DecidableEq F] [DecidableEq ι]
    (hinj : Function.Injective α) (hn : k₁ ≤ Fintype.card ι) :
    QCode.HasParams (X := fun _ : ι => F) (polynomialCode α h0 k₁ k₂ hk).codeSpace
      (Fintype.card F ^ k₂) (min (Fintype.card ι - k₁ + 1) (k₁ - k₂ + 1)) := by
  refine ⟨finrank_codeSpace_polynomialCode hinj hn, distGE_codeSpace_iff.2 ?_⟩
  rw [distGE_iff_of_hat_eq hat_polynomialCode_eq]
  exact FieldStabCode.distGE_polynomialCode hinj

end EvenFieldStabCode
