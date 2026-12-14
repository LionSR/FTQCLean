/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.HammingCode
import FTQCLean.FT.AharonovBenOr.PolynomialCSS
import FTQCLean.Pauli.GaloisQudit
import FTQCLean.Stabilizer.GF4
import FTQCLean.Stabilizer.Qudit

/-!
# Stabilizer codes over Galois qudits

Stabilizer codes on registers of prime-power dimension `q = p ^ m`, the Galois qudits of the
book, whose Pauli group is `FieldPauli p F ι` over the field `F = GF(q)`: `ω^k X^β Z^γ` with
`β γ : ι → GF(q)`, `k : GF(p)`, and `Z^γ X^β = ω^(tr (γ β)) X^β Z^γ` (Definition 8.3).

* A **`GF(q)` stabilizer** is a subgroup of the Pauli group containing no nontrivial phase
  (Definition 8.6, `FieldStabCode`). It is abelian; its symplectic image `S.hat` is a
  `GF(p)`-subspace of `GF(q)^n × GF(q)^n` that is isotropic for the trace form
  `tr (z · x' - x · z')`, and `|S| = p ^ r` with `r` its `GF(p)`-dimension.
* The **code space** `S.codeSpace` is the space of states fixed by `S`. The group average of
  `S` is its orthogonal projector, so `dim S.codeSpace * |S| = q ^ n`. The stabilizer of a
  nonzero subspace is a `GF(q)` stabilizer, and `S(T(S)) = S` (Proposition 8.5,
  `QCode.fieldStabCode`, `FieldStabCode.fieldPauliStabilizer_codeSpace`). A Pauli operator is
  detectable exactly when it lies outside the normalizer or in `S` up to phase, so the
  Hilbert-space distance is the combinatorial distance, with weights counted in `q`-dimensional
  registers (`FieldStabCode.distance_codeSpace`).
* A **true `GF(q)` stabilizer** is one whose symplectic image is `GF(q)`-linear
  (Definition 8.7, `FieldStabCode.IsTrue`). For a `GF(q)`-linear subspace the trace form and the
  `GF(q)` symplectic form have the same orthogonal (`Symp.traceDual_restrictScalars`), and a true
  stabilizer of `GF(q)`-dimension `r` has a code space of dimension `q ^ (n - r)`
  (`FieldStabCode.finrank_codeSpace_of_isTrue`). For odd `p` every isotropic `GF(q)`-subspace is
  the image of a true stabilizer (`FieldStabCode.ofIsotropicF`), built with the symmetric
  (Weyl) phase convention. Over a prime field every stabilizer is true
  (`FieldStabCode.isTrue_of_prime`).
* The **CSS construction** over `GF(q)` (Theorem 8.7, `FieldStabCode.ofCSS`): for linear codes
  `C₁`, `C₂` with `C₁^⊥ ≤ C₂` and parameters `[n, k₁, d₁]_q`, `[n, k₂, d₂]_q`, a true
  `[[n, k₁ + k₂ - n, ≥ min d₁ d₂]]_q` code.
* **Polynomial codes** (Definition 8.9, Theorem 8.8, `FieldStabCode.polynomialCode`): the CSS
  code of the Reed-Solomon code `C₁ = RS(k₁)` and of `C₂` dual to the evaluations of the
  polynomials of degree `< k₁` vanishing to order `k₂` at `0`; it is a nondegenerate true
  `[[n, k₂, min (n - k₁ + 1) (k₁ - k₂ + 1)]]_q` code. For `k₂ = 1` over a prime field its
  checks are those of the Aharonov-Ben-Or polynomial code of
  `FTQCLean.FT.AharonovBenOr.PolynomialCSS` (`LinearCode.lowVanishingCode_one_eq_zeroLabelCode`,
  `FieldStabCode.hat_polynomialCode_eq_hat_polynomialCSS`).
* **Quantum Hamming codes from `GF(4)`** (Theorem 5.4, `GF4Hamming.code`): for every Hamming
  matrix over `GF(4)` with `r ≥ 2` rows the dual of the Hamming code is Hermitian
  self-orthogonal and yields a `[[n, n - 2 r, 3]]` qubit stabilizer code, `n = (4 ^ r - 1) / 3`,
  which is nondegenerate.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March
2026), Section 8.2 (Definitions 8.6, 8.7, Proposition 8.5, the remarks after Definition 8.6),
Section 8.3 (Theorem 8.7, eq. (8.65); Definition 8.9, Theorem 8.8 and its proof), and
Section 5.2.5 (Theorem 5.4).

## Main definitions

* `FieldPauli.fixedSpace`, `QCode.fieldPauliStabilizer` (the stabilizer `S(Q)` of eq. (8.50)).
* `FieldStabCode p F ι`: `GF(q)` stabilizers (Definition 8.6); `QCode.fieldStabCode`.
* `FieldStabCode.hat`, `FieldStabCode.rank`, `FieldStabCode.normalizer`,
  `FieldStabCode.codeSpace`, `FieldStabCode.projector`, `FieldStabCode.DistGE`,
  `FieldStabCode.distance`, `FieldStabCode.IsDegenerate`.
* `Symp.traceDual`: the orthogonal for the trace form.
* `FieldStabCode.IsTrue`, `FieldStabCode.hatF`, `FieldStabCode.rankF`: true stabilizers
  (Definition 8.7).
* `FieldStabCode.weyl`, `FieldStabCode.ofIsotropic`, `FieldStabCode.ofIsotropicF`.
* `Symp.cssSubspace`, `FieldStabCode.ofCSS` (Theorem 8.7).
* `LinearCode.lowVanishingCode`, `FieldStabCode.polynomialCode` (Definition 8.9).
* `GF4Hamming.code` (Theorem 5.4).

## Main statements

* `FieldStabCode.commute`, `FieldStabCode.card_eq`, `FieldStabCode.trace_form_eq_zero`.
* `FieldStabCode.projector_eq_projMatrix`, `FieldStabCode.finrank_codeSpace_mul_card`,
  `FieldStabCode.finrank_codeSpace`, `FieldStabCode.rank_le`.
* `QCode.fieldStabCode`, `FieldStabCode.fieldPauliStabilizer_codeSpace`: Proposition 8.5.
* `FieldStabCode.toMatrix_mem_detectable_iff`, `FieldStabCode.distance_codeSpace`.
* `Symp.traceDual_restrictScalars`, `FieldStabCode.finrank_codeSpace_of_isTrue`,
  `FieldStabCode.isTrue_of_prime`, `FieldStabCode.hat_ofIsotropicF`.
* `FieldStabCode.rankF_ofCSS`, `FieldStabCode.numLogicalF_ofCSS_add`,
  `FieldStabCode.distGE_ofCSS`, `FieldStabCode.min_minDist_le_distance_ofCSS`,
  `FieldStabCode.finrank_codeSpace_ofCSS`: Theorem 8.7.
* `LinearCode.le_hammingNorm_of_mem_dual_lowVanishingCode`: the distance of `C₂`.
* `FieldStabCode.numLogicalF_polynomialCode`, `FieldStabCode.distance_polynomialCode`,
  `FieldStabCode.not_isDegenerate_polynomialCode`,
  `FieldStabCode.hasParams_codeSpace_polynomialCode`: Theorem 8.8.
* `GF4Hamming.mul_transpose_conjMatrix`: the simplex code over `GF(4)` is Hermitian
  self-orthogonal.
* `GF4Hamming.numLogical_code`, `GF4Hamming.distance_code`, `GF4Hamming.not_isDegenerate_code`,
  `GF4Hamming.exists_code`: Theorem 5.4.
-/

open Finset Matrix Module

noncomputable section

/-! ### Fixed spaces and the stabilizer of a subspace -/

namespace FieldPauli

variable {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Fintype F] [DecidableEq F]
  [Algebra (ZMod p) F] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The space of states fixed by every Pauli operator over `F` in the set `T`. -/
def fixedSpace (T : Set (FieldPauli p F ι)) : QCode (ι → F) where
  carrier := {ψ | ∀ P ∈ T, toMatrix P *ᵥ ψ = ψ}
  add_mem' := by
    intro a b ha hb P hP
    rw [Matrix.mulVec_add, ha P hP, hb P hP]
  zero_mem' := fun P _ => Matrix.mulVec_zero _
  smul_mem' := by
    intro c a ha P hP
    rw [Matrix.mulVec_smul, ha P hP]

theorem mem_fixedSpace {T : Set (FieldPauli p F ι)} {ψ : (ι → F) → ℂ} :
    ψ ∈ fixedSpace T ↔ ∀ P ∈ T, toMatrix P *ᵥ ψ = ψ :=
  Iff.rfl

theorem fixedSpace_anti {T T' : Set (FieldPauli p F ι)} (h : T ⊆ T') :
    fixedSpace T' ≤ fixedSpace T :=
  fun _ hψ P hP => hψ P (h hP)

/-- The matrix of a phase `ω^a`. -/
theorem toMatrix_scalar (a : ZMod p) :
    toMatrix (GenPauli.scalar a : FieldPauli p F ι) =
      QuditPauli.phaseChar p a • (1 : Matrix (ι → F) (ι → F) ℂ) :=
  GenPauli.toMatrix_scalar _ a

/-- The adjoint of the matrix of a Pauli operator over `F` is the matrix of its inverse. -/
theorem conjTranspose_toMatrix (P : FieldPauli p F ι) : (toMatrix P)ᴴ = toMatrix P⁻¹ :=
  GenPauli.conjTranspose_toMatrix _ P

/-- No nonzero state is fixed by a nontrivial phase `ω^a I`. -/
theorem fixedSpace_eq_bot_of_scalar_mem {T : Set (FieldPauli p F ι)} {a : ZMod p} (ha : a ≠ 0)
    (h : (GenPauli.scalar a : FieldPauli p F ι) ∈ T) : fixedSpace T = ⊥ := by
  refine eq_bot_iff.2 fun ψ hψ => ?_
  have h1 := hψ (GenPauli.scalar a) h
  rw [toMatrix_scalar, Matrix.smul_mulVec, Matrix.one_mulVec] at h1
  have hne : QuditPauli.phaseChar p a ≠ 1 := fun h' =>
    ha (QuditPauli.phaseChar_injective p
      (h'.trans (AddChar.map_zero_eq_one (QuditPauli.phaseChar p)).symm))
  have hsub : (QuditPauli.phaseChar p a - 1) • ψ = 0 := by
    rw [sub_smul, one_smul, h1, sub_self]
  exact (Submodule.mem_bot ℂ).2 ((smul_eq_zero.1 hsub).resolve_left (sub_ne_zero.2 hne))

/-- The Pauli matrices over `F` of weight at most `t` span the operators on at most `t`
registers. -/
theorem span_toMatrix_weight_le (t : ℕ) :
    Submodule.span ℂ (toMatrix '' {P : FieldPauli p F ι | P.weight ≤ t}) =
      ManyBody.weightAtMostOperators (fun _ : ι => F) t :=
  GenPauli.span_toMatrix_weight_le (QuditPauli.phaseChar p) (isPrimitive_phaseChar_trace p F) t

end FieldPauli

namespace QCode

variable {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Fintype F] [DecidableEq F]
  [Algebra (ZMod p) F] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A code on Galois qudits has distance at least `d` exactly when every Pauli operator over
`F` of weight less than `d` is detectable; weights count `q`-dimensional registers. -/
theorem distGE_iff_fieldPauli {Q : QCode (ι → F)} {d : ℕ} :
    DistGE (X := fun _ : ι => F) Q d ↔
      ∀ P : FieldPauli p F ι, P.weight < d → FieldPauli.toMatrix P ∈ detectable Q := by
  cases d with
  | zero => exact ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ => distGE_zero Q⟩
  | succ d =>
    rw [distGE_succ_iff_siteErrors_le, ← FieldPauli.span_toMatrix_weight_le (p := p),
      Submodule.span_le]
    constructor
    · intro h P hP
      exact h ⟨P, Nat.le_of_lt_succ hP, rfl⟩
    · rintro h _ ⟨P, hP, rfl⟩
      exact h P (Nat.lt_succ_of_le hP)

variable (p) in
/-- The `GF(q)` stabilizer `S(Q)` of a subspace `Q`: the Pauli operators over `F` fixing every
state of `Q` (Gottesman, Definition 8.6, eq. (8.50), p. 132). -/
def fieldPauliStabilizer (Q : QCode (ι → F)) : Subgroup (FieldPauli p F ι) where
  carrier := {P | ∀ ψ ∈ Q, FieldPauli.toMatrix P *ᵥ ψ = ψ}
  mul_mem' := by
    intro P P' hP hP' ψ hψ
    rw [map_mul, ← Matrix.mulVec_mulVec, hP' ψ hψ, hP ψ hψ]
  one_mem' := by
    intro ψ _
    rw [map_one, Matrix.one_mulVec]
  inv_mem' := by
    intro P hP ψ hψ
    have h : FieldPauli.toMatrix P⁻¹ *ᵥ (FieldPauli.toMatrix P *ᵥ ψ) = ψ := by
      rw [Matrix.mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mulVec]
    rwa [hP ψ hψ] at h

theorem mem_fieldPauliStabilizer {Q : QCode (ι → F)} {P : FieldPauli p F ι} :
    P ∈ fieldPauliStabilizer p Q ↔ ∀ ψ ∈ Q, FieldPauli.toMatrix P *ᵥ ψ = ψ :=
  Iff.rfl

theorem le_fixedSpace_fieldPauliStabilizer (Q : QCode (ι → F)) :
    Q ≤ FieldPauli.fixedSpace (fieldPauliStabilizer p Q : Set (FieldPauli p F ι)) :=
  fun ψ hψ _ hP => hP ψ hψ

/-- A nontrivial phase stabilizes `Q` only if `Q = ⊥`. -/
theorem scalar_mem_fieldPauliStabilizer_iff {Q : QCode (ι → F)} {a : ZMod p} (ha : a ≠ 0) :
    (GenPauli.scalar a : FieldPauli p F ι) ∈ fieldPauliStabilizer p Q ↔ Q = ⊥ := by
  constructor
  · intro h
    exact eq_bot_iff.2 ((le_fixedSpace_fieldPauliStabilizer Q).trans
      (FieldPauli.fixedSpace_eq_bot_of_scalar_mem ha h).le)
  · rintro rfl ψ hψ
    rw [(Submodule.mem_bot ℂ).1 hψ, Matrix.mulVec_zero]

end QCode

/-! ### `GF(q)` stabilizers -/

/-- A `GF(q)` stabilizer on the Galois qudits `ι` over the field `F = GF(q)` of characteristic
`p`: a subgroup of `FieldPauli p F ι` containing no nontrivial phase `ω^a I`
(Gottesman, Definition 8.6, p. 132). Commutativity follows (`FieldStabCode.commute`).

Error Correction Zoo: <https://errorcorrectionzoo.org/c/galois_stabilizer> -/
structure FieldStabCode (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Algebra (ZMod p) F]
    (ι : Type*) [Fintype ι] where
  /-- The stabilizer, as a subgroup of the Pauli group over `F`. -/
  toSubgroup : Subgroup (FieldPauli p F ι)
  /-- The stabilizer contains no nontrivial phase. -/
  trivial_scalar : ∀ a : ZMod p, (GenPauli.scalar a : FieldPauli p F ι) ∈ toSubgroup → a = 0

namespace QCode

variable {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Fintype F] [DecidableEq F]
  [Algebra (ZMod p) F] {ι : Type*} [Fintype ι] [DecidableEq ι]

variable (p) in
/-- **Gottesman Proposition 8.5, first part** (p. 133): the `GF(q)` stabilizer `S(Q)` of a
nonzero subspace is a `GF(q)` stabilizer. -/
def fieldStabCode (Q : QCode (ι → F)) (hQ : Q ≠ ⊥) : FieldStabCode p F ι where
  toSubgroup := fieldPauliStabilizer p Q
  trivial_scalar a ha := by
    by_contra h0
    exact hQ ((scalar_mem_fieldPauliStabilizer_iff h0).1 ha)

end QCode

namespace FieldStabCode

variable {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Algebra (ZMod p) F] {ι : Type*}
  [Fintype ι]

instance : SetLike (FieldStabCode p F ι) (FieldPauli p F ι) where
  coe S := S.toSubgroup
  coe_injective S T h := by
    cases S; cases T; congr; exact SetLike.coe_injective h

instance : SubgroupClass (FieldStabCode p F ι) (FieldPauli p F ι) where
  mul_mem {S} _ _ ha hb := S.toSubgroup.mul_mem ha hb
  one_mem S := S.toSubgroup.one_mem
  inv_mem {S} _ ha := S.toSubgroup.inv_mem ha

instance : PartialOrder (FieldStabCode p F ι) := .ofSetLike (FieldStabCode p F ι)

@[simp] theorem mem_toSubgroup {S : FieldStabCode p F ι} {P : FieldPauli p F ι} :
    P ∈ S.toSubgroup ↔ P ∈ S :=
  Iff.rfl

@[ext] theorem ext {S T : FieldStabCode p F ι} (h : ∀ P, P ∈ S ↔ P ∈ T) : S = T :=
  SetLike.ext h

theorem toSubgroup_injective :
    Function.Injective (toSubgroup : FieldStabCode p F ι → Subgroup (FieldPauli p F ι)) :=
  fun _ _ h =>
    SetLike.coe_injective
      (congrArg (fun H : Subgroup (FieldPauli p F ι) => (H : Set (FieldPauli p F ι))) h)

/-- The trivial stabilizer, whose code space is the whole Hilbert space. -/
instance : Bot (FieldStabCode p F ι) :=
  ⟨⟨⊥, fun _ ha => GenPauli.scalar_eq_one.1 (Subgroup.mem_bot.1 ha)⟩⟩

@[simp] theorem mem_bot {P : FieldPauli p F ι} : P ∈ (⊥ : FieldStabCode p F ι) ↔ P = 1 :=
  Subgroup.mem_bot

/-- The only element of a `GF(q)` stabilizer with trivial symplectic vector is the identity. -/
theorem eq_one_of_toSymp_eq_zero (S : FieldStabCode p F ι) {P : FieldPauli p F ι} (hP : P ∈ S)
    (h : P.toSymp = 0) : P = 1 := by
  have hsc := GenPauli.toSymp_eq_zero_iff.1 h
  have ha : P.phase = 0 := S.trivial_scalar P.phase (hsc ▸ hP)
  rw [hsc, ha, GenPauli.scalar_zero]

/-- A `GF(q)` stabilizer is abelian: the commutator of two of its elements is the phase
`ω^(tr (form P Q))`, which must be trivial (Gottesman, Definition 8.6 and Proposition 8.5,
pp. 132-133). -/
theorem commute (S : FieldStabCode p F ι) {P Q : FieldPauli p F ι} (hP : P ∈ S) (hQ : Q ∈ S) :
    Commute P Q := by
  rw [FieldPauli.commute_iff]
  apply S.trivial_scalar
  have hcomm : (GenPauli.scalar (Algebra.trace (ZMod p) F (Symp.form P.toSymp Q.toSymp)) :
      FieldPauli p F ι) = P * Q * (Q * P)⁻¹ := by
    rw [GenPauli.mul_eq_scalar_mul_mul P Q, mul_inv_cancel_right]
    rfl
  rw [hcomm]
  exact mul_mem (mul_mem hP hQ) (inv_mem (mul_mem hQ hP))

/-- Two elements of a `GF(q)` stabilizer with the same symplectic vector are equal. -/
theorem eq_of_toSymp_eq (S : FieldStabCode p F ι) {P Q : FieldPauli p F ι} (hP : P ∈ S)
    (hQ : Q ∈ S) (h : P.toSymp = Q.toSymp) : P = Q := by
  have h1 : (P⁻¹ * Q).toSymp = 0 := by
    rw [GenPauli.toSymp_mul, GenPauli.toSymp_inv, h, neg_add_cancel]
  exact inv_mul_eq_one.1 (S.eq_one_of_toSymp_eq_zero (mul_mem (inv_mem hP) hQ) h1)

/-! #### The symplectic image -/

/-- The symplectic image of a `GF(q)` stabilizer, as a `GF(p)`-subspace of
`GF(q)^n × GF(q)^n`. -/
def hat (S : FieldStabCode p F ι) : Submodule (ZMod p) (Symp ι F) :=
  AddSubgroup.toZModSubmodule p (GenPauli.toSympAddSubgroup S.toSubgroup)

theorem mem_hat {S : FieldStabCode p F ι} {v : Symp ι F} : v ∈ S.hat ↔ ∃ P ∈ S, P.toSymp = v :=
  Iff.rfl

theorem toSymp_mem_hat {S : FieldStabCode p F ι} {P : FieldPauli p F ι} (hP : P ∈ S) :
    P.toSymp ∈ S.hat :=
  ⟨P, hP, rfl⟩

/-- A Pauli operator has symplectic vector in `S.hat` iff it lies in `S` up to a phase. -/
theorem toSymp_mem_hat_iff {S : FieldStabCode p F ι} {P : FieldPauli p F ι} :
    P.toSymp ∈ S.hat ↔ ∃ a : ZMod p, GenPauli.scalar a * P ∈ S := by
  constructor
  · rintro ⟨Q, hQ, h⟩
    obtain ⟨a, rfl⟩ := GenPauli.toSymp_eq_iff.1 h.symm
    exact ⟨a, hQ⟩
  · rintro ⟨a, ha⟩
    have h := toSymp_mem_hat ha
    rwa [GenPauli.toSymp_mul, GenPauli.toSymp_scalar, zero_add] at h

/-- The symplectic image of a `GF(q)` stabilizer is isotropic for the trace form
(Gottesman, eq. (8.39), p. 130). -/
theorem trace_form_eq_zero (S : FieldStabCode p F ι) {v w : Symp ι F} (hv : v ∈ S.hat)
    (hw : w ∈ S.hat) : Algebra.trace (ZMod p) F (Symp.form v w) = 0 := by
  obtain ⟨P, hP, rfl⟩ := hv
  obtain ⟨Q, hQ, rfl⟩ := hw
  exact FieldPauli.commute_iff.1 (S.commute hP hQ)

theorem hat_mono {S T : FieldStabCode p F ι} (h : S ≤ T) : S.hat ≤ T.hat := by
  rintro _ ⟨P, hP, rfl⟩
  exact ⟨P, h hP, rfl⟩

/-- A stabilizer contained in another with the same symplectic image is equal to it. -/
theorem eq_of_le_of_hat_le {S T : FieldStabCode p F ι} (h : S ≤ T) (h' : T.hat ≤ S.hat) :
    S = T := by
  refine le_antisymm h fun P hP => ?_
  obtain ⟨Q, hQ, hQP⟩ := h' (toSymp_mem_hat hP)
  rwa [← T.eq_of_toSymp_eq (h hQ) hP hQP]

@[simp] theorem hat_bot : (⊥ : FieldStabCode p F ι).hat = ⊥ := by
  ext v
  rw [mem_hat, Submodule.mem_bot]
  constructor
  · rintro ⟨P, hP, rfl⟩
    rw [mem_bot.1 hP, GenPauli.toSymp_one]
  · rintro rfl
    exact ⟨1, one_mem _, GenPauli.toSymp_one⟩

/-- The number `r` of independent generators of a `GF(q)` stabilizer, counted over `GF(p)`:
the `GF(p)`-dimension of its symplectic image. -/
noncomputable def rank (S : FieldStabCode p F ι) : ℕ :=
  Module.finrank (ZMod p) S.hat

/-- The normalizer `N(S)` of a `GF(q)` stabilizer: the Pauli operators commuting with every
element of `S` (Gottesman, eq. (8.52), p. 132). -/
def normalizer (S : FieldStabCode p F ι) : Subgroup (FieldPauli p F ι) :=
  Subgroup.centralizer (S : Set (FieldPauli p F ι))

theorem mem_normalizer {S : FieldStabCode p F ι} {P : FieldPauli p F ι} :
    P ∈ S.normalizer ↔ ∀ Q ∈ S, Commute Q P :=
  Iff.rfl

variable [Finite F]

/-- A `GF(q)` stabilizer with `r` independent generators over `GF(p)` has `p ^ r` elements. -/
theorem card_eq (S : FieldStabCode p F ι) : Nat.card S = p ^ S.rank := by
  classical
  have e : S ≃ S.hat := Equiv.ofBijective (fun P => ⟨P.val.toSymp, toSymp_mem_hat P.property⟩)
    ⟨fun P Q h => Subtype.ext (S.eq_of_toSymp_eq P.property Q.property (congrArg Subtype.val h)),
      fun ⟨_, P, hP, h⟩ => ⟨⟨P, hP⟩, Subtype.ext h⟩⟩
  rw [Nat.card_congr e, Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod, rank]

end FieldStabCode

/-! ### The orthogonal for the trace form -/

namespace Symp

variable {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Algebra (ZMod p) F] {ι : Type*}
  [Fintype ι]

variable (p) in
/-- The orthogonal of a `GF(p)`-subspace of `GF(q)^n × GF(q)^n` for the trace form
`tr (form v w)` (Gottesman, eq. (8.39), p. 130). -/
def traceDual (W : Submodule (ZMod p) (Symp ι F)) : Submodule (ZMod p) (Symp ι F) where
  carrier := {v | ∀ w ∈ W, Algebra.trace (ZMod p) F (form w v) = 0}
  add_mem' := by
    intro a b ha hb w hw
    rw [map_add, map_add, ha w hw, hb w hw, add_zero]
  zero_mem' := fun w _ => by rw [map_zero, map_zero]
  smul_mem' := by
    intro c a ha w hw
    rw [LinearMap.map_smul_of_tower, map_smul, ha w hw, smul_zero]

theorem mem_traceDual {W : Submodule (ZMod p) (Symp ι F)} {v : Symp ι F} :
    v ∈ traceDual p W ↔ ∀ w ∈ W, Algebra.trace (ZMod p) F (form w v) = 0 :=
  Iff.rfl

variable [Finite F]

/-- For a `GF(q)`-linear subspace, the orthogonal for the trace form is the `GF(q)` symplectic
orthogonal: `tr (form w v) = 0` for all `w ∈ W` iff `form w v = 0` for all `w ∈ W`, by the
nondegeneracy of the trace form (Gottesman, Definition 8.7 and the remark after Theorem 8.7,
pp. 133 and 136). -/
theorem traceDual_restrictScalars (W : Submodule F (Symp ι F)) :
    traceDual p (W.restrictScalars (ZMod p)) = (dual W).restrictScalars (ZMod p) := by
  ext v
  rw [mem_traceDual, Submodule.restrictScalars_mem, mem_dual]
  constructor
  · intro h w hw
    refine (traceForm_nondegenerate (ZMod p) F).1 _ fun c => ?_
    have h1 := h (c • w) (W.smul_mem c hw)
    rwa [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_comm] at h1
  · intro h w hw
    rw [h w hw, map_zero]

/-- A `GF(q)`-linear subspace is isotropic for the trace form iff it is isotropic for the
`GF(q)` symplectic form. -/
theorem restrictScalars_le_traceDual_iff (W : Submodule F (Symp ι F)) :
    W.restrictScalars (ZMod p) ≤ traceDual p (W.restrictScalars (ZMod p)) ↔ IsIsotropic W := by
  rw [traceDual_restrictScalars, Submodule.restrictScalars_le, isIsotropic_iff_le_dual]

end Symp

/-! ### Normalizer, distance and the Hilbert space of a `GF(q)` stabilizer -/

namespace FieldStabCode

variable {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Algebra (ZMod p) F] {ι : Type*}
  [Fintype ι]

theorem card_ne_zero [Finite F] (S : FieldStabCode p F ι) : (Nat.card S : ℂ) ≠ 0 := by
  rw [S.card_eq]
  exact_mod_cast (pow_pos (Fact.out : p.Prime).pos S.rank).ne'

/-- `N(S)` corresponds to the orthogonal of `S.hat` for the trace form. -/
theorem mem_normalizer_iff_toSymp {S : FieldStabCode p F ι} {P : FieldPauli p F ι} :
    P ∈ S.normalizer ↔ P.toSymp ∈ Symp.traceDual p S.hat := by
  rw [mem_normalizer, Symp.mem_traceDual]
  constructor
  · rintro h _ ⟨Q, hQ, rfl⟩
    exact FieldPauli.commute_iff.1 (h Q hQ)
  · intro h Q hQ
    exact FieldPauli.commute_iff.2 (h _ (toSymp_mem_hat hQ))

theorem mem_normalizer_congr {S : FieldStabCode p F ι} {P Q : FieldPauli p F ι}
    (h : P.toSymp = Q.toSymp) : P ∈ S.normalizer ↔ Q ∈ S.normalizer := by
  rw [mem_normalizer_iff_toSymp, mem_normalizer_iff_toSymp, h]

theorem hat_le_traceDual (S : FieldStabCode p F ι) : S.hat ≤ Symp.traceDual p S.hat :=
  fun _ hv _ hw => S.trace_form_eq_zero hw hv

theorem le_normalizer (S : FieldStabCode p F ι) : S.toSubgroup ≤ S.normalizer :=
  fun _ hP _ hQ => S.commute hQ hP

variable [DecidableEq F]

/-- Combinatorial distance predicate: every element of `N(S)` of weight less than `d` lies in
`S` up to phase. Weights count `q`-dimensional registers (Gottesman, text after Definition 8.6,
p. 132). -/
def DistGE (S : FieldStabCode p F ι) (d : ℕ) : Prop :=
  ∀ P ∈ S.normalizer, P.weight < d → P.toSymp ∈ S.hat

/-- The combinatorial distance: the least weight of an element of `N(S)` outside `S` up to
phase, or `⊤` if there is none. -/
def distance (S : FieldStabCode p F ι) : ℕ∞ :=
  ⨅ v : {v : Symp ι F // v ∈ Symp.traceDual p S.hat ∧ v ∉ S.hat}, (Symp.weight v.val : ℕ∞)

theorem distGE_iff_symp {S : FieldStabCode p F ι} {d : ℕ} :
    S.DistGE d ↔ ∀ v ∈ Symp.traceDual p S.hat, Symp.weight v < d → v ∈ S.hat := by
  constructor
  · intro h v hv hw
    have h1 := h (GenPauli.ofSymp v)
      (mem_normalizer_iff_toSymp.2 (by rwa [GenPauli.toSymp_ofSymp]))
      (by rwa [GenPauli.weight_def, GenPauli.toSymp_ofSymp])
    rwa [GenPauli.toSymp_ofSymp] at h1
  · intro h P hP hw
    exact h _ (mem_normalizer_iff_toSymp.1 hP) hw

theorem le_distance_iff {S : FieldStabCode p F ι} {d : ℕ} :
    (d : ℕ∞) ≤ S.distance ↔ S.DistGE d := by
  rw [distance, le_iInf_iff, distGE_iff_symp]
  constructor
  · intro h v hv hw
    by_contra hn
    exact absurd (Nat.cast_le.1 (h ⟨v, hv, hn⟩)) (not_le.2 hw)
  · rintro h ⟨v, hv, hn⟩
    exact Nat.cast_le.2 (not_lt.1 fun hw => hn (h v hv hw))

/-- The distance is at most the weight of every element of the trace dual outside `S.hat`. -/
theorem distance_le_weight {S : FieldStabCode p F ι} {v : Symp ι F}
    (hv : v ∈ Symp.traceDual p S.hat) (hn : v ∉ S.hat) : S.distance ≤ Symp.weight v :=
  iInf_le (fun v : {v : Symp ι F // v ∈ Symp.traceDual p S.hat ∧ v ∉ S.hat} =>
    (Symp.weight v.val : ℕ∞)) ⟨v, hv, hn⟩

/-- A `GF(q)` stabilizer is degenerate when it contains a nonidentity element of weight below
its distance. -/
def IsDegenerate (S : FieldStabCode p F ι) : Prop :=
  ∃ P ∈ S, P ≠ 1 ∧ (P.weight : ℕ∞) < S.distance

section Hilbert

variable [Fintype F] [DecidableEq ι]

/-- The code space `T(S)` of a `GF(q)` stabilizer: the states fixed by all its elements
(Gottesman, eq. (8.51), p. 132). -/
def codeSpace (S : FieldStabCode p F ι) : QCode (ι → F) :=
  FieldPauli.fixedSpace (S : Set (FieldPauli p F ι))

theorem mem_codeSpace {S : FieldStabCode p F ι} {ψ : (ι → F) → ℂ} :
    ψ ∈ S.codeSpace ↔ ∀ P ∈ S, FieldPauli.toMatrix P *ᵥ ψ = ψ :=
  Iff.rfl

theorem codeSpace_anti {S T : FieldStabCode p F ι} (h : S ≤ T) : T.codeSpace ≤ S.codeSpace :=
  FieldPauli.fixedSpace_anti h

@[simp] theorem codeSpace_bot : (⊥ : FieldStabCode p F ι).codeSpace = ⊤ := by
  refine eq_top_iff.2 fun ψ _ P hP => ?_
  rw [mem_bot.1 hP, map_one, Matrix.one_mulVec]

open Classical in
/-- The group average of the matrices of a `GF(q)` stabilizer. -/
def projector (S : FieldStabCode p F ι) : Matrix (ι → F) (ι → F) ℂ :=
  (Nat.card S : ℂ)⁻¹ • ∑ P ∈ Finset.univ.filter (· ∈ S), FieldPauli.toMatrix P

private theorem eq_projMatrix_of_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Submodule ℂ (n → ℂ)} {P : Matrix n n ℂ} (hH : P.IsHermitian)
    (hmem : ∀ ψ, P *ᵥ ψ ∈ Q) (hfix : ∀ ψ ∈ Q, P *ᵥ ψ = ψ) :
    P = Q.projMatrix := by
  apply Matrix.mulVecLin_injective
  refine LinearMap.ext fun φ => ?_
  simp only [Matrix.mulVecLin_apply]
  refine Matrix.eq_of_forall_star_dotProduct_eq (hmem φ) (Q.projMatrix_mulVec_mem φ) fun ψ hψ => ?_
  rw [Matrix.star_dotProduct_mulVec, hH.eq, hfix ψ hψ, Q.star_dotProduct_projMatrix_mulVec hψ]

/-- The group average of a `GF(q)` stabilizer is the orthogonal projector onto its code
space. -/
theorem projector_eq_projMatrix (S : FieldStabCode p F ι) :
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
      exact FieldPauli.conjTranspose_toMatrix P
  · intro ψ Q hQ
    have hmul : FieldPauli.toMatrix Q * S.projector = S.projector := by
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
    have hsum : ∑ P ∈ Finset.univ.filter (· ∈ S), FieldPauli.toMatrix P *ᵥ ψ =
        (Nat.card S : ℂ) • ψ := by
      calc ∑ P ∈ Finset.univ.filter (· ∈ S), FieldPauli.toMatrix P *ᵥ ψ
          = ∑ _P ∈ Finset.univ.filter (· ∈ S), ψ :=
            Finset.sum_congr rfl fun P hP => hψ P (Finset.mem_filter.1 hP).2
        _ = (Finset.univ.filter (· ∈ S)).card • ψ := Finset.sum_const _
        _ = (Nat.card S : ℂ) • ψ := by rw [hcard_eq, Nat.cast_smul_eq_nsmul]
    rw [hsum, smul_smul, inv_mul_cancel₀ S.card_ne_zero, one_smul]

/-- **Dimension of the code space**: `dim T(S) * |S| = q ^ n` (Gottesman, Proposition 8.5 and
the remark after Definition 8.6, p. 132). -/
theorem finrank_codeSpace_mul_card (S : FieldStabCode p F ι) :
    Module.finrank ℂ S.codeSpace * Nat.card S = Fintype.card F ^ Fintype.card ι := by
  classical
  have htr := congrArg Matrix.trace S.projector_eq_projMatrix
  rw [Submodule.trace_projMatrix, projector, Matrix.trace_smul, smul_eq_mul, Matrix.trace_sum]
    at htr
  have hsum : ∑ P ∈ Finset.univ.filter (· ∈ S), (FieldPauli.toMatrix P).trace =
      (Fintype.card F : ℂ) ^ Fintype.card ι := by
    rw [Finset.sum_eq_single (1 : FieldPauli p F ι)]
    · rw [map_one, Matrix.trace_one, Fintype.card_fun, Nat.cast_pow]
    · intro P hP hP1
      rw [FieldPauli.trace_toMatrix, ite_eq_right]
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

/-- The code space of a `GF(q)` stabilizer is nonzero. -/
theorem codeSpace_ne_bot (S : FieldStabCode p F ι) : S.codeSpace ≠ ⊥ := by
  intro h
  have h1 := S.finrank_codeSpace_mul_card
  rw [h, finrank_bot, zero_mul] at h1
  exact (pow_pos Fintype.card_pos _).ne h1

/-- The dimension of the code space in units of `p`: if `|F| = p ^ m`, then
`dim T(S) = p ^ (m n - r)` and `r ≤ m n`. -/
theorem finrank_codeSpace (S : FieldStabCode p F ι) :
    S.rank ≤ Module.finrank (ZMod p) F * Fintype.card ι ∧
      Module.finrank ℂ S.codeSpace =
        p ^ (Module.finrank (ZMod p) F * Fintype.card ι - S.rank) := by
  have hp := (Fact.out : p.Prime)
  have h := S.finrank_codeSpace_mul_card
  rw [S.card_eq, ← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod p),
    Nat.card_zmod, ← pow_mul] at h
  have hdvd : p ^ S.rank ∣ p ^ (Module.finrank (ZMod p) F * Fintype.card ι) :=
    ⟨_, by rw [← h, mul_comm]⟩
  have hle := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).1 hdvd
  refine ⟨hle, ?_⟩
  rw [← Nat.sub_add_cancel hle, pow_add] at h
  exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos _) h


/-- **Gottesman Proposition 8.5, second part** (p. 133): the `GF(q)` stabilizer of the code
space of a `GF(q)` stabilizer is the stabilizer itself, `S(T(S)) = S`. -/
theorem fieldPauliStabilizer_codeSpace (S : FieldStabCode p F ι) :
    QCode.fieldPauliStabilizer p S.codeSpace = S.toSubgroup := by
  classical
  let S' : FieldStabCode p F ι := QCode.fieldStabCode p S.codeSpace S.codeSpace_ne_bot
  have hle : S.toSubgroup ≤ S'.toSubgroup := fun P hP ψ hψ => hψ P hP
  have hcs : S'.codeSpace = S.codeSpace :=
    le_antisymm (codeSpace_anti hle) (QCode.le_fixedSpace_fieldPauliStabilizer S.codeSpace)
  have hcard : Nat.card S'.toSubgroup = Nat.card S.toSubgroup := by
    have h1 := S.finrank_codeSpace_mul_card
    have h2 := S'.finrank_codeSpace_mul_card
    rw [hcs] at h2
    have hpos : 0 < Module.finrank ℂ S.codeSpace :=
      Nat.pos_of_ne_zero fun h0 => S.codeSpace_ne_bot (Submodule.finrank_eq_zero.1 h0)
    exact Nat.eq_of_mul_eq_mul_left hpos (h2.trans h1.symm)
  exact (Subgroup.eq_of_le_of_card_ge hle hcard.le).symm

/-- A `GF(q)` stabilizer is determined by its code space. -/
theorem codeSpace_injective :
    Function.Injective (codeSpace : FieldStabCode p F ι → QCode (ι → F)) := fun S T h =>
  toSubgroup_injective (by
    rw [← fieldPauliStabilizer_codeSpace S, h, fieldPauliStabilizer_codeSpace])

/-- Elements of the normalizer preserve the code space. -/
theorem toMatrix_mulVec_mem_codeSpace {S : FieldStabCode p F ι} {N : FieldPauli p F ι}
    (hN : N ∈ S.normalizer) {ψ : (ι → F) → ℂ} (hψ : ψ ∈ S.codeSpace) :
    FieldPauli.toMatrix N *ᵥ ψ ∈ S.codeSpace := by
  intro Q hQ
  rw [Matrix.mulVec_mulVec, (GenPauli.toMatrix_commute (QuditPauli.phaseChar p) (hN Q hQ)).eq,
    ← Matrix.mulVec_mulVec, hψ Q hQ]

/-- **Detectable Pauli errors** of a `GF(q)` stabilizer code: a Pauli operator over `F` is
detectable by `T(S)` exactly when it lies outside `N(S)` or in `S` up to phase (Gottesman,
Theorem 8.6 and the remark before it that `GF(q)` stabilizer codes have the same properties,
pp. 132-133). -/
theorem toMatrix_mem_detectable_iff {S : FieldStabCode p F ι} {P : FieldPauli p F ι} :
    FieldPauli.toMatrix P ∈ QCode.detectable S.codeSpace ↔
      (P ∈ S.normalizer → P.toSymp ∈ S.hat) := by
  classical
  constructor
  · rintro ⟨c, hc⟩ hP
    have hact : ∀ φ ∈ S.codeSpace, FieldPauli.toMatrix P *ᵥ φ = c • φ := fun φ hφ =>
      Matrix.eq_of_forall_star_dotProduct_eq (toMatrix_mulVec_mem_codeSpace hP hφ)
        (S.codeSpace.smul_mem c hφ) fun ψ hψ => by
          rw [hc ψ hψ φ hφ, dotProduct_smul, smul_eq_mul]
    have hc_ne : c ≠ 0 := by
      intro hc0
      obtain ⟨ψ₀, hψ₀, hψ₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot S.codeSpace_ne_bot
      have h0 : FieldPauli.toMatrix P *ᵥ ψ₀ = 0 := by rw [hact ψ₀ hψ₀, hc0, zero_smul]
      have h1 : ψ₀ = 0 := by
        calc ψ₀ = FieldPauli.toMatrix (P⁻¹ * P) *ᵥ ψ₀ := by
              rw [inv_mul_cancel, map_one, one_mulVec]
          _ = FieldPauli.toMatrix P⁻¹ *ᵥ (FieldPauli.toMatrix P *ᵥ ψ₀) := by
              rw [map_mul, ← Matrix.mulVec_mulVec]
          _ = 0 := by rw [h0, Matrix.mulVec_zero]
      exact hψ₀_ne h1
    have hmul : FieldPauli.toMatrix P * S.projector = c • S.projector := by
      apply Matrix.mulVecLin_injective
      refine LinearMap.ext fun ψ => ?_
      simp only [Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec]
      exact hact _ (S.projector_eq_projMatrix ▸ S.codeSpace.projMatrix_mulVec_mem ψ)
    by_contra hnot
    have htr := congrArg Matrix.trace hmul
    rw [Matrix.trace_smul, smul_eq_mul] at htr
    conv_rhs at htr => rw [S.projector_eq_projMatrix, Submodule.trace_projMatrix]
    have htr0 : (FieldPauli.toMatrix P * S.projector).trace = 0 := by
      rw [projector, Matrix.mul_smul, Matrix.mul_sum, Matrix.trace_smul, smul_eq_mul,
        Matrix.trace_sum]
      have hsum0 : ∑ Q ∈ Finset.univ.filter (· ∈ S),
          (FieldPauli.toMatrix P * FieldPauli.toMatrix Q).trace = 0 := by
        refine Finset.sum_eq_zero fun Q hQ => ?_
        rw [← map_mul, FieldPauli.trace_toMatrix, ite_eq_right]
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
      refine ⟨QuditPauli.phaseChar p (-a), fun ψ _ φ hφ => ?_⟩
      have hPa : P = GenPauli.scalar (-a) * (GenPauli.scalar a * P) := by
        rw [← mul_assoc, ← GenPauli.scalar_add, neg_add_cancel, GenPauli.scalar_zero, one_mul]
      rw [hPa, map_mul, FieldPauli.toMatrix_scalar, Matrix.smul_mul, Matrix.one_mul,
        Matrix.smul_mulVec, hφ _ ha, dotProduct_smul, smul_eq_mul]
    · rw [mem_normalizer] at hP
      push Not at hP
      obtain ⟨Q, hQ, hnc⟩ := hP
      have hform : Algebra.trace (ZMod p) F (Symp.form Q.toSymp P.toSymp) ≠ 0 :=
        mt FieldPauli.commute_iff.2 hnc
      set ω : ℂ := QuditPauli.phaseChar p (Algebra.trace (ZMod p) F (Symp.form Q.toSymp P.toSymp))
      have hω_ne : ω ≠ 1 := fun h1 =>
        hform (QuditPauli.phaseChar_injective p
          (h1.trans (AddChar.map_zero_eq_one (QuditPauli.phaseChar p)).symm))
      refine ⟨0, fun ψ hψ φ hφ => ?_⟩
      rw [zero_mul]
      have hQpsi : (FieldPauli.toMatrix Q)ᴴ *ᵥ ψ = ψ := by
        rw [FieldPauli.conjTranspose_toMatrix]
        exact hψ Q⁻¹ (inv_mem hQ)
      have heq : star ψ ⬝ᵥ (FieldPauli.toMatrix P *ᵥ φ) =
          ω * (star ψ ⬝ᵥ (FieldPauli.toMatrix P *ᵥ φ)) := by
        calc star ψ ⬝ᵥ (FieldPauli.toMatrix P *ᵥ φ)
            = star ((FieldPauli.toMatrix Q)ᴴ *ᵥ ψ) ⬝ᵥ (FieldPauli.toMatrix P *ᵥ φ) := by
                rw [hQpsi]
          _ = star ψ ⬝ᵥ (FieldPauli.toMatrix Q *ᵥ (FieldPauli.toMatrix P *ᵥ φ)) :=
                (Matrix.star_dotProduct_mulVec _ _ _).symm
          _ = star ψ ⬝ᵥ ((FieldPauli.toMatrix Q * FieldPauli.toMatrix P) *ᵥ φ) := by
                rw [Matrix.mulVec_mulVec]
          _ = star ψ ⬝ᵥ ((ω • (FieldPauli.toMatrix P * FieldPauli.toMatrix Q)) *ᵥ φ) := by
                rw [GenPauli.toMatrix_mul_comm]; rfl
          _ = ω * (star ψ ⬝ᵥ (FieldPauli.toMatrix P *ᵥ (FieldPauli.toMatrix Q *ᵥ φ))) := by
                rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, dotProduct_smul, smul_eq_mul]
          _ = ω * (star ψ ⬝ᵥ (FieldPauli.toMatrix P *ᵥ φ)) := by rw [hφ Q hQ]
      have hsub : (ω - 1) * (star ψ ⬝ᵥ (FieldPauli.toMatrix P *ᵥ φ)) = 0 := by
        rw [sub_mul, one_mul, ← heq, sub_self]
      exact (mul_eq_zero.1 hsub).resolve_left (sub_ne_zero.2 hω_ne)

/-- The Hilbert-space distance predicate of `T(S)` agrees with `S.DistGE`. -/
theorem distGE_codeSpace_iff {S : FieldStabCode p F ι} {d : ℕ} :
    QCode.DistGE (X := fun _ : ι => F) S.codeSpace d ↔ S.DistGE d := by
  rw [QCode.distGE_iff_fieldPauli (p := p)]
  exact forall_congr' fun _ => ⟨fun h hP hw => toMatrix_mem_detectable_iff.1 (h hw) hP,
    fun h hw => toMatrix_mem_detectable_iff.2 fun hP => h hP hw⟩

/-- **The distance of a `GF(q)` stabilizer code** (Gottesman, Theorem 8.6 for `GF(q)`,
pp. 132-133): the Hilbert-space distance of `T(S)` on `q`-dimensional registers is the least
weight of an element of `N(S)` outside `S` up to phase. -/
theorem distance_codeSpace (S : FieldStabCode p F ι) :
    QCode.distance (X := fun _ : ι => F) S.codeSpace = S.distance := by
  refine le_antisymm (ENat.forall_natCast_le_iff_le.1 fun d hd => ?_)
    (ENat.forall_natCast_le_iff_le.1 fun d hd => ?_)
  · exact le_distance_iff.2 (distGE_codeSpace_iff.1 (QCode.le_distance_iff.1 hd))
  · exact QCode.le_distance_iff.2 (distGE_codeSpace_iff.2 (le_distance_iff.1 hd))

end Hilbert

omit [DecidableEq F] in
/-- The number of `GF(p)`-generators of a `GF(q)` stabilizer is at most `m n`, `q = p ^ m`. -/
theorem rank_le [Finite F] (S : FieldStabCode p F ι) :
    S.rank ≤ Module.finrank (ZMod p) F * Fintype.card ι := by
  classical
  cases nonempty_fintype F
  exact S.finrank_codeSpace.1

end FieldStabCode

/-! ### True `GF(q)` stabilizers (Definition 8.7) -/

namespace FieldStabCode

variable {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Algebra (ZMod p) F] {ι : Type*}
  [Fintype ι]

/-- A `GF(q)` stabilizer is **true** when its symplectic image is closed under multiplication by
the scalars of `GF(q)`, that is, is a `GF(q)`-linear subspace (Gottesman, Definition 8.7,
p. 133). -/
def IsTrue (S : FieldStabCode p F ι) : Prop :=
  ∀ v ∈ S.hat, ∀ c : F, c • v ∈ S.hat

/-- The symplectic image of a true `GF(q)` stabilizer, as a `GF(q)`-subspace. -/
def hatF (S : FieldStabCode p F ι) (hS : S.IsTrue) : Submodule F (Symp ι F) where
  carrier := S.hat
  add_mem' := S.hat.add_mem
  zero_mem' := S.hat.zero_mem
  smul_mem' c v hv := hS v hv c

theorem mem_hatF {S : FieldStabCode p F ι} {hS : S.IsTrue} {v : Symp ι F} :
    v ∈ S.hatF hS ↔ v ∈ S.hat :=
  Iff.rfl

theorem restrictScalars_hatF (S : FieldStabCode p F ι) (hS : S.IsTrue) :
    (S.hatF hS).restrictScalars (ZMod p) = S.hat :=
  rfl

/-- The number of independent generators of a true `GF(q)` stabilizer counted over `GF(q)`. -/
def rankF (S : FieldStabCode p F ι) (hS : S.IsTrue) : ℕ :=
  Module.finrank F (S.hatF hS)

/-- The number of encoded `q`-dimensional registers of a true `GF(q)` stabilizer, `n - r`. -/
def numLogicalF (S : FieldStabCode p F ι) (hS : S.IsTrue) : ℕ :=
  Fintype.card ι - S.rankF hS

/-- Over a prime field every stabilizer is true: `GF(p)`-multiples are powers (Gottesman, remark
after Definition 8.7, eq. (8.53), p. 133). -/
theorem isTrue_of_prime (S : FieldStabCode p (ZMod p) ι) : S.IsTrue :=
  fun _ hv c => S.hat.smul_mem c hv

variable [Finite F]

/-- The symplectic image of a true `GF(q)` stabilizer is isotropic for the `GF(q)` symplectic
form (Gottesman, Definition 8.7 and the remark after Theorem 8.7, pp. 133 and 136). -/
theorem isIsotropic_hatF (S : FieldStabCode p F ι) (hS : S.IsTrue) :
    Symp.IsIsotropic (S.hatF hS) :=
  (Symp.restrictScalars_le_traceDual_iff (p := p) _).1 fun _ hv _ hw =>
    S.trace_form_eq_zero hw hv

/-- For a true stabilizer, the symplectic image of the normalizer is the `GF(q)` symplectic
dual of `S.hat`. -/
theorem traceDual_hat_of_isTrue (S : FieldStabCode p F ι) (hS : S.IsTrue) :
    Symp.traceDual p S.hat = (Symp.dual (S.hatF hS)).restrictScalars (ZMod p) := by
  rw [← restrictScalars_hatF S hS, Symp.traceDual_restrictScalars]

/-- `r = m r_q`: the `GF(p)`-rank of a true stabilizer is `m = [GF(q) : GF(p)]` times its
`GF(q)`-rank. -/
theorem rank_eq_mul_rankF (S : FieldStabCode p F ι) (hS : S.IsTrue) :
    S.rank = Module.finrank (ZMod p) F * S.rankF hS := by
  let e : (S.hatF hS).restrictScalars (ZMod p) ≃ₗ[ZMod p] S.hatF hS :=
    { AddEquiv.refl _ with map_smul' := fun _ _ => rfl }
  rw [rank, rankF, ← restrictScalars_hatF S hS, e.finrank_eq, Module.finrank_mul_finrank]

/-- A true `GF(q)` stabilizer has at most `n` generators over `GF(q)`. -/
theorem rankF_le (S : FieldStabCode p F ι) (hS : S.IsTrue) : S.rankF hS ≤ Fintype.card ι := by
  have h := S.rank_le
  rw [S.rank_eq_mul_rankF hS] at h
  exact Nat.le_of_mul_le_mul_left h Module.finrank_pos

theorem rankF_add_numLogicalF (S : FieldStabCode p F ι) (hS : S.IsTrue) :
    S.rankF hS + S.numLogicalF hS = Fintype.card ι :=
  Nat.add_sub_cancel' (S.rankF_le hS)

/-- **Dimension of a true `GF(q)` stabilizer code** (Gottesman, Definition 8.7 and
Proposition 8.5, p. 133): a true stabilizer with `r` generators over `GF(q)` on `n` registers
encodes `k = n - r` registers, `dim T(S) = q ^ (n - r)`. -/
theorem finrank_codeSpace_of_isTrue [Fintype F] [DecidableEq F] [DecidableEq ι]
    (S : FieldStabCode p F ι) (hS : S.IsTrue) :
    Module.finrank ℂ S.codeSpace = Fintype.card F ^ S.numLogicalF hS := by
  have hq : Fintype.card F = p ^ Module.finrank (ZMod p) F := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
  rw [S.finrank_codeSpace.2, S.rank_eq_mul_rankF hS, ← Nat.mul_sub, pow_mul, hq]
  rfl

end FieldStabCode

/-! ### Stabilizers from isotropic subspaces, with the Weyl phase convention -/

namespace FieldStabCode

variable {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Algebra (ZMod p) F] {ι : Type*}
  [Fintype ι]

theorem two_ne_zero_of_odd (hp : Odd p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using h)
  have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).1 hdvd
  subst hp2
  exact (by decide : ¬ Odd 2) hp

variable (p) in
/-- The Pauli operator `ω^(tr (z · x) / 2) X^x Z^z` attached to a symplectic vector `(x | z)`,
the symmetric (Weyl) choice of phase, for odd `p`. -/
def weyl (v : Symp ι F) : FieldPauli p F ι :=
  ⟨Symp.x v, Symp.z v, (2 : ZMod p)⁻¹ * Algebra.trace (ZMod p) F (Symp.z v ⬝ᵥ Symp.x v)⟩

@[simp] theorem toSymp_weyl (v : Symp ι F) : (weyl p v).toSymp = v :=
  Symp.mk_x_z v

@[simp] theorem weyl_zero : weyl p (0 : Symp ι F) = 1 := by
  ext1 <;> simp [weyl]

/-- For odd `p`, the Weyl operators of two vectors orthogonal for the trace form multiply to
the Weyl operator of the sum. -/
theorem weyl_mul_weyl (hp : Odd p) {v w : Symp ι F}
    (h : Algebra.trace (ZMod p) F (Symp.form v w) = 0) :
    weyl p v * weyl p w = weyl p (v + w) := by
  have h2 : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ (two_ne_zero_of_odd hp)
  rw [Symp.form_apply, map_sub, sub_eq_zero] at h
  ext1
  · rfl
  · rfl
  · simp only [weyl, GenPauli.mul_phase, map_add, add_dotProduct, dotProduct_add,
      LinearMap.toAddMonoidHom_coe]
    rw [dotProduct_comm (Symp.x v) (Symp.z w)] at h
    linear_combination (2 : ZMod p)⁻¹ * h -
      (Algebra.trace (ZMod p) F (Symp.z v ⬝ᵥ Symp.x w)) * h2

/-- **Stabilizers from isotropic subspaces.** For odd `p`, every `GF(p)`-subspace of
`GF(q)^n × GF(q)^n` isotropic for the trace form is the symplectic image of a `GF(q)`
stabilizer: the Weyl operators of its vectors (Gottesman, Section 8.2.1). -/
def ofIsotropic (hp : Odd p) (W : Submodule (ZMod p) (Symp ι F))
    (hW : W ≤ Symp.traceDual p W) : FieldStabCode p F ι where
  toSubgroup :=
    { carrier := {P | ∃ v ∈ W, P = weyl p v}
      mul_mem' := by
        rintro _ _ ⟨v, hv, rfl⟩ ⟨w, hw, rfl⟩
        exact ⟨v + w, W.add_mem hv hw, weyl_mul_weyl hp (hW hw _ hv)⟩
      one_mem' := ⟨0, W.zero_mem, weyl_zero.symm⟩
      inv_mem' := by
        rintro _ ⟨v, hv, rfl⟩
        refine ⟨-v, W.neg_mem hv, ?_⟩
        refine inv_eq_of_mul_eq_one_right ?_
        rw [weyl_mul_weyl hp, add_neg_cancel, weyl_zero]
        rw [map_neg, map_neg, hW hv _ hv, neg_zero] }
  trivial_scalar a ha := by
    obtain ⟨v, -, hv⟩ := ha
    have h0 : v = 0 := by
      have := congrArg GenPauli.toSymp hv
      rwa [GenPauli.toSymp_scalar, toSymp_weyl, eq_comm] at this
    rw [h0, weyl_zero, GenPauli.scalar_eq_one] at hv
    exact hv

/-- The symplectic image of `ofIsotropic hp W hW` is `W`. -/
@[simp] theorem hat_ofIsotropic (hp : Odd p) (W : Submodule (ZMod p) (Symp ι F))
    (hW : W ≤ Symp.traceDual p W) : (ofIsotropic hp W hW).hat = W := by
  ext v
  constructor
  · rintro ⟨P, ⟨w, hw, rfl⟩, rfl⟩
    rwa [toSymp_weyl]
  · intro hv
    exact ⟨weyl p v, ⟨v, hv, rfl⟩, toSymp_weyl v⟩

variable [Finite F]

/-- **True stabilizers from `GF(q)`-isotropic subspaces.** For odd `p`, every `GF(q)`-subspace
isotropic for the `GF(q)` symplectic form is the symplectic image of a true `GF(q)` stabilizer
(Gottesman, Definition 8.7, p. 133). -/
def ofIsotropicF (hp : Odd p) (W : Submodule F (Symp ι F)) (hW : Symp.IsIsotropic W) :
    FieldStabCode p F ι :=
  ofIsotropic hp (W.restrictScalars (ZMod p))
    ((Symp.restrictScalars_le_traceDual_iff (p := p) W).2 hW)

theorem hat_ofIsotropicF (hp : Odd p) (W : Submodule F (Symp ι F)) (hW : Symp.IsIsotropic W) :
    (ofIsotropicF hp W hW).hat = W.restrictScalars (ZMod p) :=
  hat_ofIsotropic _ _ _

theorem isTrue_ofIsotropicF (hp : Odd p) (W : Submodule F (Symp ι F))
    (hW : Symp.IsIsotropic W) : (ofIsotropicF hp W hW).IsTrue := by
  intro v hv c
  rw [hat_ofIsotropicF] at hv ⊢
  exact W.smul_mem c hv

theorem hatF_ofIsotropicF (hp : Odd p) (W : Submodule F (Symp ι F)) (hW : Symp.IsIsotropic W) :
    (ofIsotropicF hp W hW).hatF (isTrue_ofIsotropicF hp W hW) = W := by
  ext v
  rw [mem_hatF, hat_ofIsotropicF, Submodule.restrictScalars_mem]

theorem rankF_ofIsotropicF (hp : Odd p) (W : Submodule F (Symp ι F)) (hW : Symp.IsIsotropic W) :
    (ofIsotropicF hp W hW).rankF (isTrue_ofIsotropicF hp W hW) = Module.finrank F W := by
  rw [rankF, hatF_ofIsotropicF]

end FieldStabCode

/-! ### The CSS construction over `GF(q)` (Theorem 8.7) -/

namespace Symp

variable {F : Type*} [Field F] {ι : Type*} [Fintype ι]

/-- The `GF(q)`-subspace `{(η | γ) : η ∈ C₂^⊥, γ ∈ C₁^⊥}` of the CSS construction
(Gottesman, Section 8.3.1, p. 135). -/
def cssSubspace (C₁ C₂ : LinearCode F ι) : Submodule F (Symp ι F) :=
  C₂.dual.comap x ⊓ C₁.dual.comap z

theorem mem_cssSubspace {C₁ C₂ : LinearCode F ι} {v : Symp ι F} :
    v ∈ cssSubspace C₁ C₂ ↔ x v ∈ C₂.dual ∧ z v ∈ C₁.dual :=
  Iff.rfl

/-- The symplectic dual of the CSS subspace: `(x | z)` with `x ∈ C₁` and `z ∈ C₂`
(Gottesman, proof of Theorem 8.7, p. 136). -/
theorem mem_dual_cssSubspace {C₁ C₂ : LinearCode F ι} {v : Symp ι F} :
    v ∈ dual (cssSubspace C₁ C₂) ↔ x v ∈ C₁ ∧ z v ∈ C₂ := by
  rw [mem_dual]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rw [← LinearCode.dual_dual C₁, LinearCode.mem_dual]
      intro γ hγ
      have h1 := h (mk 0 γ) ⟨by simp, by simpa using hγ⟩
      rw [form_apply] at h1
      simpa using h1
    · rw [← LinearCode.dual_dual C₂, LinearCode.mem_dual]
      intro η hη
      have h1 := h (mk η 0) ⟨by simpa using hη, by simp⟩
      rw [form_apply] at h1
      simpa using h1
  · rintro ⟨hx, hz⟩ s ⟨hs1, hs2⟩
    have e1 : x v ⬝ᵥ z s = 0 := LinearCode.mem_dual.1 hs2 _ hx
    have e2 : z v ⬝ᵥ x s = 0 := LinearCode.mem_dual.1 hs1 _ hz
    rw [form_apply, dotProduct_comm, e1, dotProduct_comm, e2, sub_zero]

/-- The CSS subspace is isotropic when `C₁^⊥ ≤ C₂`. -/
theorem isIsotropic_cssSubspace {C₁ C₂ : LinearCode F ι} (h : C₁.dual ≤ C₂) :
    IsIsotropic (cssSubspace C₁ C₂) := by
  have h' : C₂.dual ≤ C₁ := by
    have := LinearCode.dual_anti h
    rwa [LinearCode.dual_dual] at this
  rw [isIsotropic_iff_le_dual]
  intro v hv
  rw [mem_dual_cssSubspace]
  exact ⟨h' hv.1, h hv.2⟩

/-- The CSS subspace is the product `C₂^⊥ × C₁^⊥`. -/
def cssSubspaceEquiv (C₁ C₂ : LinearCode F ι) :
    cssSubspace C₁ C₂ ≃ₗ[F] C₂.dual × C₁.dual where
  toFun v := (⟨x v.val, v.property.1⟩, ⟨z v.val, v.property.2⟩)
  invFun w := ⟨mk w.1.val w.2.val, by simp [mem_cssSubspace, w.1.property, w.2.property]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := Subtype.ext (mk_x_z v.val)
  right_inv _ := rfl

theorem finrank_cssSubspace (C₁ C₂ : LinearCode F ι) :
    Module.finrank F (cssSubspace C₁ C₂) + Module.finrank F C₁ + Module.finrank F C₂ =
      2 * Fintype.card ι := by
  rw [(cssSubspaceEquiv C₁ C₂).finrank_eq, Module.finrank_prod]
  have h1 := LinearCode.finrank_dual_add_finrank C₁
  have h2 := LinearCode.finrank_dual_add_finrank C₂
  omega

end Symp

namespace FieldStabCode

variable {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Algebra (ZMod p) F] {ι : Type*}
  [Fintype ι]

/-- **The `GF(q)` CSS code** (Gottesman, Section 8.3.1 and Theorem 8.7, p. 135): for linear
codes `C₁, C₂` over `GF(q)` with `C₁^⊥ ≤ C₂`, the stabilizer generated by all `⊗ Z^γ_j`,
`γ ∈ C₁^⊥`, and all `⊗ X^η_j`, `η ∈ C₂^⊥`: the operators `X^η Z^γ` with trivial phase. -/
def ofCSS {C₁ C₂ : LinearCode F ι} (h : C₁.dual ≤ C₂) : FieldStabCode p F ι where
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
  trivial_scalar a ha := ha.2.2

theorem mem_ofCSS {C₁ C₂ : LinearCode F ι} {h : C₁.dual ≤ C₂} {P : FieldPauli p F ι} :
    P ∈ ofCSS h ↔ P.x ∈ C₂.dual ∧ P.z ∈ C₁.dual ∧ P.phase = 0 :=
  Iff.rfl

/-- The symplectic image of the `GF(q)` CSS code is the CSS subspace. -/
theorem hat_ofCSS {C₁ C₂ : LinearCode F ι} (h : C₁.dual ≤ C₂) :
    (ofCSS (p := p) h).hat = (Symp.cssSubspace C₁ C₂).restrictScalars (ZMod p) := by
  ext v
  rw [Submodule.restrictScalars_mem, Symp.mem_cssSubspace]
  constructor
  · rintro ⟨P, hP, rfl⟩
    exact ⟨hP.1, hP.2.1⟩
  · rintro ⟨hx, hz⟩
    exact ⟨GenPauli.ofSymp v, ⟨hx, hz, rfl⟩, GenPauli.toSymp_ofSymp v⟩

/-- The `GF(q)` CSS code is a true `GF(q)` stabilizer code (Gottesman, proof of Theorem 8.7,
p. 136). -/
theorem isTrue_ofCSS {C₁ C₂ : LinearCode F ι} (h : C₁.dual ≤ C₂) : (ofCSS (p := p) h).IsTrue := by
  intro v hv c
  rw [hat_ofCSS] at hv ⊢
  exact (Symp.cssSubspace C₁ C₂).smul_mem c hv

theorem hatF_ofCSS {C₁ C₂ : LinearCode F ι} (h : C₁.dual ≤ C₂) :
    (ofCSS (p := p) h).hatF (isTrue_ofCSS h) = Symp.cssSubspace C₁ C₂ := by
  ext v
  rw [mem_hatF, hat_ofCSS, Submodule.restrictScalars_mem]

/-- The `GF(q)`-rank of the CSS code: `(n - k₁) + (n - k₂)` generators (Gottesman, proof of
Theorem 8.7, p. 136). -/
theorem rankF_ofCSS {C₁ C₂ : LinearCode F ι} (h : C₁.dual ≤ C₂) :
    (ofCSS (p := p) h).rankF (isTrue_ofCSS h) + Module.finrank F C₁ + Module.finrank F C₂ =
      2 * Fintype.card ι := by
  rw [rankF, hatF_ofCSS]
  exact Symp.finrank_cssSubspace C₁ C₂

variable [Finite F]

/-- **Gottesman Theorem 8.7, number of encoded registers** (p. 136): the `GF(q)` CSS code of an
`[n, k₁]_q` code and an `[n, k₂]_q` code encodes `k₁ + k₂ - n` registers. -/
theorem numLogicalF_ofCSS_add {C₁ C₂ : LinearCode F ι} (h : C₁.dual ≤ C₂) :
    (ofCSS (p := p) h).numLogicalF (isTrue_ofCSS h) + Fintype.card ι =
      Module.finrank F C₁ + Module.finrank F C₂ := by
  have h1 := rankF_ofCSS (p := p) h
  have h2 := (ofCSS (p := p) h).rankF_add_numLogicalF (isTrue_ofCSS h)
  omega

/-- The normalizer of the CSS code: `(x | z)` with `x ∈ C₁`, `z ∈ C₂`. -/
theorem mem_traceDual_hat_ofCSS {C₁ C₂ : LinearCode F ι} (h : C₁.dual ≤ C₂) {v : Symp ι F} :
    v ∈ Symp.traceDual p (ofCSS (p := p) h).hat ↔ Symp.x v ∈ C₁ ∧ Symp.z v ∈ C₂ := by
  rw [hat_ofCSS, Symp.traceDual_restrictScalars, Submodule.restrictScalars_mem,
    Symp.mem_dual_cssSubspace]

variable [DecidableEq F]

omit [Finite F] in
private theorem hammingNorm_x_le_weight (v : Symp ι F) :
    hammingNorm (Symp.x v) ≤ Symp.weight v := by
  refine Finset.card_le_card fun i hi => ?_
  rw [Finset.mem_filter] at hi
  exact Symp.mem_support.2 (Or.inl hi.2)

omit [Finite F] in
private theorem hammingNorm_z_le_weight (v : Symp ι F) :
    hammingNorm (Symp.z v) ≤ Symp.weight v := by
  refine Finset.card_le_card fun i hi => ?_
  rw [Finset.mem_filter] at hi
  exact Symp.mem_support.2 (Or.inr hi.2)

omit [Finite F] in
theorem weight_mk_zero_right (x : ι → F) : Symp.weight (Symp.mk x 0) = hammingNorm x := by
  rw [Symp.weight, Symp.support_mk, hammingNorm]
  exact congrArg Finset.card (Finset.ext fun i => by simp)

omit [Finite F] in
theorem weight_mk_zero_left (z : ι → F) : Symp.weight (Symp.mk 0 z) = hammingNorm z := by
  rw [Symp.weight, Symp.support_mk, hammingNorm]
  exact congrArg Finset.card (Finset.ext fun i => by simp)

/-- **Gottesman Theorem 8.7, distance** (p. 136): the `GF(q)` CSS code has distance at least `d`
as soon as every word of `C₁` outside `C₂^⊥` and every word of `C₂` outside `C₁^⊥` has weight at
least `d`; this is the case for `d = min d₁ d₂`. -/
theorem distGE_ofCSS {C₁ C₂ : LinearCode F ι} (h : C₁.dual ≤ C₂) {d : ℕ}
    (hX : ∀ x ∈ C₁, x ∉ C₂.dual → d ≤ hammingNorm x)
    (hZ : ∀ z ∈ C₂, z ∉ C₁.dual → d ≤ hammingNorm z) : (ofCSS (p := p) h).DistGE d := by
  rw [distGE_iff_symp]
  intro v hv hw
  rw [mem_traceDual_hat_ofCSS] at hv
  rw [hat_ofCSS, Submodule.restrictScalars_mem, Symp.mem_cssSubspace]
  by_contra hn
  rw [not_and_or] at hn
  rcases hn with hn | hn
  · exact absurd ((hX _ hv.1 hn).trans (hammingNorm_x_le_weight v)) (not_le.2 hw)
  · exact absurd ((hZ _ hv.2 hn).trans (hammingNorm_z_le_weight v)) (not_le.2 hw)

/-- **Gottesman Theorem 8.7** (p. 135): the distance of the `GF(q)` CSS code of an
`[n, k₁, d₁]_q` code and an `[n, k₂, d₂]_q` code is at least `min d₁ d₂`. -/
theorem min_minDist_le_distance_ofCSS {C₁ C₂ : LinearCode F ι} (h : C₁.dual ≤ C₂) :
    min (ClassicalCode.minDist (C₁ : Set (ι → F))) (ClassicalCode.minDist (C₂ : Set (ι → F))) ≤
      (ofCSS (p := p) h).distance := by
  refine le_iInf fun ⟨v, hv, hn⟩ => ?_
  rw [mem_traceDual_hat_ofCSS] at hv
  rw [hat_ofCSS, Submodule.restrictScalars_mem, Symp.mem_cssSubspace, not_and_or] at hn
  rcases hn with hn | hn
  · refine (min_le_left _ _).trans
      ((LinearCode.minDist_le_hammingNorm C₁ hv.1 fun h0 => hn ?_).trans
        (Nat.cast_le.2 (hammingNorm_x_le_weight v)))
    rw [h0]
    exact C₂.dual.zero_mem
  · refine (min_le_right _ _).trans
      ((LinearCode.minDist_le_hammingNorm C₂ hv.2 fun h0 => hn ?_).trans
        (Nat.cast_le.2 (hammingNorm_z_le_weight v)))
    rw [h0]
    exact C₁.dual.zero_mem

/-- **Gottesman Theorem 8.7, Hilbert space** (p. 135): the code space of the `GF(q)` CSS code of
an `[n, k₁]_q` and an `[n, k₂]_q` code has dimension `q ^ (k₁ + k₂ - n)`. -/
theorem finrank_codeSpace_ofCSS [Fintype F] [DecidableEq ι] {C₁ C₂ : LinearCode F ι}
    (h : C₁.dual ≤ C₂) :
    Module.finrank ℂ (ofCSS (p := p) h).codeSpace =
      Fintype.card F ^ (Module.finrank F C₁ + Module.finrank F C₂ - Fintype.card ι) := by
  rw [finrank_codeSpace_of_isTrue _ (isTrue_ofCSS h)]
  congr 1
  have := numLogicalF_ofCSS_add (p := p) h
  omega

/-- **Gottesman Theorem 8.7** (p. 135), as a statement about quantum codes: for an `[n, k₁]_q`
code `C₁` and an `[n, k₂]_q` code `C₂` with `C₁^⊥ ≤ C₂` whose words outside `C₂^⊥`, resp.
`C₁^⊥`, have weight at least `d`, the code space is an `[[n, k₁ + k₂ - n, d]]_q` code. -/
theorem hasParams_codeSpace_ofCSS [Fintype F] [DecidableEq ι] {C₁ C₂ : LinearCode F ι}
    (h : C₁.dual ≤ C₂) {d : ℕ}
    (hX : ∀ x ∈ C₁, x ∉ C₂.dual → d ≤ hammingNorm x)
    (hZ : ∀ z ∈ C₂, z ∉ C₁.dual → d ≤ hammingNorm z) :
    QCode.HasParams (X := fun _ : ι => F) (ofCSS (p := p) h).codeSpace
      (Fintype.card F ^ (Module.finrank F C₁ + Module.finrank F C₂ - Fintype.card ι)) d :=
  ⟨finrank_codeSpace_ofCSS h, distGE_codeSpace_iff.2 (distGE_ofCSS h hX hZ)⟩

end FieldStabCode

/-! ### Polynomial codes (Definition 8.9, Theorem 8.8) -/

namespace LinearCode

open Polynomial

variable {F ι : Type} [Field F]

/-- Multiplication of the `i`-th coordinate by `α i ^ k`, for nonzero nodes `α`. -/
def nodePowScale (α : ι → F) (h0 : ∀ i, α i ≠ 0) (k : ℕ) : (ι → F) ≃ₗ[F] (ι → F) where
  toFun v i := α i ^ k * v i
  invFun v i := v i / α i ^ k
  left_inv _ := funext fun i => mul_div_cancel_left₀ _ (pow_ne_zero k (h0 i))
  right_inv _ := funext fun i => mul_div_cancel₀ _ (pow_ne_zero k (h0 i))
  map_add' _ _ := funext fun _ => mul_add _ _ _
  map_smul' _ _ := funext fun _ => mul_left_comm _ _ _

/-- The code `C₂^⊥` of the polynomial code with parameters `(n, k₁, k₂)`: the evaluations at the
nonzero nodes `α` of the polynomials of degree less than `k₁` whose coefficients of
`1, x, ..., x ^ (k₂ - 1)` vanish (Gottesman, text after Definition 8.9, p. 137). It is the
Reed-Solomon code of dimension `k₁ - k₂` with the `i`-th coordinate scaled by `α i ^ k₂`. -/
def lowVanishingCode (α : ι → F) (h0 : ∀ i, α i ≠ 0) (k₁ k₂ : ℕ) : LinearCode F ι :=
  (reedSolomon α (k₁ - k₂)).map (nodePowScale α h0 k₂).toLinearMap

theorem mem_lowVanishingCode {α : ι → F} {h0 : ∀ i, α i ≠ 0} {k₁ k₂ : ℕ} (hk : k₂ ≤ k₁)
    {v : ι → F} :
    v ∈ lowVanishingCode α h0 k₁ k₂ ↔
      ∃ f : F[X], f.degree < k₁ ∧ (∀ j < k₂, f.coeff j = 0) ∧ ∀ i, f.eval (α i) = v i := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨g, hg, hgu⟩ := mem_reedSolomon.1 hu
    refine ⟨X ^ k₂ * g, ?_, fun j hj => ?_, fun i => ?_⟩
    · rw [degree_lt_iff_coeff_zero] at hg ⊢
      intro m hm
      rw [coeff_X_pow_mul']
      split_ifs with h
      · exact hg _ (by omega)
      · rfl
    · rw [coeff_X_pow_mul']
      split_ifs with h
      · omega
      · rfl
    · simp [nodePowScale, hgu i]
  · rintro ⟨f, hf, hlow, hfv⟩
    obtain ⟨g, rfl⟩ : X ^ k₂ ∣ f := X_pow_dvd_iff.2 hlow
    refine ⟨fun i => g.eval (α i), mem_reedSolomon.2 ⟨g, ?_, fun _ => rfl⟩, funext fun i => ?_⟩
    · rw [degree_lt_iff_coeff_zero] at hf ⊢
      intro m hm
      have h1 := hf (m + k₂) (by omega)
      rw [coeff_X_pow_mul'] at h1
      split_ifs at h1 with h
      · rwa [Nat.add_sub_cancel] at h1
      · omega
    · simp [nodePowScale, ← hfv i]

/-- `C₂^⊥ ≤ C₁`: the polynomials defining `C₂^⊥` have degree less than `k₁` (Gottesman, text
after Definition 8.9, p. 137). -/
theorem lowVanishingCode_le_reedSolomon (α : ι → F) (h0 : ∀ i, α i ≠ 0) {k₁ k₂ : ℕ}
    (hk : k₂ ≤ k₁) : lowVanishingCode α h0 k₁ k₂ ≤ reedSolomon α k₁ := by
  intro v hv
  obtain ⟨f, hf, -, hfv⟩ := (mem_lowVanishingCode hk).1 hv
  exact mem_reedSolomon.2 ⟨f, hf, hfv⟩

/-- Without vanishing condition the code is the Reed-Solomon code. -/
theorem lowVanishingCode_zero (α : ι → F) (h0 : ∀ i, α i ≠ 0) (k : ℕ) :
    lowVanishingCode α h0 k 0 = reedSolomon α k := by
  ext v
  rw [mem_lowVanishingCode (Nat.zero_le k), mem_reedSolomon]
  exact exists_congr fun f => ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, fun j hj => absurd hj
    (Nat.not_lt_zero j), h.2⟩⟩

/-- **Link with the Aharonov-Ben-Or polynomial code.** For `k₂ = 1`, `k₁ = d + 1`, the code
`C₂^⊥` is the code of evaluations of polynomials of degree at most `d` vanishing at `0` used in
`FTQCLean.FT.AharonovBenOr.PolynomialCSS`. -/
theorem lowVanishingCode_one_eq_zeroLabelCode (α : ι → F) (h0 : ∀ i, α i ≠ 0) (d : ℕ) :
    lowVanishingCode α h0 (d + 1) 1 = FTQCLean.AharonovBenOr.zeroLabelCode α h0 d := by
  ext v
  rw [mem_lowVanishingCode (by omega), FTQCLean.AharonovBenOr.mem_zeroLabelCode]
  refine exists_congr fun f => and_congr ?_ (and_congr ?_ Iff.rfl)
  · rw [degree_lt_iff_coeff_zero, natDegree_le_iff_coeff_eq_zero]
    exact forall_congr' fun m => ⟨fun h hm => h (by omega), fun h hm => h (by omega)⟩
  · rw [← coeff_zero_eq_eval_zero]
    exact ⟨fun h => h 0 Nat.one_pos, fun h j hj => by rwa [Nat.lt_one_iff.1 hj]⟩

variable [Fintype ι]

/-- The dimension of `C₂^⊥` is `k₁ - k₂` for distinct nodes. -/
theorem finrank_lowVanishingCode {α : ι → F} (hinj : Function.Injective α) (h0 : ∀ i, α i ≠ 0)
    {k₁ k₂ : ℕ} (hk : k₁ - k₂ ≤ Fintype.card ι) :
    Module.finrank F (lowVanishingCode α h0 k₁ k₂) = k₁ - k₂ := by
  rw [lowVanishingCode, LinearEquiv.finrank_map_eq, finrank_reedSolomon hinj hk]

/-- **Distance of `C₂`** (Gottesman, proof of Theorem 8.8, p. 137): a word orthogonal to `C₂^⊥`
supported on at most `k₁ - k₂` coordinates is zero. On its support `s` the Lagrange basis
polynomial `ℓ_j` of a point `j` of `s` has degree less than `|s| ≤ k₁ - k₂`, so `x ^ k₂ ℓ_j`
defines a word of `C₂^⊥`, whose product with the given word is `α_j ^ k₂` times its `j`-th
coordinate. -/
theorem eq_zero_of_mem_dual_lowVanishingCode [DecidableEq F] {α : ι → F}
    (hinj : Function.Injective α) {h0 : ∀ i, α i ≠ 0} {k₁ k₂ : ℕ} {z : ι → F}
    (hz : z ∈ (lowVanishingCode α h0 k₁ k₂).dual) (hw : hammingNorm z ≤ k₁ - k₂) : z = 0 := by
  classical
  set s : Finset ι := univ.filter fun i => z i ≠ 0 with hs_def
  have hs : s.card ≤ k₁ - k₂ := hw
  funext j
  by_contra hj
  have hj' : z j ≠ 0 := hj
  have hjs : j ∈ s := by simp [s, hj']
  set b := Lagrange.basis s α j
  have hdeg : b.degree < ((k₁ - k₂ : ℕ) : WithBot ℕ) := by
    have hnat := Lagrange.natDegree_basis hinj.injOn hjs
    have hpos : 0 < s.card := Finset.card_pos.2 ⟨j, hjs⟩
    refine degree_le_natDegree.trans_lt ?_
    rw [hnat]
    exact_mod_cast (by omega : s.card - 1 < k₁ - k₂)
  have hmem : (fun i => α i ^ k₂ * b.eval (α i)) ∈ lowVanishingCode α h0 k₁ k₂ :=
    ⟨fun i => b.eval (α i), mem_reedSolomon.2 ⟨b, hdeg, fun _ => rfl⟩, rfl⟩
  have hdot := LinearCode.mem_dual.1 hz _ hmem
  have hsum : (fun i => α i ^ k₂ * b.eval (α i)) ⬝ᵥ z = α j ^ k₂ * z j := by
    rw [dotProduct, Finset.sum_eq_single j]
    · rw [Lagrange.eval_basis_self hinj.injOn hjs, mul_one]
    · intro i _ hij
      by_cases hi : i ∈ s
      · rw [Lagrange.eval_basis_of_ne (Ne.symm hij) hi, mul_zero, zero_mul]
      · have hzi : z i = 0 := by simpa [s] using hi
        rw [hzi, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ j) h
  rw [hsum] at hdot
  exact hj ((mul_eq_zero.1 hdot).resolve_left (pow_ne_zero _ (h0 j)))

/-- Every nonzero word of `C₂` has weight at least `k₁ - k₂ + 1` (Gottesman, proof of
Theorem 8.8, p. 137). -/
theorem le_hammingNorm_of_mem_dual_lowVanishingCode [DecidableEq F] {α : ι → F}
    (hinj : Function.Injective α) {h0 : ∀ i, α i ≠ 0} {k₁ k₂ : ℕ} {z : ι → F}
    (hz : z ∈ (lowVanishingCode α h0 k₁ k₂).dual) (hz0 : z ≠ 0) :
    k₁ - k₂ + 1 ≤ hammingNorm z := by
  by_contra h
  exact hz0 (eq_zero_of_mem_dual_lowVanishingCode hinj hz (by omega))

/-- Every nonzero word of the dual of the Reed-Solomon code of dimension `k` has weight at least
`k + 1` (the case `k₂ = 0`). -/
theorem le_hammingNorm_of_mem_dual_reedSolomon [DecidableEq F] {α : ι → F}
    (hinj : Function.Injective α) (h0 : ∀ i, α i ≠ 0) {k : ℕ} {z : ι → F}
    (hz : z ∈ (reedSolomon α k).dual) (hz0 : z ≠ 0) : k + 1 ≤ hammingNorm z := by
  rw [← lowVanishingCode_zero α h0 k] at hz
  simpa using le_hammingNorm_of_mem_dual_lowVanishingCode hinj hz hz0

/-- The CSS condition `C₁^⊥ ≤ C₂` of the polynomial code. -/
theorem dual_reedSolomon_le_dual (α : ι → F) (h0 : ∀ i, α i ≠ 0) {k₁ k₂ : ℕ} (hk : k₂ ≤ k₁) :
    (reedSolomon α k₁).dual ≤ (lowVanishingCode α h0 k₁ k₂).dual :=
  LinearCode.dual_anti (lowVanishingCode_le_reedSolomon α h0 hk)

end LinearCode

namespace FieldStabCode

open Polynomial LinearCode

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (ZMod p) F] {ι : Type}
  [Fintype ι]

/-- **The polynomial code** with parameters `(n, k₁, k₂)` over `GF(q)` (Gottesman,
Definition 8.9, p. 136): the `GF(q)` CSS code of the Reed-Solomon code `C₁` of dimension `k₁`
at the distinct nonzero nodes `α`, and of the code `C₂` dual to the evaluations of the
polynomials of degree less than `k₁` with vanishing coefficients below `x ^ k₂`. Its stabilizer
is generated by `X^η`, `η ∈ C₂^⊥`, and `Z^γ`, `γ ∈ C₁^⊥`; its basis codewords are the
superpositions (8.67) over the high coefficients `β_{k₂}, ..., β_{k₁ - 1}`.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/galois_polynomial> -/
def polynomialCode (α : ι → F) (h0 : ∀ i, α i ≠ 0) (k₁ k₂ : ℕ) (hk : k₂ ≤ k₁) :
    FieldStabCode p F ι :=
  ofCSS (dual_reedSolomon_le_dual α h0 hk)

variable {α : ι → F} {h0 : ∀ i, α i ≠ 0} {k₁ k₂ : ℕ} {hk : k₂ ≤ k₁}

/-- The polynomial code is a true `GF(q)` stabilizer code (Gottesman, Theorem 8.8, p. 137). -/
theorem isTrue_polynomialCode : (polynomialCode (p := p) α h0 k₁ k₂ hk).IsTrue :=
  isTrue_ofCSS _

/-- The polynomial code encodes `k₂` registers (Gottesman, Theorem 8.8 and the text after
Definition 8.9, p. 137). -/
theorem numLogicalF_polynomialCode [Finite F] (hinj : Function.Injective α)
    (hn : k₁ ≤ Fintype.card ι) :
    (polynomialCode (p := p) α h0 k₁ k₂ hk).numLogicalF isTrue_polynomialCode = k₂ := by
  have h := numLogicalF_ofCSS_add (p := p) (dual_reedSolomon_le_dual α h0 hk)
  have h1 := finrank_reedSolomon hinj hn
  have h2 := LinearCode.finrank_dual_add_finrank (lowVanishingCode α h0 k₁ k₂)
  rw [finrank_lowVanishingCode hinj h0 (by omega)] at h2
  change (polynomialCode (p := p) α h0 k₁ k₂ hk).numLogicalF isTrue_polynomialCode +
    Fintype.card ι = _ at h
  omega

/-- The code space of the polynomial code has dimension `q ^ k₂`. -/
theorem finrank_codeSpace_polynomialCode [Fintype F] [DecidableEq F] [DecidableEq ι]
    (hinj : Function.Injective α) (hn : k₁ ≤ Fintype.card ι) :
    Module.finrank ℂ (polynomialCode (p := p) α h0 k₁ k₂ hk).codeSpace =
      Fintype.card F ^ k₂ := by
  rw [finrank_codeSpace_of_isTrue _ isTrue_polynomialCode, numLogicalF_polynomialCode hinj hn]

theorem mem_hat_polynomialCode {v : Symp ι F} :
    v ∈ (polynomialCode (p := p) α h0 k₁ k₂ hk).hat ↔
      Symp.x v ∈ lowVanishingCode α h0 k₁ k₂ ∧ Symp.z v ∈ (reedSolomon α k₁).dual := by
  rw [polynomialCode, hat_ofCSS, Submodule.restrictScalars_mem, Symp.mem_cssSubspace,
    LinearCode.dual_dual]

theorem mem_traceDual_hat_polynomialCode [Finite F] {v : Symp ι F} :
    v ∈ Symp.traceDual p (polynomialCode (p := p) α h0 k₁ k₂ hk).hat ↔
      Symp.x v ∈ reedSolomon α k₁ ∧ Symp.z v ∈ (lowVanishingCode α h0 k₁ k₂).dual :=
  mem_traceDual_hat_ofCSS _

/-- **Gottesman Theorem 8.8, lower bound on the distance** (p. 137): the polynomial code has
distance at least `min (n - k₁ + 1) (k₁ - k₂ + 1)`: `C₁` has distance `n - k₁ + 1` and `C₂` has
distance `k₁ - k₂ + 1`. -/
theorem distGE_polynomialCode [Finite F] [DecidableEq F] (hinj : Function.Injective α) :
    (polynomialCode (p := p) α h0 k₁ k₂ hk).DistGE
      (min (Fintype.card ι - k₁ + 1) (k₁ - k₂ + 1)) := by
  refine distGE_ofCSS _ (fun x hx hn => ?_) (fun z hz hn => ?_)
  · have hx0 : x ≠ 0 := fun h => hn (h ▸ Submodule.zero_mem _)
    have h1 : Fintype.card ι < hammingNorm x + k₁ :=
      card_lt_hammingNorm_add_of_mem_reedSolomon hinj hx hx0
    have h2 : 0 < hammingNorm x := hammingNorm_pos_iff.2 hx0
    exact (min_le_left _ _).trans (by omega)
  · have hz0 : z ≠ 0 := fun h => hn (h ▸ Submodule.zero_mem _)
    exact (min_le_right _ _).trans (le_hammingNorm_of_mem_dual_lowVanishingCode hinj hz hz0)

/-- A word of `C₁` of weight `n - k₁ + 1` outside `C₂^⊥`: the evaluations of the locator
polynomial of `k₁ - 1` nodes, which is nonzero at `0` (Gottesman, proof of Theorem 8.8,
p. 137). -/
theorem exists_X_logical [DecidableEq F] (hinj : Function.Injective α) (hk2 : 1 ≤ k₂)
    (hkk : k₂ ≤ k₁) (hn : k₁ ≤ Fintype.card ι) :
    ∃ x ∈ reedSolomon α k₁, x ∉ lowVanishingCode α h0 k₁ k₂ ∧
      hammingNorm x = Fintype.card ι - k₁ + 1 := by
  classical
  obtain ⟨s, -, hsize⟩ := exists_subset_card_eq (s := (univ : Finset ι)) (n := k₁ - 1) (by
    rw [card_univ]
    omega)
  set f := FTQCLean.AharonovBenOr.locator α s
  have hf : f.natDegree = k₁ - 1 := (FTQCLean.AharonovBenOr.natDegree_locator α s).trans hsize
  obtain ⟨hq, hroots⟩ := FTQCLean.AharonovBenOr.locator_exact_zero_word α hinj s
    (fun i _ => h0 i)
  have hdeg : f.degree < k₁ := (degree_le_natDegree.trans_lt (by rw [hf]; exact_mod_cast
    (by omega : k₁ - 1 < k₁)))
  refine ⟨fun i => f.eval (α i), mem_reedSolomon.2 ⟨f, hdeg, fun _ => rfl⟩, ?_, ?_⟩
  · intro hx
    obtain ⟨g, hg, hglow, hgv⟩ := (mem_lowVanishingCode hkk).1 hx
    have hcard : ((univ : Finset ι).card : WithBot ℕ) = (Fintype.card ι : ℕ) := by
      rw [card_univ]
    have same : g = f := Polynomial.eq_of_degrees_lt_of_eval_index_eq (s := univ)
      hinj.injOn (hg.trans_le (by rw [hcard]; exact_mod_cast hn))
      (hdeg.trans_le (by rw [hcard]; exact_mod_cast hn)) fun i _ => hgv i
    refine hq ?_
    change f.eval 0 = 0
    rw [← coeff_zero_eq_eval_zero, ← same]
    exact hglow 0 hk2
  · have eq : univ.filter (fun i => f.eval (α i) = 0) = s := by
      ext i
      simpa using hroots i
    have h := card_eq_card_filter_eq_zero_add_hammingNorm (fun i => f.eval (α i))
    rw [eq, hsize] at h
    omega

/-- A word of `C₂` of weight `k₁ - k₂ + 1` outside `C₁^⊥`: on a set `s` of `k₁ - k₂ + 1` nodes
the word `w_i α_i ^ (1 - k₂)`, with `w` the interpolation weights at `0` (Gottesman, proof of
Theorem 8.8, eqs. (8.69)-(8.71), p. 137). -/
theorem exists_Z_logical [DecidableEq F] (hinj : Function.Injective α) (hk2 : 1 ≤ k₂)
    (hkk : k₂ ≤ k₁) (hn : k₁ ≤ Fintype.card ι) :
    ∃ z ∈ (lowVanishingCode α h0 k₁ k₂).dual, z ∉ (reedSolomon α k₁).dual ∧
      hammingNorm z = k₁ - k₂ + 1 := by
  classical
  obtain ⟨s, -, hsize⟩ := exists_subset_card_eq (s := (univ : Finset ι))
    (n := k₁ - k₂ + 1) (by rw [card_univ]; omega)
  set w := FTQCLean.AharonovBenOr.subsetZeroWeight α s
  set z : ι → F := fun i => w i * α i / α i ^ k₂
  have hw0 : ∀ i, i ∉ s → w i = 0 := fun i hi => by
    simp [w, FTQCLean.AharonovBenOr.subsetZeroWeight, hi]
  have hz_supp : ∀ i, z i ≠ 0 ↔ i ∈ s := by
    intro i
    constructor
    · intro hzi
      by_contra hi
      exact hzi (by simp [z, hw0 i hi])
    · intro hi
      have := FTQCLean.AharonovBenOr.subsetZeroWeight_nonzero α s hinj.injOn
        (fun j _ => h0 j) hi
      exact div_ne_zero (mul_ne_zero this (h0 i)) (pow_ne_zero _ (h0 i))
  -- the key identity: `∑ z_i f(α_i) = ∑_{i ∈ s} w_i (α_i ^ (1 - k₂) f(α_i))`
  have hsum : ∀ g : F[X], g.degree < (s.card : WithBot ℕ) →
      ∑ i, w i * g.eval (α i) = g.eval 0 := by
    intro g hg
    rw [← FTQCLean.AharonovBenOr.sum_subsetZeroWeight α s hinj.injOn g hg]
    refine (Finset.sum_subset (Finset.subset_univ s) fun i _ hi => ?_).symm
    rw [hw0 i hi, zero_mul]
  refine ⟨z, LinearCode.mem_dual.2 fun u hu => ?_, fun hz => ?_, ?_⟩
  · obtain ⟨f, hf, hlow, hfu⟩ := (mem_lowVanishingCode hkk).1 hu
    obtain ⟨g, rfl⟩ : X ^ k₂ ∣ f := X_pow_dvd_iff.2 hlow
    have hg : (X * g).degree < (s.card : WithBot ℕ) := by
      rw [hsize, degree_lt_iff_coeff_zero]
      intro m hm
      rw [degree_lt_iff_coeff_zero] at hf
      rcases m with _ | m
      · omega
      · have h1 := hf (m + k₂) (by omega)
        rw [coeff_X_pow_mul'] at h1
        rw [coeff_X_mul]
        split_ifs at h1 with h
        · rwa [Nat.add_sub_cancel] at h1
        · omega
    have key := hsum (X * g) hg
    rw [eval_mul, eval_X, zero_mul] at key
    rw [dotProduct, ← key]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hfu i, eval_mul, eval_pow, eval_X, eval_mul, eval_X]
    simp only [z]
    field_simp [pow_ne_zero k₂ (h0 i)]
  · have hmem : (fun i => (X ^ (k₂ - 1) : F[X]).eval (α i)) ∈ reedSolomon α k₁ :=
      mem_reedSolomon.2 ⟨X ^ (k₂ - 1), by rw [degree_X_pow]; exact_mod_cast (by omega), fun _ =>
        rfl⟩
    have h1 := LinearCode.mem_dual.1 hz _ hmem
    have h2 : (fun i => (X ^ (k₂ - 1) : F[X]).eval (α i)) ⬝ᵥ z = ∑ i, w i * (1 : F[X]).eval (α i)
        := by
      rw [dotProduct]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [z, eval_pow, eval_X, eval_one]
      have hpow : α i ^ (k₂ - 1) * α i = α i ^ k₂ := by
        rw [← pow_succ, Nat.sub_add_cancel hk2]
      field_simp [pow_ne_zero k₂ (h0 i)]
      rw [← hpow]
      ring
    rw [h2, hsum 1 (by rw [degree_one, hsize]; exact_mod_cast Nat.succ_pos _), eval_one] at h1
    exact one_ne_zero h1
  · rw [hammingNorm, ← hsize]
    congr 1
    ext i
    simpa using hz_supp i

/-- **Gottesman Theorem 8.8** (p. 137): for `1 ≤ k₂ ≤ k₁ ≤ n`, the polynomial code with
parameters `(n, k₁, k₂)` has distance exactly `min (n - k₁ + 1) (k₁ - k₂ + 1)`. -/
theorem distance_polynomialCode [Finite F] [DecidableEq F] (hinj : Function.Injective α)
    (hk2 : 1 ≤ k₂) (hn : k₁ ≤ Fintype.card ι) :
    (polynomialCode (p := p) α h0 k₁ k₂ hk).distance =
      (min (Fintype.card ι - k₁ + 1) (k₁ - k₂ + 1) : ℕ) := by
  refine le_antisymm ?_ (le_distance_iff.2 (distGE_polynomialCode hinj))
  rcases le_total (Fintype.card ι - k₁ + 1) (k₁ - k₂ + 1) with h | h
  · rw [min_eq_left h]
    obtain ⟨x, hx, hxn, hxw⟩ := exists_X_logical (h0 := h0) hinj hk2 hk hn
    rw [← hxw, ← weight_mk_zero_right]
    refine distance_le_weight ?_ ?_
    · rw [mem_traceDual_hat_polynomialCode]
      exact ⟨by simpa using hx, by simp⟩
    · rw [mem_hat_polynomialCode]
      exact fun h' => hxn (by simpa using h'.1)
  · rw [min_eq_right h]
    obtain ⟨z, hz, hzn, hzw⟩ := exists_Z_logical (h0 := h0) hinj hk2 hk hn
    rw [← hzw, ← weight_mk_zero_left]
    refine distance_le_weight ?_ ?_
    · rw [mem_traceDual_hat_polynomialCode]
      exact ⟨by simp, by simpa using hz⟩
    · rw [mem_hat_polynomialCode]
      exact fun h' => hzn (by simpa using h'.2)

/-- **The polynomial code is nondegenerate** (Gottesman, Theorem 8.8, p. 137): every
nonidentity element of the stabilizer has weight at least the distance. -/
theorem not_isDegenerate_polynomialCode [Finite F] [DecidableEq F]
    (hinj : Function.Injective α) (hk2 : 1 ≤ k₂) (hn : k₁ ≤ Fintype.card ι) :
    ¬ (polynomialCode (p := p) α h0 k₁ k₂ hk).IsDegenerate := by
  rintro ⟨P, hP, hP1, hw⟩
  rw [distance_polynomialCode hinj hk2 hn, Nat.cast_lt] at hw
  have hPS := (mem_hat_polynomialCode (p := p) (h0 := h0) (hk := hk)).1 (toSymp_mem_hat hP)
  have hsupp : P.toSymp ≠ 0 := fun h => hP1 ((polynomialCode α h0 k₁ k₂ hk).eq_one_of_toSymp_eq_zero
    hP h)
  rw [GenPauli.weight_def] at hw
  by_cases hx : Symp.x P.toSymp = 0
  · have hz : Symp.z P.toSymp ≠ 0 := fun hz => hsupp (Symp.eq_zero_iff.2 ⟨hx, hz⟩)
    have h1 := le_hammingNorm_of_mem_dual_reedSolomon hinj h0 hPS.2 hz
    have h2 := hammingNorm_z_le_weight P.toSymp
    omega
  · have h1 := card_lt_hammingNorm_add_of_mem_reedSolomon hinj
      (lowVanishingCode_le_reedSolomon α h0 hk hPS.1) hx
    have h2 := hammingNorm_x_le_weight P.toSymp
    omega

/-- **Gottesman Theorem 8.8** (p. 137), as a statement about quantum codes: the polynomial code
is an `[[n, k₂, min (n - k₁ + 1) (k₁ - k₂ + 1)]]_q` code. -/
theorem hasParams_codeSpace_polynomialCode [Fintype F] [DecidableEq F] [DecidableEq ι]
    (hinj : Function.Injective α)
    (hn : k₁ ≤ Fintype.card ι) :
    QCode.HasParams (X := fun _ : ι => F) (polynomialCode (p := p) α h0 k₁ k₂ hk).codeSpace
      (Fintype.card F ^ k₂) (min (Fintype.card ι - k₁ + 1) (k₁ - k₂ + 1)) :=
  ⟨finrank_codeSpace_polynomialCode hinj hn, distGE_codeSpace_iff.2 (distGE_polynomialCode hinj)⟩

/-- **Link with the Aharonov-Ben-Or polynomial code.** Over a prime field, the polynomial code
with parameters `(n, d + 1, 1)` has the same symplectic image as the code
`FTQCLean.AharonovBenOr.polynomialCSS` built on the prime-qudit Pauli group. -/
theorem hat_polynomialCode_eq_hat_polynomialCSS {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I]
    (α : I → ZMod p) (h0 : ∀ i, α i ≠ 0) (d : ℕ) :
    (polynomialCode (p := p) α h0 (d + 1) 1 (by omega)).hat =
      (FTQCLean.AharonovBenOr.polynomialCSS α h0 d).hat := by
  ext v
  rw [mem_hat_polynomialCode, FTQCLean.AharonovBenOr.polynomialCSS,
    QuditStabCode.mem_hat_ofCSS, lowVanishingCode_one_eq_zeroLabelCode]

end FieldStabCode

/-! ### Quantum Hamming codes from `GF(4)` (Theorem 5.4) -/

namespace GF4Hamming

open GF4 LinearCode

variable {κ ι : Type*} {H : Matrix κ ι GF4}

/-- The entrywise conjugate `h ↦ h ^ 2` of a matrix over `GF4`. -/
def conjMatrix (H : Matrix κ ι GF4) : Matrix κ ι GF4 :=
  Matrix.of fun i j => conj (H i j)

@[simp] theorem conjMatrix_apply (i : κ) (j : ι) : conjMatrix H i j = conj (H i j) :=
  rfl

/-- The conjugate of a Hamming matrix over `GF4` is a Hamming matrix. -/
theorem isHammingMatrix_conjMatrix (hH : H.IsHammingMatrix) :
    (conjMatrix H).IsHammingMatrix where
  col_ne_zero j h := hH.col_ne_zero j (funext fun i => by
    have := congrFun h i
    simp only [Matrix.col_apply, conjMatrix_apply, Pi.zero_apply] at this ⊢
    rw [← conj_conj (H i j), this, map_zero])
  existsUnique_col v hv := by
    have hv' : (fun i => conj (v i)) ≠ 0 := fun h => hv (funext fun i => by
      rw [← conj_conj (v i), congrFun h i, Pi.zero_apply, map_zero])
    obtain ⟨j, ⟨a, ha⟩, huniq⟩ := hH.existsUnique_col _ hv'
    refine ⟨j, ⟨conj a, funext fun i => ?_⟩,
      fun j' ⟨b, hb⟩ => huniq j' ⟨conj b, funext fun i => ?_⟩⟩
    · have := congrFun ha i
      simp only [Pi.smul_apply, Matrix.col_apply, smul_eq_mul] at this ⊢
      rw [conjMatrix_apply, ← map_mul, ← this, conj_conj]
    · have := congrFun hb i
      simp only [Pi.smul_apply, Matrix.col_apply, smul_eq_mul, conjMatrix_apply] at this ⊢
      rw [this, map_mul, conj_conj]

variable [Fintype κ] [Fintype ι]

theorem cube_eq_ite (x : GF4) : x ^ 3 = if x = 0 then 0 else 1 := by
  revert x
  decide

theorem add_mul_cube (x y l : GF4) :
    (x + l * y) ^ 3 = x ^ 3 + l * (x ^ 2 * y) + l ^ 2 * (x * y ^ 2) + l ^ 3 * y ^ 3 := by
  revert x y l
  decide

/-- The sum of the cubes of the entries of a word of the simplex code of a Hamming matrix with
at least two rows vanishes: it counts the nonzero entries, `4 ^ (r - 1)`, which is even. -/
theorem sum_cube_vecMul (hH : H.IsHammingMatrix) (hr : 2 ≤ Fintype.card κ) (c : κ → GF4) :
    ∑ j, (c ᵥ* H) j ^ 3 = 0 := by
  classical
  by_cases hc : c = 0
  · subst hc
    simp
  have hw := hH.hammingNorm_vecMul hc
  rw [GF4.card] at hw
  have hsum : ∑ j, (c ᵥ* H) j ^ 3 = (hammingNorm (c ᵥ* H) : GF4) := by
    simp_rw [cube_eq_ite]
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_one]
    rfl
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card κ = m + 2 := ⟨_, (Nat.sub_add_cancel hr).symm⟩
  have hn : hammingNorm (c ᵥ* H) = 4 * 4 ^ m := by
    rw [hm, pow_add] at hw
    have : hammingNorm (c ᵥ* H) * 4 = 4 * 4 ^ m * 4 := by rw [hw]; ring
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) this
  rw [hsum, hn, Nat.cast_mul, show ((4 : ℕ) : GF4) = 0 by decide, zero_mul]

/-- **The simplex code is Hermitian self-orthogonal** (Gottesman, proof of Theorem 5.4,
eq. (5.17), p. 84): for a Hamming matrix `H` over `GF4` with at least two rows,
`H * (conj H)ᵀ = 0`. The book's argument uses a particular arrangement of the columns; here the
rows `a, b` are compared through the cubes of the simplex words `e_a + λ e_b`. -/
theorem mul_transpose_conjMatrix (hH : H.IsHammingMatrix) (hr : 2 ≤ Fintype.card κ) :
    H * (conjMatrix H)ᵀ = 0 := by
  classical
  have hrow : ∀ (a b : κ) (l : GF4),
      (Pi.single a 1 + l • Pi.single b 1) ᵥ* H = fun j => H a j + l * H b j := by
    intro a b l
    rw [Matrix.add_vecMul, Matrix.smul_vecMul, Matrix.single_one_vecMul,
      Matrix.single_one_vecMul]
    rfl
  refine Matrix.ext fun a b => ?_
  simp only [Matrix.mul_apply, Matrix.transpose_apply, conjMatrix_apply, conj_apply,
    Matrix.zero_apply]
  have hx : ∑ j, H a j ^ 3 = 0 := by
    have := sum_cube_vecMul hH hr (Pi.single a 1)
    rwa [Matrix.single_one_vecMul] at this
  by_cases hab : a = b
  · subst hab
    rw [← hx]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  · have hy : ∑ j, H b j ^ 3 = 0 := by
      have := sum_cube_vecMul hH hr (Pi.single b 1)
      rwa [Matrix.single_one_vecMul] at this
    have hexp : ∀ l : GF4, l * ∑ j, H a j ^ 2 * H b j + l ^ 2 * ∑ j, H a j * H b j ^ 2 = 0 := by
      intro l
      have h := sum_cube_vecMul hH hr (Pi.single a 1 + l • Pi.single b 1)
      rw [hrow] at h
      simp only [add_mul_cube, Finset.sum_add_distrib, ← Finset.mul_sum, hx, hy, mul_zero,
        zero_add, add_zero] at h
      exact h
    have h1 := hexp 1
    have h2 := hexp ω
    simp only [one_mul, one_pow] at h1
    have hAB : ∑ j, H a j ^ 2 * H b j = ∑ j, H a j * H b j ^ 2 := by
      rw [add_eq_zero_iff_eq_neg, GF4.neg_eq] at h1
      exact h1
    rw [hAB, ← add_mul, show ω + ω ^ 2 = 1 by decide, one_mul] at h2
    exact h2

/-- The Hamming code checked by `H`. -/
abbrev hammingCode (H : Matrix κ ι GF4) : LinearCode GF4 ι :=
  LinearCode.ofCheck H

/-- The dual of the Hamming code, taken (as in `FiveQubit513.ofGF4`) for the Hermitian inner
product; it is the conjugate of the Euclidean dual, the simplex code (Gottesman, Theorem 5.4,
p. 84). -/
def dualCode (H : Matrix κ ι GF4) : LinearCode GF4 ι :=
  (hammingCode H).hermitianDual GF4.conj

theorem finrank_dualCode (hH : H.IsHammingMatrix) :
    Module.finrank GF4 (dualCode H) = Fintype.card κ := by
  classical
  have h1 := LinearCode.finrank_hermitianDual_add_finrank GF4.conj_bijective
    (LinearCode.ofCheck H)
  have h2 := hH.finrank_ofCheck_add_card
  change Module.finrank GF4 ((LinearCode.ofCheck H).hermitianDual GF4.conj) = _
  omega

omit [Fintype κ] in
/-- The dual code is generated by the conjugate of the Hamming matrix. -/
theorem dualCode_eq_ofGenerator [Finite κ] (hH : H.IsHammingMatrix) :
    dualCode H = LinearCode.ofGenerator (conjMatrix H) := by
  cases nonempty_fintype κ
  refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
  · rw [LinearCode.ofGenerator, Submodule.span_le]
    rintro _ ⟨i, rfl⟩ x hx
    rw [hammingCode, LinearCode.mem_ofCheck] at hx
    have hrow : ∑ j, GF4.conj (x j) * (conjMatrix H).row i j = GF4.conj ((H *ᵥ x) i) := by
      rw [Matrix.mulVec, dotProduct, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [Matrix.row, map_mul, mul_comm]
    rw [hrow, hx, Pi.zero_apply, map_zero]
  · rw [LinearCode.finrank_ofGenerator, (isHammingMatrix_conjMatrix hH).rank_eq_card,
      finrank_dualCode hH]

/-- Every nonzero word of the dual code has weight `4 ^ (r - 1)`. -/
theorem hammingNorm_of_mem_dualCode (hH : H.IsHammingMatrix) {y : ι → GF4}
    (hy : y ∈ dualCode H) (hy0 : y ≠ 0) : hammingNorm y * 4 = 4 ^ Fintype.card κ := by
  rw [dualCode_eq_ofGenerator hH, LinearCode.mem_ofGenerator] at hy
  obtain ⟨c, rfl⟩ := hy
  have hc : c ≠ 0 := by
    rintro rfl
    exact hy0 (Matrix.zero_vecMul _)
  have := (isHammingMatrix_conjMatrix hH).hammingNorm_vecMul hc
  rwa [GF4.card] at this

/-- The dual code is contained in the Hamming code (Gottesman, proof of Theorem 5.4, p. 84). -/
theorem dualCode_le_hammingCode (hH : H.IsHammingMatrix) (hr : 2 ≤ Fintype.card κ) :
    dualCode H ≤ hammingCode H := by
  rw [dualCode_eq_ofGenerator hH, hammingCode, LinearCode.ofGenerator_le_ofCheck_iff]
  exact mul_transpose_conjMatrix hH hr

omit [Fintype κ] in
/-- The Hermitian dual of the dual code is the Hamming code. -/
theorem hermitianDual_dualCode : (dualCode H).hermitianDual GF4.conj = hammingCode H :=
  LinearCode.hermitianDual_hermitianDual GF4.conj_conj _

/-- The dual code is Hermitian self-orthogonal (Gottesman, Theorem 5.4, p. 84). -/
theorem dualCode_le_hermitianDual (hH : H.IsHammingMatrix) (hr : 2 ≤ Fintype.card κ) :
    dualCode H ≤ (dualCode H).hermitianDual GF4.conj := by
  rw [dualCode, LinearCode.hermitianDual_hermitianDual GF4.conj_conj]
  exact dualCode_le_hammingCode hH hr

/-- **The quantum Hamming code from `GF(4)`** (Gottesman, Theorem 5.4, p. 84): the qubit
stabilizer code of the Hermitian self-orthogonal dual of the `GF(4)` Hamming code with `r ≥ 2`
checks.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/quantum_perfect> -/
noncomputable def code (hH : H.IsHammingMatrix) (hr : 2 ≤ Fintype.card κ) : StabCode ι :=
  StabCode.ofLinearGF4 (dualCode H) (dualCode_le_hermitianDual hH hr)

variable (hH : H.IsHammingMatrix) (hr : 2 ≤ Fintype.card κ)

include hH in
/-- The length of the `GF(4)` Hamming code with `r` checks is `n = (4 ^ r - 1) / 3`. -/
theorem three_mul_card_add_one : 3 * Fintype.card ι + 1 = 4 ^ Fintype.card κ := by
  have := hH.card
  rwa [GF4.card] at this

/-- **Gottesman Theorem 5.4, number of encoded qubits** (p. 84): the code encodes `n - 2 r`
qubits. -/
theorem numLogical_code : (code hH hr).numLogical + 2 * Fintype.card κ = Fintype.card ι := by
  rw [← finrank_dualCode hH]
  exact StabCode.numLogical_ofLinearGF4_add _ _

/-- Every nonidentity element of the stabilizer has weight `4 ^ (r - 1) ≥ 4`. -/
theorem four_le_weight_of_mem_code {P : Pauli ι} (hP : P ∈ code hH hr) (hP1 : P ≠ 1) :
    4 ≤ P.weight := by
  have hhat : P.toSymp ∈ (code hH hr).hat := StabCode.toSymp_mem_hat hP
  rw [code, StabCode.hat_ofLinearGF4] at hhat
  have hmem : Symp.gf4Equiv ι P.toSymp ∈ dualCode H := hhat
  have hne : Symp.gf4Equiv ι P.toSymp ≠ 0 := by
    intro h0
    exact hP1 ((code hH hr).eq_one_of_toSymp_eq_zero hP
      ((Symp.gf4Equiv ι).map_eq_zero_iff.1 h0))
  rw [GenPauli.weight_def, ← Symp.hammingNorm_gf4Equiv P.toSymp]
  have h := hammingNorm_of_mem_dualCode hH hmem hne
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card κ = m + 2 := ⟨_, (Nat.sub_add_cancel hr).symm⟩
  rw [hm, pow_succ] at h
  have h' := Nat.eq_of_mul_eq_mul_right (by norm_num) h
  rw [h', pow_succ]
  exact Nat.le_mul_of_pos_left 4 (pow_pos (by norm_num) _)

/-- **Gottesman Theorem 5.4, distance** (p. 84): the code has distance exactly `3`. -/
theorem distance_code : (code hH hr).distance = 3 := by
  classical
  have hmin := hH.minDist_ofCheck hr
  refine le_antisymm ?_ ?_
  · have hnt : (LinearCode.ofCheck H : Set (ι → GF4)).Nontrivial := by
      by_contra hn
      rw [Set.not_nontrivial_iff, ← ClassicalCode.minDist_eq_top_iff, hmin] at hn
      exact absurd hn (by decide)
    obtain ⟨x, hx, y, hy, hxy, hd⟩ := ClassicalCode.exists_hammingDist_eq_minDist hnt
    rw [hmin, hammingDist_eq_hammingNorm] at hd
    set u := -x + y
    have hu : u ∈ hammingCode H := (LinearCode.ofCheck H).add_mem
      ((LinearCode.ofCheck H).neg_mem hx) hy
    have hu3 : hammingNorm u = 3 := by exact_mod_cast hd.symm
    have hu0 : u ≠ 0 := fun h0 => by rw [h0, hammingNorm_zero] at hu3; exact absurd hu3 (by decide)
    have hnot : u ∉ dualCode H := by
      intro h
      have h4 := hammingNorm_of_mem_dualCode hH h hu0
      rw [hu3] at h4
      obtain ⟨m, hm⟩ : ∃ m, Fintype.card κ = m + 2 := ⟨_, (Nat.sub_add_cancel hr).symm⟩
      rw [hm, pow_succ, pow_succ] at h4
      omega
    set v := (Symp.gf4Equiv ι).symm u
    have hv_dual : v ∈ Symp.dual (code hH hr).hat := by
      rw [code, StabCode.hat_ofLinearGF4, Symp.dual_comap_gf4Equiv, Submodule.mem_comap,
        LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
        LinearCode.traceHermDual_eq_hermitianDual, Submodule.restrictScalars_mem,
        hermitianDual_dualCode]
      exact hu
    have hv_not : v ∉ (code hH hr).hat := by
      rw [code, StabCode.hat_ofLinearGF4, Submodule.mem_comap, LinearEquiv.coe_toLinearMap,
        LinearEquiv.apply_symm_apply, Submodule.restrictScalars_mem]
      exact hnot
    have hle := iInf_le
      (fun w : {w : Symp ι F2 // w ∈ Symp.dual (code hH hr).hat ∧ w ∉ (code hH hr).hat} =>
        (Symp.weight w.val : ℕ∞)) ⟨v, hv_dual, hv_not⟩
    have hw : Symp.weight v = 3 := by rw [Symp.weight_gf4Equiv_symm, hu3]
    simpa [StabCode.distance, hw] using hle
  · have h := StabCode.minDist_hermitianDual_le_distance (dualCode H)
      (dualCode_le_hermitianDual hH hr)
    rwa [hermitianDual_dualCode, hmin] at h

/-- The quantum Hamming code is nondegenerate (Gottesman, proof of Theorem 5.4, p. 84). -/
theorem not_isDegenerate_code : ¬ (code hH hr).IsDegenerate := by
  rintro ⟨P, hP, hP1, hlt⟩
  rw [distance_code] at hlt
  have h4 := four_le_weight_of_mem_code hH hr hP hP1
  have : P.weight < 3 := by exact_mod_cast hlt
  omega

/-- **Gottesman Theorem 5.4** (p. 84): for every Hamming matrix over `GF(4)` with `r ≥ 2` rows,
the dual of the Hamming code yields an `[[n, n - 2 r, 3]]` qubit stabilizer code, with
`n = (4 ^ r - 1) / 3`. -/
theorem hasParams_code :
    3 * Fintype.card ι + 1 = 4 ^ Fintype.card κ ∧
      (code hH hr).numLogical + 2 * Fintype.card κ = Fintype.card ι ∧
      (code hH hr).distance = 3 :=
  ⟨three_mul_card_add_one hH, numLogical_code hH hr, distance_code hH hr⟩

/-- For every `r ≥ 2` there is a Hamming matrix over `GF(4)` with `r` rows, hence a quantum
Hamming code `[[(4 ^ r - 1) / 3, (4 ^ r - 1) / 3 - 2 r, 3]]` (Gottesman, Theorem 5.4, p. 84:
the codes `[[5, 1, 3]]`, `[[21, 15, 3]]`, `[[85, 77, 3]]`, ...). -/
theorem exists_code {r n : ℕ} (hr : 2 ≤ r) (hn : 3 * n + 1 = 4 ^ r) :
    ∃ S : StabCode (Fin n), S.numLogical + 2 * r = n ∧ S.distance = 3 ∧ ¬ S.IsDegenerate := by
  obtain ⟨H, hH⟩ := Matrix.exists_isHammingMatrix GF4 (r := r) (n := n) (by
    rw [GF4.card]
    omega)
  have hr' : 2 ≤ Fintype.card (Fin r) := by rwa [Fintype.card_fin]
  refine ⟨code hH hr', ?_, distance_code hH hr', not_isDegenerate_code hH hr'⟩
  have := numLogical_code hH hr'
  simpa using this

end GF4Hamming

end
