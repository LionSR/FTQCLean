/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Symplectic.Basis
import FTQCLean.Pauli.Lift
import FTQCLean.Stabilizer.Distance
import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Logical Pauli operators

The normalizer `N(S)` of a stabilizer with `k` encoded qubits is, modulo `S`, a copy of the
Pauli group on `k` qubits. A *logical frame* of `S` is a choice of representatives: Hermitian
operators `xbar j`, `zbar j` in `N(S)`, for `j` in a type with `k` elements, that satisfy the
commutation relations of the Pauli operators `X j`, `Z j`. A frame determines the injective
homomorphism `toHom` from the Pauli group on the logical qubits to `N(S)` that sends `i`, `X j`,
`Z j` to `i`, `xbar j`, `zbar j`; every element of `N(S)` is the product of a unique `toHom P`
and a unique element of `S`, and reading off `P` is the homomorphism `logicalHom`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 7 May
2024), Section 3.4.2 (Theorem 3.11), pp. 53-54, with the proof in Section 3.5, p. 58.

## Main definitions

* `StabCode.LogicalFrame S lam`: logical operators `xbar`, `zbar` indexed by `lam`.
* `StabCode.LogicalFrame.toHom`: the homomorphism from the Pauli group on `lam` to the Pauli
  group on the physical qubits.
* `StabCode.LogicalFrame.quotientEquiv`: the isomorphism `N(S) ⧸ S ≃* Pauli lam`
  (Theorem 3.11).
* `StabCode.LogicalFrame.logicalHom`: the logical Pauli operator performed by an element of
  `N(S)`.

## Main statements

* `StabCode.exists_logicalFrame`: every stabilizer has a logical frame indexed by
  `Fin S.numLogical`.
* `StabCode.LogicalFrame.toHom_mem_iff`: `toHom P` is in the stabilizer only for `P = 1`.
* `StabCode.LogicalFrame.existsUnique_toHom_inv_mul_mem`: the decomposition of `N(S)`.
* `StabCode.LogicalFrame.form_toHom`: `toHom` preserves the commutation relations.
-/

open LinearMap (BilinForm)

namespace StabCode

open Pauli

variable {ι lam : Type*} [Fintype ι] [Fintype lam]

/-- A logical frame of the stabilizer `S`: Hermitian elements `xbar j`, `zbar j` of the
normalizer `N(S)`, for `j` in a type `lam` with as many elements as `S` has encoded qubits,
whose classes form a symplectic family. They are the logical operators `X̄_j`, `Z̄_j` of the
book (Gottesman, Theorem 3.11, p. 53, and the remarks after it). -/
structure LogicalFrame (S : StabCode ι) (lam : Type*) [Fintype lam] where
  /-- The logical operator `X̄_j`. -/
  xbar : lam → Pauli ι
  /-- The logical operator `Z̄_j`. -/
  zbar : lam → Pauli ι
  /-- The logical `X` operators are Hermitian. -/
  isHermitian_xbar : ∀ j, (xbar j).IsHermitian
  /-- The logical `Z` operators are Hermitian. -/
  isHermitian_zbar : ∀ j, (zbar j).IsHermitian
  /-- The logical `X` operators commute with the stabilizer. -/
  xbar_mem : ∀ j, xbar j ∈ S.normalizer
  /-- The logical `Z` operators commute with the stabilizer. -/
  zbar_mem : ∀ j, zbar j ∈ S.normalizer
  /-- The logical operators satisfy the commutation relations of the `X j` and `Z j`. -/
  isSymplecticFamily : (Symp.form (ι := ι) (K := F2)).IsSymplecticFamily
    (fun j => (xbar j).toSymp) (fun j => (zbar j).toSymp)
  /-- There is one pair of logical operators for each encoded qubit. -/
  card_eq : Fintype.card lam = S.numLogical

/-- The normalizer acts trivially on the stabilizer by conjugation, so the stabilizer is a
normal subgroup of its normalizer. -/
instance normal_subgroupOf (S : StabCode ι) : (S.toSubgroup.subgroupOf S.normalizer).Normal where
  conj_mem n hn g := by
    rw [Subgroup.mem_subgroupOf] at hn
    have h : (g : Pauli ι) * n * (g : Pauli ι)⁻¹ = n := by
      rw [← g.property n hn, mul_inv_cancel_right]
    rw [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, h]
    exact hn

/-- Every stabilizer has a logical frame
(Gottesman, Theorem 3.11, p. 53; the construction is in the proof on p. 58). -/
theorem exists_logicalFrame (S : StabCode ι) : Nonempty (S.LogicalFrame (Fin S.numLogical)) := by
  let b : Module.Basis (Fin S.rank) F2 S.hat := Module.finBasis F2 S.hat
  let u : Fin S.rank → Symp ι F2 := fun i => (b i : Symp ι F2)
  have hu : LinearIndependent F2 u :=
    b.linearIndependent.map' S.hat.subtype (Submodule.ker_subtype S.hat)
  have huu : ∀ i j, Symp.form (u i) (u j) = 0 :=
    fun i j => S.isIsotropic_hat.apply_eq_zero (b i).property (b j).property
  have h₀ : (Symp.form (ι := ι) (K := F2)).IsSymplecticFamily
      (Empty.elim : Empty → Symp ι F2) Empty.elim :=
    ⟨fun i => i.elim, fun i => i.elim, fun i => i.elim, fun i => i.elim⟩
  obtain ⟨w, hw⟩ := h₀.exists_extend_isotropic Symp.form_nondegenerate Symp.form_isAlt
    u hu huu (fun _ j => j.elim) (fun _ j => j.elim)
  have hwu : (Symp.form (ι := ι) (K := F2)).IsSymplecticFamily w u := hw.comp Sum.inr_injective
  obtain ⟨m, x', z', hxz, hcard⟩ :=
    hwu.exists_extend_basis Symp.form_nondegenerate Symp.form_isAlt
  obtain rfl : m = S.numLogical := by
    have hrank := S.rank_add_numLogical
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin] at hcard
    omega
  have hmem_dual : ∀ v : Symp ι F2, (∀ i, Symp.form (u i) v = 0) → v ∈ Symp.dual S.hat := by
    intro v hv y hy
    have hy' : y = ∑ i, b.repr ⟨y, hy⟩ i • u i := by
      have h := congrArg S.hat.subtype (b.sum_repr ⟨y, hy⟩)
      simp only [map_sum, map_smul, Submodule.coe_subtype] at h
      exact h.symm
    rw [hy']
    simp [hv]
  refine ⟨⟨fun j => herm (x' j), fun j => herm (z' j),
    fun j => isHermitian_herm _, fun j => isHermitian_herm _,
    fun j => mem_normalizer_iff_toSymp.2 ?_,
    fun j => mem_normalizer_iff_toSymp.2 ?_,
    ?_, Fintype.card_fin _⟩⟩
  · rw [toSymp_herm]
    exact hmem_dual _ fun i => hxz.apply_z_x_of_ne (.inl i) (.inr j) Sum.inl_ne_inr
  · rw [toSymp_herm]
    exact hmem_dual _ fun i => hxz.apply_z_z (.inl i) (.inr j)
  · simp only [toSymp_herm]
    exact hxz.comp Sum.inr_injective

namespace LogicalFrame

variable {S : StabCode ι} (L : S.LogicalFrame lam)

theorem xbar_mul_xbar (j : lam) : L.xbar j * L.xbar j = 1 :=
  GenPauli.isHermitian_iff_mul_self.1 (L.isHermitian_xbar j)

theorem zbar_mul_zbar (j : lam) : L.zbar j * L.zbar j = 1 :=
  GenPauli.isHermitian_iff_mul_self.1 (L.isHermitian_zbar j)

theorem commute_xbar_xbar (i j : lam) : Commute (L.xbar i) (L.xbar j) :=
  Pauli.commute_iff.2 (L.isSymplecticFamily.apply_x_x i j)

theorem commute_zbar_zbar (i j : lam) : Commute (L.zbar i) (L.zbar j) :=
  Pauli.commute_iff.2 (L.isSymplecticFamily.apply_z_z i j)

theorem commute_zbar_xbar_of_ne {i j : lam} (h : i ≠ j) : Commute (L.zbar i) (L.xbar j) :=
  Pauli.commute_iff.2 (L.isSymplecticFamily.apply_z_x_of_ne i j h)

/-- A logical `Z` anticommutes with its partner logical `X`. -/
theorem zbar_mul_xbar (j : lam) : L.zbar j * L.xbar j = -(L.xbar j * L.zbar j) :=
  Pauli.mul_eq_neg_mul_iff.2 (L.isSymplecticFamily.apply_z_x_self j)

variable [DecidableEq lam]

/-- The logical operators satisfy the relations that define the Pauli group, so that they are
the images of the generators under exactly one homomorphism. -/
theorem existsUnique_hom :
    ∃! f : Pauli lam →* Pauli ι, f (scalar 1) = scalar 1 ∧ (∀ j, f (X j) = L.xbar j) ∧
      ∀ j, f (Z j) = L.zbar j := by
  have h2 : (scalar 1 : Pauli ι) ^ 2 = scalar 2 := by
    rw [pow_two, ← GenPauli.scalar_add]; rfl
  refine Pauli.existsUnique_hom (scalar 1) L.xbar L.zbar (Pauli.pow_four _)
    (fun j => GenPauli.scalar_commute 1 _) (fun j => GenPauli.scalar_commute 1 _)
    L.xbar_mul_xbar L.zbar_mul_zbar L.commute_xbar_xbar L.commute_zbar_zbar
    (fun i j h => L.commute_zbar_xbar_of_ne h) fun j => ?_
  rw [L.zbar_mul_xbar j, GenPauli.neg_eq_scalar_mul, h2]

/-- The homomorphism from the Pauli group on the logical qubits to the Pauli group on the
physical qubits determined by a logical frame: it sends `i` to `i`, `X j` to `xbar j` and `Z j`
to `zbar j` (Gottesman, Theorem 3.11, p. 53). Its values are the logical Pauli operators. -/
noncomputable def toHom : Pauli lam →* Pauli ι :=
  L.existsUnique_hom.exists.choose

@[simp] theorem toHom_scalar_one : L.toHom (scalar 1) = scalar 1 :=
  L.existsUnique_hom.exists.choose_spec.1

@[simp] theorem toHom_X (j : lam) : L.toHom (X j) = L.xbar j :=
  L.existsUnique_hom.exists.choose_spec.2.1 j

@[simp] theorem toHom_Z (j : lam) : L.toHom (Z j) = L.zbar j :=
  L.existsUnique_hom.exists.choose_spec.2.2 j

/-- The logical operator of a phase is that phase (Gottesman, Theorem 3.11, p. 53). -/
@[simp] theorem toHom_scalar (a : ZMod 4) : L.toHom (scalar a) = scalar a := by
  rw [Pauli.scalar_eq_pow, map_pow, toHom_scalar_one, ← Pauli.scalar_eq_pow]

@[simp] theorem toHom_neg_one : L.toHom (-1) = -1 := by
  rw [GenPauli.neg_one_eq_scalar, GenPauli.neg_one_eq_scalar, toHom_scalar]

@[simp] theorem toHom_neg (P : Pauli lam) : L.toHom (-P) = -L.toHom P := by
  rw [GenPauli.neg_eq_scalar_mul, map_mul, toHom_scalar, ← GenPauli.neg_eq_scalar_mul]

/-- Different Pauli operators on the logical qubits give different logical operators. -/
theorem toHom_injective : Function.Injective L.toHom :=
  Pauli.injective_of_map_neg_one _ L.toHom_neg_one

/-- Logical operators commute with the stabilizer (Gottesman, Theorem 3.11, p. 53). -/
theorem toHom_mem_normalizer (P : Pauli lam) : L.toHom P ∈ S.normalizer := by
  have h : (⊤ : Subgroup (Pauli lam)) ≤ S.normalizer.comap L.toHom := by
    rw [← Pauli.closure_generators, Subgroup.closure_le]
    rintro Q ((rfl | ⟨j, rfl⟩) | ⟨j, rfl⟩)
    · simp [S.scalar_mem_normalizer]
    · simpa using L.xbar_mem j
    · simpa using L.zbar_mem j
  exact h trivial

/-- The logical operators have the commutation relations of the operators they represent
(Gottesman, Theorem 3.11, p. 53). -/
theorem form_toHom (P Q : Pauli lam) :
    Symp.form (L.toHom P).toSymp (L.toHom Q).toSymp = Symp.form P.toSymp Q.toSymp := by
  rcases Pauli.commute_or_mul_eq_neg_mul P Q with h | h
  · rw [Pauli.commute_iff.1 h, Pauli.commute_iff.1 (h.map L.toHom)]
  · rw [Pauli.mul_eq_neg_mul_iff.1 h, Pauli.mul_eq_neg_mul_iff.1]
    rw [← map_mul, h, toHom_neg, map_mul]

theorem commute_toHom_iff {P Q : Pauli lam} : Commute (L.toHom P) (L.toHom Q) ↔ Commute P Q := by
  rw [Pauli.commute_iff, Pauli.commute_iff, form_toHom]

/-- A logical operator is Hermitian exactly when the operator it represents is. -/
theorem isHermitian_toHom_iff {P : Pauli lam} : (L.toHom P).IsHermitian ↔ P.IsHermitian := by
  rw [GenPauli.isHermitian_iff, GenPauli.isHermitian_iff, ← map_inv]
  exact L.toHom_injective.eq_iff

/-- The class of a logical operator lies in the classes of the stabilizer only for a phase
(Gottesman, Theorem 3.11, p. 53). -/
theorem toSymp_toHom_mem_hat_iff {P : Pauli lam} :
    (L.toHom P).toSymp ∈ S.hat ↔ P.toSymp = 0 := by
  constructor
  · intro h
    refine Symp.form_nondegenerate.1 P.toSymp fun w => ?_
    obtain ⟨Q, rfl⟩ := GenPauli.toSymp_surjective (φ := F2.toPhase) w
    rw [← L.form_toHom P Q]
    exact mem_normalizer_iff_toSymp.1 (L.toHom_mem_normalizer Q) _ h
  · intro h
    rw [GenPauli.toSymp_eq_zero_iff.1 h, toHom_scalar, GenPauli.toSymp_scalar]
    exact zero_mem _

/-- The only logical operator in the stabilizer is the identity (Gottesman, Theorem 3.11, p. 53). -/
theorem toHom_mem_iff {P : Pauli lam} : L.toHom P ∈ S ↔ P = 1 := by
  constructor
  · intro h
    have h0 : P.toSymp = 0 := L.toSymp_toHom_mem_hat_iff.1 (toSymp_mem_hat h)
    have hP : P = scalar P.phase := GenPauli.toSymp_eq_zero_iff.1 h0
    rw [hP, toHom_scalar, S.scalar_mem_iff] at h
    rw [hP, h, GenPauli.scalar_zero]
  · rintro rfl
    rw [map_one]
    exact one_mem S

/-- Every element of the normalizer is the product of a logical operator and an element of the
stabilizer, in exactly one way (Gottesman, Theorem 3.11, p. 53). -/
theorem existsUnique_toHom_inv_mul_mem {N : Pauli ι} (hN : N ∈ S.normalizer) :
    ∃! P : Pauli lam, (L.toHom P)⁻¹ * N ∈ S := by
  let φ : Pauli lam × S → S.normalizer := fun x =>
    ⟨L.toHom x.1 * x.2.val,
      mul_mem (L.toHom_mem_normalizer x.1) (S.mem_normalizer_of_mem x.2.property)⟩
  have hinj : Function.Injective φ := by
    rintro ⟨P₁, Q₁, hQ₁⟩ ⟨P₂, Q₂, hQ₂⟩ h
    have hmul : L.toHom P₁ * Q₁ = L.toHom P₂ * Q₂ := congrArg Subtype.val h
    have hS : L.toHom (P₂⁻¹ * P₁) ∈ S := by
      have heq : L.toHom (P₂⁻¹ * P₁) = Q₂ * Q₁⁻¹ := by
        rw [map_mul, map_inv, inv_mul_eq_iff_eq_mul, ← mul_assoc, ← hmul, mul_inv_cancel_right]
      rw [heq]
      exact mul_mem hQ₂ (inv_mem hQ₁)
    have hP : P₂ = P₁ := inv_mul_eq_one.1 (L.toHom_mem_iff.1 hS)
    subst hP
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel hmul))
  have hcard : Nat.card (Pauli lam × S) = Nat.card S.normalizer := by
    rw [Nat.card_prod, Nat.card_eq_fintype_card, Pauli.card, L.card_eq, S.card_eq,
      S.card_normalizer, ← S.rank_add_numLogical]
    have h4 : (4 : ℕ) ^ (S.numLogical + 1) = 4 * 2 ^ (2 * S.numLogical) := by
      rw [pow_succ', show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    rw [h4, mul_assoc, ← pow_add]
    congr 2
    omega
  have : Fintype S := Fintype.ofFinite _
  have : Fintype S.normalizer := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard
  have hsurj : Function.Surjective φ :=
    ((Fintype.bijective_iff_injective_and_card φ).2 ⟨hinj, hcard⟩).2
  obtain ⟨⟨P, Q, hQ⟩, hPQ⟩ := hsurj ⟨N, hN⟩
  have hP : (L.toHom P)⁻¹ * N ∈ S := by
    have hmul : L.toHom P * Q = N := congrArg Subtype.val hPQ
    rwa [← hmul, inv_mul_cancel_left]
  refine ⟨P, hP, fun P' hP' => ?_⟩
  have hS : L.toHom (P⁻¹ * P') ∈ S := by
    have heq : L.toHom (P⁻¹ * P') = ((L.toHom P)⁻¹ * N) * ((L.toHom P')⁻¹ * N)⁻¹ := by
      rw [map_mul, map_inv, mul_inv_rev, inv_inv, ← mul_assoc, mul_assoc _ N, mul_inv_cancel,
        mul_one]
    rw [heq]
    exact mul_mem hP (inv_mem hP')
  exact (inv_mul_eq_one.1 (L.toHom_mem_iff.1 hS)).symm

/-- An element of the normalizer that is not in the stabilizer up to phase has weight at least
the distance; in particular so do the logical operators of nontrivial class. -/
theorem le_weight_toHom {d : ℕ} (h : S.DistGE d) {P : Pauli lam} (hP : P.toSymp ≠ 0) :
    d ≤ (L.toHom P).weight := by
  by_contra hw
  exact hP (L.toSymp_toHom_mem_hat_iff.1 (h _ (L.toHom_mem_normalizer P) (not_le.1 hw)))

/-! ### The quotient of the normalizer by the stabilizer -/

/-- The logical operators, as elements of the quotient of the normalizer by the stabilizer. -/
noncomputable def toQuotient :
    Pauli lam →* S.normalizer ⧸ S.toSubgroup.subgroupOf S.normalizer :=
  (QuotientGroup.mk' _).comp (L.toHom.codRestrict S.normalizer L.toHom_mem_normalizer)

/-- Every coset of the stabilizer in its normalizer contains exactly one logical operator
(Gottesman, Theorem 3.11, p. 53). -/
theorem toQuotient_bijective : Function.Bijective L.toQuotient := by
  constructor
  · rw [injective_iff_map_eq_one]
    intro P hP
    rw [toQuotient, MonoidHom.comp_apply, MonoidHom.codRestrict_apply,
      QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at hP
    exact L.toHom_mem_iff.1 hP
  · intro q
    induction q using QuotientGroup.induction_on with
    | H N =>
      obtain ⟨P, hP⟩ := (L.existsUnique_toHom_inv_mul_mem N.property).exists
      refine ⟨P, ?_⟩
      rw [toQuotient, MonoidHom.comp_apply, MonoidHom.codRestrict_apply,
        QuotientGroup.mk'_apply, QuotientGroup.eq, Subgroup.mem_subgroupOf]
      exact hP

/-- The quotient of the normalizer of a stabilizer by the stabilizer is isomorphic to the
Pauli group on the encoded qubits (Gottesman, Theorem 3.11, p. 53).

**Book erratum:** the book derives this isomorphism from the commutation relations (3.26)
to (3.28) alone. Those relations do not determine the Pauli group; the isomorphism here comes
from Hermitian representatives and the universal property `Pauli.existsUnique_hom`, and it
depends on the choice of the logical frame. -/
noncomputable def quotientEquiv :
    S.normalizer ⧸ S.toSubgroup.subgroupOf S.normalizer ≃* Pauli lam :=
  (MulEquiv.ofBijective L.toQuotient L.toQuotient_bijective).symm

/-- The Pauli operator on the logical qubits performed by an element of the normalizer
(Gottesman, Section 3.4.2, pp. 53-54). -/
noncomputable def logicalHom : S.normalizer →* Pauli lam :=
  L.quotientEquiv.toMonoidHom.comp (QuotientGroup.mk' _)

/-- The logical operator `toHom P` performs `P`. -/
@[simp] theorem logicalHom_toHom (P : Pauli lam) :
    L.logicalHom ⟨L.toHom P, L.toHom_mem_normalizer P⟩ = P :=
  (MulEquiv.ofBijective L.toQuotient L.toQuotient_bijective).symm_apply_apply P

theorem logicalHom_surjective : Function.Surjective L.logicalHom :=
  fun P => ⟨_, L.logicalHom_toHom P⟩

/-- The elements of the normalizer that perform the identity are those of the stabilizer
(Gottesman, Proposition 3.10, p. 53, in terms of the logical operation). -/
theorem logicalHom_eq_one_iff {N : S.normalizer} : L.logicalHom N = 1 ↔ (N : Pauli ι) ∈ S := by
  rw [logicalHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, map_eq_one_iff _
    L.quotientEquiv.injective, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff,
    Subgroup.mem_subgroupOf, mem_toSubgroup]

/-- An element of the normalizer is its logical operator times an element of the stabilizer
(Gottesman, Theorem 3.11, p. 53). -/
theorem toHom_logicalHom_inv_mul_mem (N : S.normalizer) :
    (L.toHom (L.logicalHom N))⁻¹ * (N : Pauli ι) ∈ S := by
  let M : S.normalizer := ⟨L.toHom (L.logicalHom N), L.toHom_mem_normalizer _⟩⁻¹ * N
  change (M : Pauli ι) ∈ S
  rw [← L.logicalHom_eq_one_iff]
  simp [M]

/-- A phase performs that phase (Gottesman, Theorem 3.11, p. 53). -/
theorem logicalHom_scalar (a : ZMod 4) :
    L.logicalHom ⟨scalar a, S.scalar_mem_normalizer a⟩ = scalar a := by
  have h : (⟨scalar a, S.scalar_mem_normalizer a⟩ : S.normalizer) =
      ⟨L.toHom (scalar a), L.toHom_mem_normalizer (scalar a)⟩ :=
    Subtype.ext (L.toHom_scalar a).symm
  rw [h, logicalHom_toHom]

end LogicalFrame

end StabCode
