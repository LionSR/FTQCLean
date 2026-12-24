/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Pauli.Basic
import FTQCLean.Symplectic.Weight
/-!
# Support and weight of Pauli operators

The support of an element of a Pauli group is the set of sites where it is not a multiple of the
identity, and its weight is the size of the support. Both depend only on the symplectic vector:
phases do not count. The elements supported on a set of sites form a subgroup, which contains
all phases; elements supported on disjoint sets commute.

Source: Gottesman, Section 3.1 (weight of a Pauli operator, p. 46), Section 8.1.

## Main definitions

* `GenPauli.support`, `GenPauli.weight`.
* `GenPauli.supportedOn s`: the subgroup of elements acting trivially outside `s`.

## Main statements

* `GenPauli.weight_mul_le`: the weight is subadditive under products.
* `GenPauli.weight_eq_zero`: weight zero means a phase.
* `GenPauli.commute_of_disjoint`: elements with disjoint supports commute.
-/

namespace GenPauli

variable {ι K A : Type*} [CommRing K] [AddCommGroup A] {φ : K →+ A}

section Weight

variable [Fintype ι] [DecidableEq K]

/-- The support of an element of the Pauli group: the sites where its `x` part or its `z` part
is not zero. -/
def support (P : GenPauli ι φ) : Finset ι := Symp.support P.toSymp

/-- The weight of an element of the Pauli group: the number of sites on which it acts
nontrivially (Gottesman, p. 46). -/
def weight (P : GenPauli ι φ) : ℕ := Symp.weight P.toSymp

theorem support_def (P : GenPauli ι φ) : P.support = Symp.support P.toSymp := rfl

theorem weight_def (P : GenPauli ι φ) : P.weight = Symp.weight P.toSymp := rfl

theorem weight_eq_card_support (P : GenPauli ι φ) : P.weight = P.support.card := rfl

@[simp] theorem mem_support {P : GenPauli ι φ} {i : ι} :
    i ∈ P.support ↔ P.x i ≠ 0 ∨ P.z i ≠ 0 :=
  Symp.mem_support

@[simp] theorem weight_one : (1 : GenPauli ι φ).weight = 0 := by
  rw [weight_def, toSymp_one, Symp.weight_zero]

@[simp] theorem weight_scalar (a : A) : (scalar a : GenPauli ι φ).weight = 0 := by
  rw [weight_def, toSymp_scalar, Symp.weight_zero]

/-- An element has weight zero exactly when it is a phase. -/
theorem weight_eq_zero {P : GenPauli ι φ} : P.weight = 0 ↔ P = scalar P.phase := by
  rw [weight_def, Symp.weight_eq_zero, toSymp_eq_zero_iff]

/-- The `x` part of an element has at most as many nonzero entries as its weight. -/
theorem hammingNorm_x_le_weight (P : GenPauli ι φ) : hammingNorm P.x ≤ P.weight :=
  Symp.hammingNorm_x_le_weight P.toSymp

/-- The `z` part of an element has at most as many nonzero entries as its weight. -/
theorem hammingNorm_z_le_weight (P : GenPauli ι φ) : hammingNorm P.z ≤ P.weight :=
  Symp.hammingNorm_z_le_weight P.toSymp

/-- The weight of a product of `X`'s is the Hamming weight of its vector. -/
theorem weight_ofX (a : ι → K) : (ofX a : GenPauli ι φ).weight = hammingNorm a :=
  congrArg Finset.card (Finset.ext fun i => by simp [toSymp_ofX])

/-- The weight of a product of `Z`'s is the Hamming weight of its vector. -/
theorem weight_ofZ (b : ι → K) : (ofZ b : GenPauli ι φ).weight = hammingNorm b :=
  congrArg Finset.card (Finset.ext fun i => by simp [toSymp_ofZ])

theorem weight_le_card (P : GenPauli ι φ) : P.weight ≤ Fintype.card ι :=
  Symp.weight_le_card _

/-- The weight of a product is at most the sum of the weights. -/
theorem weight_mul_le (P Q : GenPauli ι φ) : (P * Q).weight ≤ P.weight + Q.weight := by
  rw [weight_def, toSymp_mul]
  exact Symp.weight_add_le _ _

@[simp] theorem weight_inv (P : GenPauli ι φ) : P⁻¹.weight = P.weight := by
  rw [weight_def, toSymp_inv, Symp.weight_neg, weight_def]

/-- Elements with the same symplectic vector have the same weight. -/
theorem weight_congr {P Q : GenPauli ι φ} (h : P.toSymp = Q.toSymp) : P.weight = Q.weight := by
  rw [weight_def, h, weight_def]

@[simp] theorem weight_scalar_mul (a : A) (P : GenPauli ι φ) :
    (scalar a * P).weight = P.weight :=
  weight_congr (by simp)

/-- The generator `X` at a site has support `{j}`. -/
theorem support_X [DecidableEq ι] [Nontrivial K] (j : ι) :
    (X j : GenPauli ι φ).support = {j} := by
  ext i
  by_cases h : i = j <;> simp [h]

/-- The generator `Z` at a site has support `{j}`. -/
theorem support_Z [DecidableEq ι] [Nontrivial K] (j : ι) :
    (Z j : GenPauli ι φ).support = {j} := by
  ext i
  by_cases h : i = j <;> simp [h]

/-- The generator `X` at a site has weight one. -/
theorem weight_X [DecidableEq ι] [Nontrivial K] (j : ι) : (X j : GenPauli ι φ).weight = 1 := by
  rw [weight_eq_card_support, support_X, Finset.card_singleton]

/-- The generator `Z` at a site has weight one. -/
theorem weight_Z [DecidableEq ι] [Nontrivial K] (j : ι) : (Z j : GenPauli ι φ).weight = 1 := by
  rw [weight_eq_card_support, support_Z, Finset.card_singleton]

end Weight

section SupportedOn

variable [Fintype ι]

/-- The subgroup of elements of the Pauli group that act trivially outside the set of sites
`s`. It contains all phases. -/
def supportedOn (s : Set ι) : Subgroup (GenPauli ι φ) where
  carrier := {P | P.toSymp ∈ Symp.supported s}
  mul_mem' {P Q} hP hQ := by
    change (P * Q).toSymp ∈ Symp.supported s
    rw [toSymp_mul]
    exact add_mem hP hQ
  one_mem' := by
    change (1 : GenPauli ι φ).toSymp ∈ Symp.supported s
    rw [toSymp_one]
    exact zero_mem _
  inv_mem' {P} hP := by
    change P⁻¹.toSymp ∈ Symp.supported s
    rw [toSymp_inv]
    exact neg_mem hP

theorem mem_supportedOn_iff_toSymp {s : Set ι} {P : GenPauli ι φ} :
    P ∈ supportedOn s ↔ P.toSymp ∈ Symp.supported s :=
  Iff.rfl

theorem mem_supportedOn {s : Set ι} {P : GenPauli ι φ} :
    P ∈ supportedOn s ↔ ∀ i, i ∉ s → P.x i = 0 ∧ P.z i = 0 :=
  Iff.rfl

/-- An element is supported on `s` exactly when its support lies in `s`. -/
theorem mem_supportedOn_iff_support [DecidableEq K] {s : Set ι} {P : GenPauli ι φ} :
    P ∈ supportedOn s ↔ (P.support : Set ι) ⊆ s :=
  Symp.mem_supported_iff

theorem scalar_mem_supportedOn (s : Set ι) (a : A) : (scalar a : GenPauli ι φ) ∈ supportedOn s :=
  fun _ _ => ⟨rfl, rfl⟩

theorem supportedOn_mono {s t : Set ι} (h : s ⊆ t) :
    (supportedOn s : Subgroup (GenPauli ι φ)) ≤ supportedOn t :=
  fun _ hP => Symp.supported_mono h hP

@[simp] theorem supportedOn_univ : (supportedOn Set.univ : Subgroup (GenPauli ι φ)) = ⊤ :=
  eq_top_iff.2 fun _ _ i hi => (hi (Set.mem_univ i)).elim

theorem X_mem_supportedOn [DecidableEq ι] {s : Set ι} {j : ι} (hj : j ∈ s) :
    (X j : GenPauli ι φ) ∈ supportedOn s := by
  intro i hi
  have hij : i ≠ j := fun h => hi (h ▸ hj)
  exact ⟨by simp [toSymp, hij], rfl⟩

theorem Z_mem_supportedOn [DecidableEq ι] {s : Set ι} {j : ι} (hj : j ∈ s) :
    (Z j : GenPauli ι φ) ∈ supportedOn s := by
  intro i hi
  have hij : i ≠ j := fun h => hi (h ▸ hj)
  exact ⟨rfl, by simp [toSymp, hij]⟩

/-- Elements of the Pauli group supported on disjoint sets of sites commute. -/
theorem commute_of_disjoint {s t : Set ι} (hst : Disjoint s t) {P Q : GenPauli ι φ}
    (hP : P ∈ supportedOn s) (hQ : Q ∈ supportedOn t) : Commute P Q := by
  rw [commute_iff, Symp.form_eq_zero_of_disjoint hst hP hQ, map_zero]

end SupportedOn

end GenPauli
