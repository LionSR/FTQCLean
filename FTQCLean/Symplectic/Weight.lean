/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Symplectic.Basic
import Mathlib.Data.Finset.Card
import Mathlib.InformationTheory.Hamming

/-!
# Support and weight of symplectic vectors

The *support* of a symplectic vector `(x | z)` is the set of sites `i` with `x i ≠ 0` or
`z i ≠ 0`, and its *weight* is the number of such sites. A site counts once whether the vector is
of `X`, `Y` or `Z` type there; this is not the Hamming weight of the vector as a function on
`ι ⊕ ι`, which counts a site of `Y` type twice.

Source: Gottesman, Section 1.2.5 and Section 3.1 (weight of a Pauli operator, p. 46), Section 3.5
(restriction of operators to a set of qubits), Section 8.1.

## Main definitions

* `Symp.support`, `Symp.weight`.
* `Symp.supported s`: the subspace of vectors that vanish outside the set of sites `s`.
* `Symp.restrict s`: the projection that sets a vector to zero outside `s`.

## Main statements

* `Symp.weight_add_le`: the weight is subadditive.
* `Symp.hammingNorm_x_le_weight`, `Symp.hammingNorm_z_le_weight`, `Symp.weight_mk_zero_right`,
  `Symp.weight_mk_zero_left`: the weight against the Hamming weights of the two parts.
* `Symp.mem_supported_iff`: membership in `supported s` in terms of the support.
* `Symp.form_eq_zero_of_disjoint`: vectors with disjoint supports are orthogonal.
-/

open Matrix

namespace Symp

variable {ι K : Type*}

section Support

variable [Fintype ι] [DecidableEq K]

section Zero

variable [Zero K]

/-- The support of a symplectic vector: the sites where its `x` part or its `z` part is not
zero. -/
def support (v : Symp ι K) : Finset ι :=
  Finset.univ.filter fun i => v (Sum.inl i) ≠ 0 ∨ v (Sum.inr i) ≠ 0

/-- The weight of a symplectic vector: the number of sites in its support (Gottesman, p. 46,
for the vector of a Pauli operator). -/
def weight (v : Symp ι K) : ℕ := (support v).card

@[simp] theorem mem_support {v : Symp ι K} {i : ι} :
    i ∈ support v ↔ v (Sum.inl i) ≠ 0 ∨ v (Sum.inr i) ≠ 0 := by
  simp [support]

theorem notMem_support {v : Symp ι K} {i : ι} :
    i ∉ support v ↔ v (Sum.inl i) = 0 ∧ v (Sum.inr i) = 0 := by
  rw [mem_support, not_or, not_not, not_not]

@[simp] theorem support_zero : support (0 : Symp ι K) = ∅ := by
  ext i; simp

@[simp] theorem support_eq_empty {v : Symp ι K} : support v = ∅ ↔ v = 0 := by
  constructor
  · intro h
    funext j
    have hj : ∀ i, i ∉ support v := fun i => by rw [h]; exact Finset.notMem_empty i
    cases j with
    | inl i => exact (notMem_support.1 (hj i)).1
    | inr i => exact (notMem_support.1 (hj i)).2
  · rintro rfl
    exact support_zero

@[simp] theorem weight_zero : weight (0 : Symp ι K) = 0 := by
  simp [weight]

@[simp] theorem weight_eq_zero {v : Symp ι K} : weight v = 0 ↔ v = 0 := by
  rw [weight, Finset.card_eq_zero, support_eq_empty]

theorem weight_le_card (v : Symp ι K) : weight v ≤ Fintype.card ι :=
  Finset.card_le_univ _

/-- The weight is the number of sites where the `x` part or the `z` part does not vanish, written
as a sum over all sites. -/
theorem weight_eq_sum (v : Symp ι K) :
    weight v = ∑ i, if v (Sum.inl i) ≠ 0 ∨ v (Sum.inr i) ≠ 0 then 1 else 0 := by
  rw [weight, support, Finset.card_filter]

theorem support_mk (a b : ι → K) :
    support (mk a b) = Finset.univ.filter fun i => a i ≠ 0 ∨ b i ≠ 0 := rfl

/-- The weight of a vector of `X` type is the Hamming weight of its `x` part. -/
theorem weight_mk_zero_right (a : ι → K) : weight (mk a 0) = hammingNorm a := by
  simp [weight, support_mk, hammingNorm]

/-- The weight of a vector of `Z` type is the Hamming weight of its `z` part. -/
theorem weight_mk_zero_left (b : ι → K) : weight (mk 0 b) = hammingNorm b := by
  simp [weight, support_mk, hammingNorm]

end Zero

section Semiring

variable [Semiring K]

/-- The `x` part of a vector has at most as many nonzero entries as the weight. -/
theorem hammingNorm_x_le_weight (v : Symp ι K) : hammingNorm (x v) ≤ weight v :=
  Finset.card_le_card fun _ hi => mem_support.2 (Or.inl (Finset.mem_filter.1 hi).2)

/-- The `z` part of a vector has at most as many nonzero entries as the weight. -/
theorem hammingNorm_z_le_weight (v : Symp ι K) : hammingNorm (z v) ≤ weight v :=
  Finset.card_le_card fun _ hi => mem_support.2 (Or.inr (Finset.mem_filter.1 hi).2)

end Semiring

section Add

variable [AddZeroClass K]

/-- The support of a sum lies in the union of the supports. -/
theorem support_add_subset [DecidableEq ι] (v w : Symp ι K) :
    support (v + w) ⊆ support v ∪ support w := by
  intro i hi
  rw [Finset.mem_union]
  by_contra h
  rw [not_or, notMem_support, notMem_support] at h
  rw [mem_support, Pi.add_apply, Pi.add_apply, h.1.1, h.1.2, h.2.1, h.2.2, add_zero] at hi
  exact hi.elim (fun h => h rfl) fun h => h rfl

/-- The weight is subadditive. -/
theorem weight_add_le (v w : Symp ι K) : weight (v + w) ≤ weight v + weight w := by
  classical
  exact (Finset.card_le_card (support_add_subset v w)).trans (Finset.card_union_le _ _)

end Add

@[simp] theorem support_neg [AddGroup K] (v : Symp ι K) : support (-v) = support v := by
  ext i; simp

@[simp] theorem weight_neg [AddGroup K] (v : Symp ι K) : weight (-v) = weight v := by
  rw [weight, support_neg, weight]

/-- Multiplying by a nonzero scalar of a field does not change the support. -/
theorem support_smul [Field K] {c : K} (hc : c ≠ 0) (v : Symp ι K) :
    support (c • v) = support v := by
  ext i; simp [hc]

theorem weight_smul [Field K] {c : K} (hc : c ≠ 0) (v : Symp ι K) :
    weight (c • v) = weight v := by
  rw [weight, support_smul hc, weight]

end Support

section Supported

variable [Semiring K]

/-- The subspace of symplectic vectors that vanish outside the set of sites `s`. -/
def supported (s : Set ι) : Submodule K (Symp ι K) where
  carrier := {v | ∀ i, i ∉ s → v (Sum.inl i) = 0 ∧ v (Sum.inr i) = 0}
  add_mem' hv hw i hi := by simp [(hv i hi).1, (hv i hi).2, (hw i hi).1, (hw i hi).2]
  zero_mem' _ _ := ⟨rfl, rfl⟩
  smul_mem' c v hv i hi := by simp [(hv i hi).1, (hv i hi).2]

theorem mem_supported {s : Set ι} {v : Symp ι K} :
    v ∈ supported s ↔ ∀ i, i ∉ s → v (Sum.inl i) = 0 ∧ v (Sum.inr i) = 0 :=
  Iff.rfl

/-- A vector is supported on `s` exactly when its support lies in `s`. -/
theorem mem_supported_iff [Fintype ι] [DecidableEq K] {s : Set ι} {v : Symp ι K} :
    v ∈ supported s ↔ (support v : Set ι) ⊆ s := by
  rw [mem_supported]
  constructor
  · intro h i hi
    by_contra his
    exact (notMem_support.2 (h i his)) hi
  · intro h i his
    exact notMem_support.1 fun hi => his (h hi)

theorem supported_mono {s t : Set ι} (h : s ⊆ t) :
    (supported s : Submodule K (Symp ι K)) ≤ supported t :=
  fun _ hv i hi => hv i fun his => hi (h his)

@[simp] theorem supported_univ : (supported Set.univ : Submodule K (Symp ι K)) = ⊤ :=
  eq_top_iff.2 fun _ _ i hi => (hi (Set.mem_univ i)).elim

@[simp] theorem supported_empty : (supported ∅ : Submodule K (Symp ι K)) = ⊥ := by
  refine eq_bot_iff.2 fun v hv => ?_
  rw [Submodule.mem_bot]
  funext j
  cases j with
  | inl i => exact (hv i (Set.notMem_empty i)).1
  | inr i => exact (hv i (Set.notMem_empty i)).2

/-- The projection of the symplectic space that sets a vector to zero outside the sites `s`. -/
def restrict (s : Set ι) [DecidablePred (· ∈ s)] : Symp ι K →ₗ[K] Symp ι K where
  toFun v := mk (fun i => if i ∈ s then v (Sum.inl i) else 0)
    (fun i => if i ∈ s then v (Sum.inr i) else 0)
  map_add' v w := by
    apply ext_xz <;> funext i <;> by_cases hi : i ∈ s <;> simp [hi]
  map_smul' c v := by
    apply ext_xz <;> funext i <;> by_cases hi : i ∈ s <;> simp [hi]

@[simp] theorem restrict_apply_inl (s : Set ι) [DecidablePred (· ∈ s)] (v : Symp ι K) (i : ι) :
    restrict s v (Sum.inl i) = if i ∈ s then v (Sum.inl i) else 0 := rfl

@[simp] theorem restrict_apply_inr (s : Set ι) [DecidablePred (· ∈ s)] (v : Symp ι K) (i : ι) :
    restrict s v (Sum.inr i) = if i ∈ s then v (Sum.inr i) else 0 := rfl

theorem restrict_mem_supported (s : Set ι) [DecidablePred (· ∈ s)] (v : Symp ι K) :
    restrict s v ∈ supported s :=
  fun i hi => by simp [hi]

/-- A vector is supported on `s` exactly when restricting it to `s` does not change it. -/
theorem restrict_eq_self_iff {s : Set ι} [DecidablePred (· ∈ s)] {v : Symp ι K} :
    restrict s v = v ↔ v ∈ supported s := by
  constructor
  · intro h
    rw [← h]
    exact restrict_mem_supported s v
  · intro h
    funext j
    cases j with
    | inl i => by_cases hi : i ∈ s <;> simp [hi, (h i _).1]
    | inr i => by_cases hi : i ∈ s <;> simp [hi, (h i _).2]

end Supported

section Form

variable [Fintype ι] [CommRing K]

/-- Symplectic vectors supported on disjoint sets of sites are orthogonal. -/
theorem form_eq_zero_of_disjoint {s t : Set ι} (hst : Disjoint s t) {v w : Symp ι K}
    (hv : v ∈ supported s) (hw : w ∈ supported t) : form v w = 0 := by
  have key : ∀ i, v (Sum.inr i) * w (Sum.inl i) = 0 ∧ v (Sum.inl i) * w (Sum.inr i) = 0 := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨h1, h2⟩ := hw i (Set.disjoint_left.1 hst hi)
      simp [h1, h2]
    · obtain ⟨h1, h2⟩ := hv i hi
      simp [h1, h2]
  simp [form_apply, dotProduct, key]

/-- Restriction to a set of sites is self-adjoint for the symplectic form. -/
theorem form_restrict_left (s : Set ι) [DecidablePred (· ∈ s)] (v w : Symp ι K) :
    form (restrict s v) w = form v (restrict s w) := by
  simp [form_apply, dotProduct, ite_mul, mul_ite]

end Form

end Symp
