/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Generators

/-!
# Independent generators in multiplicative form

The notes define generators `G_1, …, G_r` of a stabilizer `S` multiplicatively: they are
independent when `G_1^{b_1} ⋯ G_r^{b_r} = I` with `b_i ∈ {0, 1}` forces every `b_i = 0`, and
they generate when every element of `S` is such a product. The library defines independence of
a family of Pauli operators by linear independence of their binary symplectic vectors
(`GenPauli.IsIndependent`). This file proves that the two notions agree.

For pairwise commuting Pauli operators, independence of the symplectic vectors means that no
nontrivial product of distinct members is a phase; for commuting Hermitian operators, that no
nontrivial product is `±I`; and inside a stabilizer, that no nontrivial product is `I`, which is
condition (a) of the notes. A product `G_1^{b_1} ⋯ G_r^{b_r}` is written as the product of the
members indexed by the finite set `{i | b_i = 1}`.

Source: R. Trivedi, *NAT3045: Quantum error correction and fault tolerance* (Summer 2026),
Part 1, Definition 4.6 and the remark after the check matrix of the `[[5, 1, 3]]` code in
Section 4.3 ("`P_1, …, P_k` are independent if and only if `v_{P_1}, …, v_{P_k}` are linearly
independent").

## Main definitions

* `Pauli.subsetProd M hc s`: the product `∏_{i ∈ s} M i` of commuting Pauli operators.

## Main statements

* `Pauli.isIndependent_iff_forall_subsetProd_eq_scalar`: independence of commuting operators
  means that no nontrivial product is a phase.
* `Pauli.isIndependent_iff_forall_subsetProd_eq_one_or_neg_one`: for commuting Hermitian
  operators, no nontrivial product is `±I`.
* `StabCode.isIndependent_iff_forall_subsetProd_eq_one`: inside a stabilizer, no nontrivial
  product is `I` (Definition 4.6 (a)).
* `StabCode.IsGeneratedBy.exists_subsetProd_eq`: every element of `S` is a product of distinct
  generators (Definition 4.6 (b)).
* `StabCode.isBasis_iff`: Definition 4.6 describes exactly the bases of the library.
-/

open Finset

namespace Pauli

variable {ι κ : Type*} [Fintype ι]

/-- The product `∏_{i ∈ s} M i` of a family of pairwise commuting Pauli operators over a finite
set of indices: the product `G_1^{b_1} ⋯ G_r^{b_r}` of Trivedi, NAT3045 (2026), Part 1,
Definition 4.6, for `s = {i | b_i = 1}`. -/
def subsetProd (M : κ → Pauli ι) (hc : ∀ i j, Commute (M i) (M j)) (s : Finset κ) : Pauli ι :=
  s.noncommProd M (setPairwise_commute hc _)

variable {M : κ → Pauli ι} {hc : ∀ i j, Commute (M i) (M j)}

@[simp] theorem subsetProd_empty : subsetProd M hc ∅ = 1 :=
  Finset.noncommProd_empty _ _

/-- Adding an index to the set multiplies the product by the corresponding operator. -/
theorem subsetProd_insert [DecidableEq κ] {j : κ} {s : Finset κ} (hj : j ∉ s) :
    subsetProd M hc (insert j s) = M j * subsetProd M hc s :=
  Finset.noncommProd_insert_of_notMem _ _ _ _ hj

/-- The symplectic vector of a product is the sum of the symplectic vectors. -/
theorem toSymp_subsetProd (s : Finset κ) :
    (subsetProd M hc s).toSymp = ∑ i ∈ s, (M i).toSymp :=
  toSymp_noncommProd s M _

/-- A product of commuting operators that square to `I` squares to `I`. -/
theorem subsetProd_mul_self (hsq : ∀ i, M i * M i = 1) (s : Finset κ) :
    subsetProd M hc s * subsetProd M hc s = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have hcomm : Commute (M j) (subsetProd M hc s) :=
      Finset.noncommProd_commute _ _ _ _ fun i _ ↦ hc j i
    rw [subsetProd_insert hj, mul_assoc, ← mul_assoc (subsetProd M hc s), ← hcomm.eq, mul_assoc,
      ih, mul_one, hsq]

/-- **Independence as the absence of trivial products**: commuting Pauli operators are
independent exactly when no product of a nonempty set of them has zero symplectic vector
(Trivedi, NAT3045 (2026), Part 1, Section 4.3: independence of `P_1, …, P_k` is linear
independence of `v_{P_1}, …, v_{P_k}`). -/
theorem isIndependent_iff_forall_toSymp_subsetProd :
    GenPauli.IsIndependent M ↔ ∀ s, (subsetProd M hc s).toSymp = 0 → s = ∅ := by
  constructor
  · intro hi s hs
    rw [toSymp_subsetProd] at hs
    by_contra hne
    obtain ⟨i, hi'⟩ := Finset.ne_empty_iff_nonempty.1 hne
    exact one_ne_zero (linearIndependent_iff'.1 hi s (fun _ ↦ 1) (by simpa using hs) i hi')
  · intro h
    rw [GenPauli.IsIndependent, linearIndependent_iff']
    intro t g hg i hi
    classical
    have hsum : ∑ j ∈ t, g j • (M j).toSymp = ∑ j ∈ t.filter (g · ≠ 0), (M j).toSymp := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases F2.eq_zero_or_eq_one (g j) with h0 | h1
      · simp [h0]
      · simp [h1]
    have he := h _ (by rw [toSymp_subsetProd, ← hsum, hg])
    by_contra hgi
    exact Finset.notMem_empty i (he ▸ Finset.mem_filter.2 ⟨hi, hgi⟩)

/-- **Commuting Pauli operators are independent exactly when no product of a nonempty set of
them is a phase** `i^a I` (Trivedi, NAT3045 (2026), Part 1, Section 4.3: "no one of them can be
expressed as a product of others", up to phase). -/
theorem isIndependent_iff_forall_subsetProd_eq_scalar :
    GenPauli.IsIndependent M ↔ ∀ s (a : ZMod 4), subsetProd M hc s = GenPauli.scalar a → s = ∅ := by
  rw [isIndependent_iff_forall_toSymp_subsetProd (hc := hc)]
  refine forall_congr' fun s ↦ ⟨fun h a ha ↦ h (by rw [ha, GenPauli.toSymp_scalar]),
    fun h h0 ↦ h _ (GenPauli.toSymp_eq_zero_iff.1 h0)⟩

/-- **Commuting Hermitian Pauli operators are independent exactly when no product of a nonempty
set of them is `±I`** (Trivedi, NAT3045 (2026), Part 1, Definition 4.6 (a), where the product
`I` is replaced by `±I` for operators outside a stabilizer). -/
theorem isIndependent_iff_forall_subsetProd_eq_one_or_neg_one
    (hH : ∀ i, (M i).IsHermitian) :
    GenPauli.IsIndependent M ↔
      ∀ s, (subsetProd M hc s = 1 ∨ subsetProd M hc s = -1) → s = ∅ := by
  rw [isIndependent_iff_forall_toSymp_subsetProd (hc := hc)]
  refine forall_congr' fun s ↦ ⟨fun h h1 ↦ h ?_, fun h h0 ↦ h ?_⟩
  · rcases h1 with h1 | h1 <;> rw [h1] <;> simp
  · have hsq := subsetProd_mul_self (hc := hc)
      (fun i ↦ GenPauli.isHermitian_iff_mul_self.1 (hH i)) s
    rw [GenPauli.toSymp_eq_zero_iff.1 h0, ← GenPauli.scalar_add, GenPauli.scalar_eq_one] at hsq
    rw [GenPauli.toSymp_eq_zero_iff.1 h0, GenPauli.neg_one_eq_scalar, ← GenPauli.scalar_zero,
      GenPauli.scalar_inj, GenPauli.scalar_inj]
    revert hsq
    generalize (subsetProd M hc s).phase = a
    revert a
    decide

end Pauli

namespace StabCode

open Pauli

variable {ι κ : Type*} [Fintype ι] {S : StabCode ι} {M : κ → Pauli ι}

/-- Elements of a stabilizer commute pairwise, so a family of them has products over sets of
indices. -/
theorem commute_of_forall_mem (hM : ∀ i, M i ∈ S) (i j : κ) : Commute (M i) (M j) :=
  S.commute (hM i) (hM j)

/-- A product of members of a stabilizer lies in the stabilizer. -/
theorem subsetProd_mem (hM : ∀ i, M i ∈ S) (s : Finset κ) :
    subsetProd M (commute_of_forall_mem hM) s ∈ S :=
  Subgroup.noncommProd_mem S.toSubgroup _ fun i _ ↦ hM i

/-- **Definition 4.6 (a)**: elements `G_1, …, G_r` of a stabilizer are independent exactly when
`G_1^{b_1} ⋯ G_r^{b_r} = I` forces `b_1 = ⋯ = b_r = 0` (Trivedi, NAT3045 (2026), Part 1,
Definition 4.6 (a)). -/
theorem isIndependent_iff_forall_subsetProd_eq_one (hM : ∀ i, M i ∈ S) :
    GenPauli.IsIndependent M ↔ ∀ s, subsetProd M (commute_of_forall_mem hM) s = 1 → s = ∅ := by
  rw [isIndependent_iff_forall_toSymp_subsetProd (hc := commute_of_forall_mem hM)]
  exact forall_congr' fun s ↦ ⟨fun h h1 ↦ h (by rw [h1, GenPauli.toSymp_one]),
    fun h h0 ↦ h (S.eq_one_of_toSymp_eq_zero (subsetProd_mem hM s) h0)⟩

/-- **Definition 4.6 (b)**: every element of a stabilizer is a product `G_1^{b_1} ⋯ G_r^{b_r}`
of its generators with `b_i ∈ {0, 1}` (Trivedi, NAT3045 (2026), Part 1, Definition 4.6 (b) and
the remark after it: `G_i^2 = I`). -/
theorem IsGeneratedBy.exists_subsetProd_eq (h : S.IsGeneratedBy M) {P : Pauli ι} (hP : P ∈ S) :
    ∃ s, subsetProd M h.commute s = P := by
  classical
  have hsq : ∀ i, M i * M i = 1 := fun i ↦ GenPauli.isHermitian_iff_mul_self.1 (h.isHermitian i)
  rw [← mem_toSubgroup, ← h] at hP
  induction hP using Subgroup.closure_induction_left with
  | one => exact ⟨∅, subsetProd_empty⟩
  | mul_left _ hx _ _ ih =>
    obtain ⟨j, rfl⟩ := hx
    obtain ⟨s, rfl⟩ := ih
    obtain ⟨t, ht⟩ := exists_mul_noncommProd_eq hsq h.commute j s
    exact ⟨t, ht.symm⟩
  | inv_mul_cancel _ hx _ _ ih =>
    obtain ⟨j, rfl⟩ := hx
    obtain ⟨s, rfl⟩ := ih
    rw [h.isHermitian j]
    obtain ⟨t, ht⟩ := exists_mul_noncommProd_eq hsq h.commute j s
    exact ⟨t, ht.symm⟩

/-- **Definition 4.6 describes the bases of a stabilizer**: a family `G_1, …, G_r` of elements of
`S` is a basis exactly when no nontrivial product of distinct members is `I` and every element of
`S` is a product of distinct members (Trivedi, NAT3045 (2026), Part 1, Definition 4.6). The
number `r` of generators, the rank of the notes, is then `S.rank` (`StabCode.IsBasis.card_eq`). -/
theorem isBasis_iff (hM : ∀ i, M i ∈ S) :
    S.IsBasis M ↔ (∀ s, subsetProd M (commute_of_forall_mem hM) s = 1 → s = ∅) ∧
      ∀ P ∈ S, ∃ s, subsetProd M (commute_of_forall_mem hM) s = P := by
  rw [← isIndependent_iff_forall_subsetProd_eq_one hM]
  constructor
  · exact fun h ↦ ⟨h.isIndependent, fun P hP ↦ h.isGeneratedBy.exists_subsetProd_eq hP⟩
  · rintro ⟨hi, hg⟩
    refine ⟨le_antisymm ?_ fun P hP ↦ ?_, hi⟩
    · rw [Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      exact hM i
    · obtain ⟨s, rfl⟩ := hg P hP
      exact Subgroup.noncommProd_mem _ _ fun i _ ↦ Subgroup.subset_closure ⟨i, rfl⟩

end StabCode
