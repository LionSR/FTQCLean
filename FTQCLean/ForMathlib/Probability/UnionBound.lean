/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Weighted union bounds for finite sums

The union bound of finite probability, in the form used throughout the fault-tolerance layer:
a sum of nonnegative weights over a union of finite sets is at most the sum of the sums.
Mathlib has the cardinality version (`Finset.card_biUnion_le`); the weighted version is stated
here for an arbitrary ordered additive commutative monoid.

## Main statements

* `Finset.sum_biUnion_le_sum_of_nonneg`: the weighted union bound.
* `Finset.sum_image_le_sum_of_nonneg`: a sum over an image is at most the sum over the source.
* `Finset.sum_filter_exists_le`: a sum over the elements having at least one of finitely many
  properties is at most the sum, over the properties, of the sums over their elements.
-/

namespace Finset

variable {ι α M : Type*} [AddCommMonoid M] [PartialOrder M] [IsOrderedAddMonoid M]

/-- Weighted union bound: for nonnegative weights, the total weight of a finite union is at most
the sum of the total weights of its members. -/
theorem sum_biUnion_le_sum_of_nonneg [DecidableEq α] (s : Finset ι) (t : ι → Finset α)
    (f : α → M) (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ s.biUnion t, f a ≤ ∑ i ∈ s, ∑ a ∈ t i, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [biUnion_insert, sum_insert hi]
    calc ∑ a ∈ t i ∪ s.biUnion t, f a
        ≤ ∑ a ∈ t i ∪ s.biUnion t, f a + ∑ a ∈ t i ∩ s.biUnion t, f a :=
          le_add_of_nonneg_right (sum_nonneg fun a _ => hf a)
      _ = ∑ a ∈ t i, f a + ∑ a ∈ s.biUnion t, f a := sum_union_inter
      _ ≤ ∑ a ∈ t i, f a + ∑ j ∈ s, ∑ a ∈ t j, f a := by gcongr

/-- For nonnegative weights, a sum over the image of a map is at most the sum over its source. -/
theorem sum_image_le_sum_of_nonneg [DecidableEq α] (s : Finset ι) (g : ι → α)
    (f : α → M) (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ s.image g, f a ≤ ∑ i ∈ s, f (g i) := by
  have h := sum_biUnion_le_sum_of_nonneg s (fun i => {g i}) f hf
  rw [biUnion_singleton] at h
  simpa using h

/-- Union bound for two properties. -/
theorem sum_filter_or_le [Fintype α] {f : α → M} (hf : ∀ a, 0 ≤ f a) (P Q : α → Prop)
    [DecidablePred P] [DecidablePred Q] :
    ∑ a with (P a ∨ Q a), f a ≤ ∑ a with P a, f a + ∑ a with Q a, f a := by
  classical
  rw [filter_or, ← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun a _ => hf a)

/-- Union bound over a finite family of properties: the total weight of the elements having at
least one property `E i`, `i ∈ s`, is at most the sum over `i ∈ s` of the weight of `E i`. -/
theorem sum_filter_exists_le [Fintype α] (s : Finset ι) (E : ι → α → Prop)
    [∀ i, DecidablePred (E i)] [DecidablePred fun a => ∃ i ∈ s, E i a]
    (f : α → M) (hf : ∀ a, 0 ≤ f a) :
    ∑ a with ∃ i ∈ s, E i a, f a ≤ ∑ i ∈ s, ∑ a with E i a, f a := by
  classical
  have h : (univ.filter fun a => ∃ i ∈ s, E i a) = s.biUnion fun i => univ.filter (E i) := by
    ext a
    simp
  rw [h]
  exact sum_biUnion_le_sum_of_nonneg s _ f hf

end Finset
