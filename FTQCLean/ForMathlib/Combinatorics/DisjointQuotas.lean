/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Sigma

/-!
# Simultaneous disjoint quotas under a multiplicity bound

If each point belongs to at most `d` sets, one can choose disjoint
subsets, taking any integer quota up to a `1/d` share from each set.
This is the capacitated form of Hall's lemma needed for pipelining.
-/

open Finset

namespace Finset

variable {κ ι : Type*} [Fintype κ] [DecidableEq ι] {d : ℕ}

/-- A multiplicity bound implies Hall's condition after replacing
each member of the family by as many copies as its quota. -/
theorem exists_disjoint_quota (S : κ → Finset ι) (b : κ → ℕ) (hd : 0 < d)
    (hrow : ∀ j, d * b j ≤ #(S j))
    (hcol : ∀ i, #(univ.filter fun j => i ∈ S j) ≤ d) :
    ∃ U : κ → Finset ι, (∀ j, U j ⊆ S j) ∧ (∀ j, #(U j) = b j) ∧
      ∀ i j k, i ∈ U j → i ∈ U k → j = k := by
  classical
  let P : (Σ j, Fin (b j)) → Finset ι := fun u => S u.1
  have hh (X : Finset (Σ j, Fin (b j))) : #X ≤ #(X.biUnion P) := by
    let J := X.image Sigma.fst
    let N := X.biUnion P
    have hX : X ⊆ J.sigma (fun j => (univ : Finset (Fin (b j)))) :=
      fun u hu => mem_sigma.mpr ⟨mem_image_of_mem _ hu, mem_univ _⟩
    have h₁ : #X ≤ ∑ j ∈ J, b j := by simpa [card_sigma] using card_le_card hX
    have h₂ (j : κ) (hj : j ∈ J) : S j ⊆ N := by
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hj
      exact fun _ hi => mem_biUnion.mpr ⟨u, hu, hi⟩
    have h₃ (i : ι) : #(J.filter fun j => i ∈ S j) ≤ d :=
      (card_le_card (filter_subset_filter _ (subset_univ J))).trans (hcol i)
    apply Nat.le_of_mul_le_mul_left _ hd
    calc
      d * #X ≤ d * ∑ j ∈ J, b j := Nat.mul_le_mul_left d h₁
      _ ≤ ∑ j ∈ J, #(S j) := by rw [mul_sum]; exact sum_le_sum fun j _ => hrow j
      _ = ∑ i ∈ N, #(J.filter fun j => i ∈ S j) := by
        simp only [card_filter]
        rw [sum_comm]
        refine sum_congr rfl fun j hj => ?_
        rw [← card_filter]
        congr 1
        ext i
        exact ⟨fun hi => mem_filter.mpr ⟨h₂ j hj hi, hi⟩, fun hi => (mem_filter.mp hi).2⟩
      _ ≤ ∑ _i ∈ N, d := sum_le_sum fun i _ => h₃ i
      _ = d * #(X.biUnion P) := by rw [sum_const, nsmul_eq_mul, Nat.cast_id, mul_comm]
  obtain ⟨f, hf, hmem⟩ := (all_card_le_biUnion_card_iff_exists_injective P).mp hh
  let g := fun j (u : Fin (b j)) => f ⟨j, u⟩
  refine ⟨fun j => univ.image (g j), fun j => image_subset_iff.mpr fun u _ => hmem ⟨j, u⟩,
    fun j => ?_, ?_⟩
  · have hg : Function.Injective (g j) := fun _ _ he => by simpa using hf he
    rw [card_image_of_injective _ hg, card_univ, Fintype.card_fin]
  intro i j k hj hk
  obtain ⟨x, _, rfl⟩ := mem_image.mp hj
  obtain ⟨y, _, he⟩ := mem_image.mp hk
  exact congrArg Sigma.fst (hf he.symm)

end Finset
