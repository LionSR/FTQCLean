/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The Erdős–Rado sunflower lemma

A **sunflower** with core `Y` is a family of sets any two of which meet exactly in `Y`.

**Theorem** (`Sunflower.exists_sunflower`, Erdős–Rado 1960). A family of more than
`k! (p - 1)ᵏ` sets of size `k` contains a sunflower with `p` petals.

**Proof.** Induction on `k`. Take a maximal pairwise-disjoint subfamily `G`. If `|G| ≥ p`, any `p`
of its sets form a sunflower with empty core. Otherwise every set of the family meets the union
`U` of `G`, which has at most `k (p - 1)` points, so some point `x` lies in more than
`(k - 1)! (p - 1)^{k - 1}` of the sets. Removing `x` from them gives a family of `(k - 1)`-sets,
which contains a sunflower by induction; putting `x` back adds it to the core.

## References

* P. Erdős and R. Rado, *Intersection theorems for systems of sets*, J. London Math. Soc. 35
  (1960).
* S. Jukna, *Extremal Combinatorics*, 2nd ed., Springer (2011), §6.1.
-/

open Finset

namespace Sunflower

variable {α : Type*} [DecidableEq α]

/-- `S` is a sunflower: any two distinct members meet in the same core `Y`. -/
def IsSunflower (S : Finset (Finset α)) : Prop :=
  ∃ Y : Finset α, ∀ A ∈ S, ∀ B ∈ S, A ≠ B → A ∩ B = Y

/-- Pairwise disjoint sets form a sunflower with empty core. -/
theorem isSunflower_of_pairwiseDisjoint {S : Finset (Finset α)}
    (h : (S : Set (Finset α)).PairwiseDisjoint id) : IsSunflower S :=
  ⟨∅, fun _ hA _ hB hAB => Finset.disjoint_iff_inter_eq_empty.mp (h hA hB hAB)⟩

/-- Adding a common new point to every member of a sunflower gives a sunflower. -/
theorem IsSunflower.image_insert {S : Finset (Finset α)} (h : IsSunflower S) (x : α) :
    IsSunflower (S.image (insert x)) := by
  obtain ⟨Y, hY⟩ := h
  refine ⟨insert x Y, ?_⟩
  simp only [mem_image]
  rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ hAB
  rw [← insert_inter_distrib, hY A hA B hB fun h => hAB (by rw [h])]

/-- **The sunflower lemma.** A family of more than `k! (p - 1)ᵏ` sets of size `k` contains a
sunflower with `p` petals. -/
theorem exists_sunflower (p : ℕ) : ∀ (k : ℕ) (F : Finset (Finset α)), (∀ A ∈ F, #A = k) →
    k.factorial * (p - 1) ^ k < #F → ∃ S ⊆ F, #S = p ∧ IsSunflower S
  | 0, F, hk, hF => by
    exfalso
    have : F ⊆ {∅} := fun A hA => mem_singleton.mpr (card_eq_zero.mp (hk A hA))
    have := card_le_card this
    simp at hF this
    omega
  | k + 1, F, hk, hF => by
    classical
    -- a maximum pairwise-disjoint subfamily
    set D : Finset (Finset (Finset α)) :=
      F.powerset.filter fun G => (G : Set (Finset α)).PairwiseDisjoint id
    have hD : D.Nonempty := ⟨∅, by simp [D]⟩
    obtain ⟨G, hGD, hGmax⟩ := exists_max_image D card hD
    rw [mem_filter, mem_powerset] at hGD
    by_cases hGp : p ≤ #G
    · obtain ⟨S, hSG, hS⟩ := exists_subset_card_eq hGp
      exact ⟨S, hSG.trans hGD.1, hS, isSunflower_of_pairwiseDisjoint (hGD.2.subset hSG)⟩
    rw [not_le] at hGp
    set U := G.biUnion id
    have hU : #U ≤ (k + 1) * (p - 1) := by
      calc #U ≤ ∑ A ∈ G, #A := card_biUnion_le
        _ = ∑ _A ∈ G, (k + 1) := sum_congr rfl fun A hA => hk A (hGD.1 hA)
        _ = #G * (k + 1) := by rw [sum_const]; rfl
        _ ≤ (p - 1) * (k + 1) := Nat.mul_le_mul_right _ (by omega)
        _ = (k + 1) * (p - 1) := mul_comm _ _
    -- every set meets `U`
    have hmeet : ∀ A ∈ F, ∃ x ∈ U, x ∈ A := by
      intro A hA
      by_contra! h
      have hAG : A ∉ G := by
        intro hAG
        obtain ⟨y, hy⟩ := card_pos.mp (by rw [hk A hA]; omega : 0 < #A)
        exact h y (mem_biUnion.mpr ⟨A, hAG, hy⟩) hy
      have hins : insert A G ∈ D := by
        rw [mem_filter, mem_powerset, coe_insert]
        refine ⟨insert_subset hA hGD.1, hGD.2.insert fun B hB _ => ?_⟩
        rw [Function.id_def, Finset.disjoint_left]
        intro y hyA hyB
        exact h y (mem_biUnion.mpr ⟨B, hB, hyB⟩) hyA
      have := hGmax _ hins
      rw [card_insert_of_notMem hAG] at this
      omega
    -- some point lies in many sets
    obtain ⟨x, hxU, hx⟩ : ∃ x ∈ U, k.factorial * (p - 1) ^ k < #(F.filter (x ∈ ·)) := by
      by_contra! h
      have hcov : F ⊆ U.biUnion fun x => F.filter (x ∈ ·) := by
        intro A hA
        obtain ⟨x, hx, hxA⟩ := hmeet A hA
        exact mem_biUnion.mpr ⟨x, hx, mem_filter.mpr ⟨hA, hxA⟩⟩
      have : #F ≤ (k + 1).factorial * (p - 1) ^ (k + 1) := by
        calc #F ≤ ∑ x ∈ U, #(F.filter (x ∈ ·)) := (card_le_card hcov).trans card_biUnion_le
          _ ≤ ∑ _x ∈ U, k.factorial * (p - 1) ^ k := sum_le_sum h
          _ = #U * (k.factorial * (p - 1) ^ k) := by rw [sum_const]; rfl
          _ ≤ (k + 1) * (p - 1) * (k.factorial * (p - 1) ^ k) := Nat.mul_le_mul_right _ hU
          _ = (k + 1).factorial * (p - 1) ^ (k + 1) := by
            rw [Nat.factorial_succ, pow_succ]; ring
      omega
    -- remove `x`
    set Fx := F.filter (x ∈ ·)
    have hinj : Set.InjOn (fun A : Finset α => A.erase x) Fx := by
      intro A hA B hB hAB
      have hA' := (mem_filter.mp hA).2
      have hB' := (mem_filter.mp hB).2
      simp only at hAB
      rw [← insert_erase hA', ← insert_erase hB', hAB]
    set F' := Fx.image fun A : Finset α => A.erase x
    have hF'card : #F' = #Fx := card_image_of_injOn hinj
    have hk' : ∀ B ∈ F', #B = k := by
      intro B hB
      obtain ⟨A, hA, rfl⟩ := mem_image.mp hB
      have hA' := mem_filter.mp hA
      rw [card_erase_of_mem hA'.2, hk A hA'.1]; rfl
    obtain ⟨S', hS'F, hS'p, hS'sun⟩ := exists_sunflower p k F' hk' (by rw [hF'card]; exact hx)
    have hxS : ∀ B ∈ S', x ∉ B := by
      intro B hB
      obtain ⟨A, -, rfl⟩ := mem_image.mp (hS'F hB)
      exact notMem_erase x A
    refine ⟨S'.image (insert x), ?_, ?_, hS'sun.image_insert x⟩
    · intro A hA
      obtain ⟨B, hB, rfl⟩ := mem_image.mp hA
      obtain ⟨C, hC, rfl⟩ := mem_image.mp (hS'F hB)
      rw [insert_erase (mem_filter.mp hC).2]
      exact (mem_filter.mp hC).1
    · rw [card_image_of_injOn, hS'p]
      intro B hB C hC hBC
      rw [← erase_insert (hxS B hB), ← erase_insert (hxS C hC), hBC]

end Sunflower
