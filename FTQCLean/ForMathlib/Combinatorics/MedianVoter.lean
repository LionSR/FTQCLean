/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Max
import Mathlib.Order.Basic
import Mathlib.Basic.Real.Basic

/-!
# Black's median voter theorem

Alternatives form a linearly ordered set `A` (positions on a line). Each of an odd number
`2m + 1` of voters has utilities `u i : A → ℝ` that are **single-peaked** at `p i`: increasing
up to the peak and decreasing after it.

`MedianVoter.median_condorcet` (Black 1948): **the median peak is a Condorcet winner** — it
beats every other alternative by a strict majority of the voters. If `x` lies left of the median
peak `c`, every voter whose peak is `≥ c` (at least `m + 1` of them) prefers `c`; symmetrically
on the right.

`MedianVoter.exists_median`: a median peak exists — at least `m + 1` peaks on each side.

`MedianVoter.condorcet_unique`: a Condorcet winner is unique.

## References

* D. Black, *On the rationale of group decision-making*, J. Polit. Econ. 56 (1948).
-/

open Finset

namespace MedianVoter

variable {A N : Type*} [LinearOrder A] [Fintype N]

/-- Single-peaked utilities with peak `p`. -/
def SinglePeaked (u : A → ℝ) (p : A) : Prop :=
  (∀ x y, x < y → y ≤ p → u x < u y) ∧ ∀ x y, p ≤ x → x < y → u y < u x

/-- `c` is a Condorcet winner: against every other alternative it is preferred by a strict
majority. -/
def Condorcet (u : N → A → ℝ) (c : A) : Prop :=
  ∀ x, x ≠ c → Fintype.card N < 2 * #(univ.filter fun i => u i x < u i c)

/-- A median of the peaks: at least `m + 1` of the `2m + 1` peaks on each side. -/
def IsMedian (p : N → A) (m : ℕ) (c : A) : Prop :=
  m + 1 ≤ #(univ.filter fun i => p i ≤ c) ∧ m + 1 ≤ #(univ.filter fun i => c ≤ p i)

/-- **Black's median voter theorem.** -/
theorem median_condorcet {u : N → A → ℝ} {p : N → A} {m : ℕ} (hN : Fintype.card N = 2 * m + 1)
    (hsp : ∀ i, SinglePeaked (u i) (p i)) {c : A} (hc : IsMedian p m c) : Condorcet u c := by
  intro x hx
  rw [hN]
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · -- voters with peak right of `c` prefer `c`
    have hsub : (univ.filter fun i => c ≤ p i) ⊆ univ.filter fun i => u i x < u i c := by
      intro i hi
      exact mem_filter.2 ⟨mem_univ _, (hsp i).1 x c hlt (mem_filter.1 hi).2⟩
    have := card_le_card hsub
    have := hc.2
    omega
  · have hsub : (univ.filter fun i => p i ≤ c) ⊆ univ.filter fun i => u i x < u i c := by
      intro i hi
      exact mem_filter.2 ⟨mem_univ _, (hsp i).2 c x (mem_filter.1 hi).2 hgt⟩
    have := card_le_card hsub
    have := hc.1
    omega

/-- **A median peak exists.** -/
theorem exists_median {p : N → A} {m : ℕ} (hN : Fintype.card N = 2 * m + 1) :
    ∃ c, IsMedian p m c := by
  classical
  have hNne : (univ : Finset N).Nonempty := by
    rw [univ_nonempty_iff, ← Fintype.card_pos_iff]; omega
  set T := univ.image p
  have hT : T.Nonempty := hNne.image p
  set S := T.filter fun c => m + 1 ≤ #(univ.filter fun i => p i ≤ c)
  have hS : S.Nonempty := by
    refine ⟨T.max' hT, mem_filter.2 ⟨max'_mem _ _, ?_⟩⟩
    have : (univ.filter fun i => p i ≤ T.max' hT) = univ := by
      ext i; simp only [mem_filter, mem_univ, true_and, iff_true]
      exact le_max' _ _ (mem_image_of_mem p (mem_univ i))
    rw [this, card_univ]; omega
  set c := S.min' hS
  have hcS : c ∈ S := min'_mem _ _
  refine ⟨c, (mem_filter.1 hcS).2, ?_⟩
  -- fewer than `m + 1` peaks lie strictly left of `c`
  have hleft : #(univ.filter fun i => p i < c) ≤ m := by
    by_contra hcon
    have hL : (T.filter (· < c)).Nonempty := by
      obtain ⟨i, hi⟩ : (univ.filter fun i => p i < c).Nonempty := by
        rw [← card_pos]; omega
      exact ⟨p i, mem_filter.2 ⟨mem_image_of_mem p (mem_univ i), (mem_filter.1 hi).2⟩⟩
    set c' := (T.filter (· < c)).max' hL
    have hc'mem := mem_filter.1 (max'_mem _ hL)
    have hsub : (univ.filter fun i => p i < c) ⊆ univ.filter fun i => p i ≤ c' := by
      intro i hi
      refine mem_filter.2 ⟨mem_univ _, le_max' _ _ (mem_filter.2
        ⟨mem_image_of_mem p (mem_univ i), (mem_filter.1 hi).2⟩)⟩
    have hc'S : c' ∈ S := mem_filter.2 ⟨hc'mem.1, by have := card_le_card hsub; omega⟩
    exact absurd (min'_le _ _ hc'S) (not_le.mpr hc'mem.2)
  have := card_filter_add_card_filter_not (s := (univ : Finset N)) (fun i => p i < c)
  rw [card_univ, hN] at this
  have heq : (univ.filter fun i => ¬ p i < c) = univ.filter fun i => c ≤ p i := by
    ext i; simp
  rw [heq] at this
  omega

/-- A Condorcet winner is unique. -/
theorem condorcet_unique {u : N → A → ℝ} {c d : A} (hc : Condorcet u c) (hd : Condorcet u d) :
    c = d := by
  classical
  by_contra hcd
  have h1 := hc d (Ne.symm hcd)
  have h2 := hd c hcd
  have hdisj : Disjoint (univ.filter fun i => u i d < u i c)
      (univ.filter fun i => u i c < u i d) :=
    disjoint_filter.2 fun i _ h h' => lt_asymm h h'
  have := card_union_of_disjoint hdisj
  have := card_le_univ ((univ.filter fun i => u i d < u i c) ∪
    (univ.filter fun i => u i c < u i d))
  omega

end MedianVoter
