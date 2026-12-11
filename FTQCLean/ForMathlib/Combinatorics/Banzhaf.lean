/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Powerset

/-!
# The Banzhaf power index of simple games

A *simple game* on a finite set of players `N` is a predicate `win` on coalitions. A **swing**
for player `i` is a coalition `S ∌ i` which loses but wins once `i` joins. The (raw) Banzhaf
index of `i` is the number of its swings.

* `Banzhaf.card_swings_eq`: in a monotone game, the swing count of `i` is the number of
  coalitions `S ∌ i` winning with `i` minus the number winning without `i`.
* `Banzhaf.swings_eq_empty_iff`: a player has no swing iff it is a dummy.
* `Banzhaf.card_swings_le_of_desirable`: if `i` is at least as desirable as `j` (whenever
  `j` turns a coalition into a winning one, so does `i`), then `j` has at most as many swings
  as `i` (Isbell's desirability ordering is respected by the Banzhaf index).
* `Banzhaf.card_swings_le_of_weight_le`: in a weighted voting game, a heavier player has at
  least the Banzhaf power of a lighter one; `card_swings_eq_of_weight_eq`: equal weights give
  equal power.
* `Banzhaf.sum_card_swings`: the total number of swings equals the number of pairs `(S, i)`
  with `S` winning and `i ∈ S` critical for `S`.
* `Banzhaf.card_swings_dictator`: in a dictatorship the dictator has `2 ^ (n - 1)` swings and
  every other player has none.

## References

* J. F. Banzhaf, *Weighted voting doesn't work: a mathematical analysis*, Rutgers Law Rev. 19
  (1965).
* J. R. Isbell, *A class of simple games*, Duke Math. J. 25 (1958).
-/

namespace Banzhaf

open Finset

variable {N : Type*} [Fintype N] [DecidableEq N] (win : Finset N → Prop) [DecidablePred win]

/-- The swings of player `i`: losing coalitions not containing `i` that win once `i` joins. -/
def swings (i : N) : Finset (Finset N) :=
  univ.filter fun S => i ∉ S ∧ win (insert i S) ∧ ¬ win S

theorem mem_swings {i : N} {S : Finset N} :
    S ∈ swings win i ↔ i ∉ S ∧ win (insert i S) ∧ ¬ win S := by
  simp [swings]

/-- A game is monotone if supersets of winning coalitions win. -/
def Monotone : Prop := ∀ S T : Finset N, S ⊆ T → win S → win T

/-- In a monotone game, the swing count is the difference of two winning counts. -/
theorem card_swings_eq (hm : Monotone win) (i : N) :
    (swings win i).card + (univ.filter fun S : Finset N => i ∉ S ∧ win S).card =
      (univ.filter fun S : Finset N => i ∉ S ∧ win (insert i S)).card := by
  rw [← card_union_of_disjoint]
  · congr 1
    ext S
    simp only [swings, mem_union, mem_filter, mem_univ, true_and]
    constructor
    · rintro (⟨h1, h2, -⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, h2⟩
      · exact ⟨h1, hm _ _ (subset_insert _ _) h2⟩
    · rintro ⟨h1, h2⟩
      by_cases h : win S
      · exact Or.inr ⟨h1, h⟩
      · exact Or.inl ⟨h1, h2, h⟩
  · rw [disjoint_left]
    intro S hS hS'
    simp only [swings, mem_filter, mem_univ, true_and] at hS hS'
    exact hS.2.2 hS'.2

/-- Player `i` is a dummy if adding `i` never changes the outcome. -/
def Dummy (i : N) : Prop := ∀ S : Finset N, i ∉ S → (win (insert i S) ↔ win S)

/-- In a monotone game a player has no swings iff it is a dummy. -/
theorem swings_eq_empty_iff (hm : Monotone win) (i : N) :
    swings win i = ∅ ↔ Dummy win i := by
  constructor
  · intro h S hS
    refine ⟨fun hw => ?_, hm _ _ (subset_insert _ _)⟩
    by_contra hn
    have : S ∈ swings win i := (mem_swings win).2 ⟨hS, hw, hn⟩
    rw [h] at this
    exact absurd this (notMem_empty _)
  · intro h
    ext S
    simp only [mem_swings, notMem_empty, iff_false, not_and, not_not]
    intro hS hw
    exact (h S hS).1 hw

/-- `i` is at least as desirable as `j`: whenever `j` turns a coalition avoiding both into a
winning one, so does `i`. -/
def Desirable (i j : N) : Prop :=
  ∀ S : Finset N, i ∉ S → j ∉ S → win (insert j S) → win (insert i S)

/-- The exchange map sending a swing of `j` to a swing of `i`. -/
def exch (i j : N) (S : Finset N) : Finset N := if i ∈ S then insert j (S.erase i) else S

theorem exch_mem_swings {i j : N} (hd : Desirable win i j) {S : Finset N}
    (hS : S ∈ swings win j) : exch i j S ∈ swings win i := by
  rw [mem_swings] at hS ⊢
  obtain ⟨hjS, hw, hl⟩ := hS
  unfold exch
  split_ifs with hiS
  · have hij : i ≠ j := fun h => hjS (h ▸ hiS)
    set R := S.erase i with hR
    have hSR : S = insert i R := (insert_erase hiS).symm
    have hiR : i ∉ R := notMem_erase i S
    have hjR : j ∉ R := fun h => hjS (mem_of_mem_erase h)
    rw [hSR] at hw hl
    refine ⟨?_, ?_, fun h => hl (hd R hiR hjR h)⟩
    · rw [mem_insert, not_or]; exact ⟨hij, hiR⟩
    · rwa [insert_comm]
  · exact ⟨hiS, hd S hiS hjS hw, hl⟩

omit [Fintype N] in
theorem exch_injOn {i j : N} {S T : Finset N} (hS : j ∉ S) (hT : j ∉ T)
    (h : exch i j S = exch i j T) : S = T := by
  unfold exch at h
  split_ifs at h with h1 h2 h2
  · rw [← insert_erase h1, ← insert_erase h2]
    congr 1
    have := congrArg (fun U => U.erase j) h
    rwa [erase_insert (fun hm => hS (mem_of_mem_erase hm)),
      erase_insert (fun hm => hT (mem_of_mem_erase hm))] at this
  · exact absurd (h ▸ mem_insert_self j _) hT
  · exact absurd (h.symm ▸ mem_insert_self j _) hS
  · exact h

/-- **Desirability respects Banzhaf power.** If `i` is at least as desirable as `j`, then `j`
has at most as many swings as `i`. -/
theorem card_swings_le_of_desirable {i j : N} (hd : Desirable win i j) :
    (swings win j).card ≤ (swings win i).card :=
  card_le_card_of_injOn (exch i j) (fun _ hS => exch_mem_swings win hd hS)
    (fun _ hS _ hT h => exch_injOn ((mem_swings win).1 hS).1 ((mem_swings win).1 hT).1 h)

section Weighted

variable (w : N → ℕ) (q : ℕ)

/-- The weighted voting game `[q; w]`: a coalition wins iff its total weight reaches `q`. -/
abbrev wvg (S : Finset N) : Prop := q ≤ ∑ k ∈ S, w k

omit [Fintype N] [DecidableEq N] in
theorem wvg_monotone : Monotone (wvg w q) := fun _ _ hST h =>
  le_trans h (sum_le_sum_of_subset hST)

omit [Fintype N] in
theorem desirable_of_weight_le {i j : N} (hw : w j ≤ w i) : Desirable (wvg w q) i j := by
  intro S hi hj h
  change q ≤ _ at h ⊢
  rw [sum_insert hj] at h
  rw [sum_insert hi]
  omega

/-- In a weighted voting game a heavier player has at least as many swings. -/
theorem card_swings_le_of_weight_le {i j : N} (hw : w j ≤ w i) :
    (swings (wvg w q) j).card ≤ (swings (wvg w q) i).card :=
  card_swings_le_of_desirable _ (desirable_of_weight_le w q hw)

/-- Players of equal weight have equal Banzhaf power. -/
theorem card_swings_eq_of_weight_eq {i j : N} (hw : w j = w i) :
    (swings (wvg w q) j).card = (swings (wvg w q) i).card :=
  le_antisymm (card_swings_le_of_weight_le w q hw.le)
    (card_swings_le_of_weight_le w q hw.ge)

/-- A player of weight zero is a dummy, and so has no swings. -/
theorem swings_eq_empty_of_weight_zero {i : N} (hw : w i = 0) :
    swings (wvg w q) i = ∅ := by
  rw [swings_eq_empty_iff _ (wvg_monotone w q)]
  intro S hS
  change q ≤ _ ↔ q ≤ _
  rw [sum_insert hS, hw, zero_add]

end Weighted

/-- The critical members of `T`: players whose removal makes the winning coalition `T` lose. -/
def critical (T : Finset N) : Finset N := T.filter fun i => ¬ win (T.erase i)

/-- **Double counting swings.** The total number of swings equals the number of critical
memberships in winning coalitions. -/
theorem sum_card_swings :
    ∑ i, (swings win i).card = ∑ T ∈ univ.filter win, (critical win T).card := by
  have h1 : ∀ i, (swings win i).card =
      (univ.filter fun T : Finset N => win T ∧ i ∈ T ∧ ¬ win (T.erase i)).card := by
    intro i
    refine card_bij (fun S _ => insert i S) ?_ ?_ ?_
    · intro S hS
      rw [mem_swings] at hS
      rw [mem_filter, erase_insert hS.1]
      exact ⟨mem_univ _, hS.2.1, mem_insert_self _ _, hS.2.2⟩
    · intro S hS T hT h
      have := congrArg (fun U => U.erase i) h
      rwa [erase_insert ((mem_swings win).1 hS).1, erase_insert ((mem_swings win).1 hT).1]
        at this
    · intro T hT
      simp only [mem_filter, mem_univ, true_and] at hT
      refine ⟨T.erase i, ?_, insert_erase hT.2.1⟩
      rw [mem_swings, insert_erase hT.2.1]
      exact ⟨notMem_erase i T, hT.1, hT.2.2⟩
  simp_rw [h1, card_filter]
  rw [sum_comm, sum_filter]
  refine sum_congr rfl fun T _ => ?_
  rw [← card_filter]
  split_ifs with hT
  · congr 1
    ext x
    simp [critical, hT]
  · simp [hT]

/-- **Dictatorship.** If `d` wins exactly the coalitions containing it, then `d` has
`2 ^ (n - 1)` swings and every other player has none. -/
theorem card_swings_dictator {d : N} (hd : ∀ S, win S ↔ d ∈ S) :
    (swings win d).card = 2 ^ (Fintype.card N - 1) ∧ ∀ i ≠ d, swings win i = ∅ := by
  constructor
  · have : swings win d = (univ.erase d).powerset := by
      ext S
      simp only [mem_swings, hd, mem_powerset]
      constructor
      · rintro ⟨h, -, -⟩ x hx
        exact mem_erase.2 ⟨fun e => h (e ▸ hx), mem_univ _⟩
      · intro h
        have hdS : d ∉ S := fun hS => notMem_erase d univ (h hS)
        exact ⟨hdS, mem_insert_self _ _, hdS⟩
    rw [this, card_powerset, card_erase_of_mem (mem_univ _), card_univ]
  · intro i hi
    ext S
    simp only [mem_swings, hd, mem_insert, hi.symm, false_or, notMem_empty, iff_false]
    exact fun ⟨_, h1, h2⟩ => h2 h1

end Banzhaf
