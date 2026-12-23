/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Logic.Function.Iterate
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Nakamura's theorem: the core of a simple game

A **simple game** on voters `N` is a family of *winning* coalitions `W : Finset N → Prop`.
Voters rank the alternatives `A` strictly (`u i : A → ℚ` injective). Alternative `y`
**dominates** `x` if some winning coalition unanimously prefers `y` to `x`; the **core** is the
set of undominated alternatives.

The **Nakamura number** of `W` is the least number of winning coalitions with empty
intersection. Nakamura's theorem: *the core is nonempty for every profile iff `|A|` is less than
the Nakamura number*.

* `Nakamura.core_nonempty`: if every family of at most `|A|` winning coalitions has a common
  member, every profile has a nonempty core. Otherwise following dominations from any
  alternative closes a cycle of length `≤ |A|`, and a voter common to the coalitions along the
  cycle would have cyclic preferences.
* `Nakamura.exists_empty_core`: conversely, if some `m ≤ |A|` winning coalitions
  `S₀, …, S_{m-1}` have empty intersection, there is a profile with empty core: on `m` of the
  alternatives arranged in a cycle, each voter `i` ranks them cyclically starting below an index
  `j(i)` with `i ∉ S_{j(i)}`, so that `S_j` unanimously prefers `x_{j+1}` to `x_j`.

## References

* K. Nakamura, *The vetoers in a simple game with ordinal preferences*, Int. J. Game Theory 8
  (1979).
-/

namespace Nakamura

variable {A N : Type*}

/-- `y` dominates `x`: some winning coalition unanimously prefers `y`. -/
def Dominates (W : Finset N → Prop) (u : N → A → ℚ) (y x : A) : Prop :=
  ∃ S, W S ∧ ∀ i ∈ S, u i x < u i y

/-- The core: undominated alternatives. -/
def Core (W : Finset N → Prop) (u : N → A → ℚ) : Set A := {x | ∀ y, ¬ Dominates W u y x}

/-- Every family of at most `k` winning coalitions has a common member (`k <` Nakamura
number). -/
def Below (W : Finset N → Prop) (k : ℕ) : Prop :=
  ∀ m ≤ k, ∀ S : Fin m → Finset N, (∀ j, W (S j)) → ∃ i, ∀ j, i ∈ S j

/-- A self-map of a finite type has a periodic point of period at most the cardinality. -/
lemma exists_short_cycle [Fintype A] (f : A → A) (x : A) :
    ∃ c, ∃ k, 0 < k ∧ k ≤ Fintype.card A ∧ f^[k] c = c := by
  obtain ⟨a, b, hab, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun j : Fin (Fintype.card A + 1) => f^[j] x) (by simp)
  have key : ∀ m n : ℕ, m < n → n ≤ Fintype.card A → f^[m] x = f^[n] x →
      ∃ c, ∃ k, 0 < k ∧ k ≤ Fintype.card A ∧ f^[k] c = c := by
    intro m n hmn hn he
    refine ⟨f^[m] x, n - m, by omega, by omega, ?_⟩
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hmn.le, he]
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h | h
  · exact key _ _ h (Nat.lt_succ_iff.mp b.isLt) he
  · exact key _ _ h (Nat.lt_succ_iff.mp a.isLt) he.symm

/-- **Nakamura, existence.** Below the Nakamura number every profile has a nonempty core. -/
theorem core_nonempty [Fintype A] [Nonempty A] {W : Finset N → Prop}
    (hW : Below W (Fintype.card A)) (u : N → A → ℚ) : (Core W u).Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty, Set.eq_empty_iff_forall_notMem] at hempty
  -- every alternative is dominated
  have hdom : ∀ x, ∃ y, Dominates W u y x := by
    intro x
    by_contra h
    push Not at h
    exact hempty x h
  choose f S hSW hS using hdom
  obtain ⟨c, k, hk, hkA, hc⟩ := exists_short_cycle f (Classical.arbitrary A)
  obtain ⟨i, hi⟩ := hW k hkA (fun j => S (f^[j] c)) fun j => hSW _
  -- voter `i` strictly prefers each step of the cycle
  have hchain : ∀ j, 1 ≤ j → j ≤ k → u i c < u i (f^[j] c) := by
    intro j hj1 hjk
    induction j with
    | zero => omega
    | succ j ih =>
      have hstep : u i (f^[j] c) < u i (f^[j + 1] c) := by
        rw [Function.iterate_succ_apply']
        exact hS _ i (hi ⟨j, by omega⟩)
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · simpa using hstep
      · exact (ih hj (by omega)).trans hstep
  have := hchain k hk le_rfl
  rw [hc] at this
  exact lt_irrefl _ this

open Classical in
/-- The cyclic profile: voter `i` ranks the `m = n + 1` alternatives `e k` cyclically, with
`e (J i)` on top and `e (J i + 1)` at the bottom; other alternatives are below all of them. -/
noncomputable def cyc {n : ℕ} (e : Fin (n + 1) ↪ A) (J : N → Fin (n + 1)) (i : N) (x : A) : ℚ :=
  if h : ∃ k, e k = x then ((h.choose - J i - 1 : Fin (n + 1)).val : ℚ) else -1

lemma cyc_apply {n : ℕ} (e : Fin (n + 1) ↪ A) (J : N → Fin (n + 1)) (i : N) (k : Fin (n + 1)) :
    cyc e J i (e k) = ((k - J i - 1 : Fin (n + 1)).val : ℚ) := by
  rw [cyc]
  split_ifs with h
  · rw [e.injective h.choose_spec]
  · exact absurd ⟨k, rfl⟩ h

/-- **Nakamura, converse.** If `n + 1 ≤ |A|` winning coalitions have no common member, some
profile has an empty core. -/
theorem exists_empty_core [Fintype A] {W : Finset N → Prop} (n : ℕ)
    (hn : n + 1 ≤ Fintype.card A) (S : Fin (n + 1) → Finset N) (hW : ∀ j, W (S j))
    (hS : ∀ i, ∃ j, i ∉ S j) : ∃ u : N → A → ℚ, Core W u = ∅ := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin (n + 1)) (β := A)
    (by simpa using hn)
  choose J hJ using hS
  refine ⟨cyc e J, Set.eq_empty_iff_forall_notMem.mpr fun x hx => ?_⟩
  by_cases hxe : ∃ k, e k = x
  · obtain ⟨k, rfl⟩ := hxe
    refine hx (e (k + 1)) ⟨S k, hW k, fun i hi => ?_⟩
    rw [cyc_apply, cyc_apply, show k + 1 - J i - 1 = k - J i by abel]
    have hne : k - J i ≠ 0 := sub_ne_zero.mpr fun h => hJ i (h ▸ hi)
    rw [Fin.coe_sub_one]
    simp only [hne, ↓reduceIte]
    have : 0 < (k - J i).val := Nat.pos_of_ne_zero fun h => hne (Fin.ext h)
    exact_mod_cast Nat.sub_lt this one_pos
  · refine hx (e 0) ⟨S 0, hW 0, fun i _ => ?_⟩
    rw [cyc_apply, cyc]
    split_ifs
    have : (0 : ℚ) ≤ ((0 - J i - 1 : Fin (n + 1)).val : ℚ) := Nat.cast_nonneg _
    linarith

end Nakamura
