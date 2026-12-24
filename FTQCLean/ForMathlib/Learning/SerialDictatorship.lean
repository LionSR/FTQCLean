/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Image
import Mathlib.Order.Interval.Finset.Nat

/-!
# Serial dictatorship in house allocation

Agents `0, 1, …, n - 1` with strict preferences over a finite set `H` of houses
(`|H| ≥ n`), given by injective utilities `U k : H → ℕ`, choose in turn: agent `k` takes its
favourite house among those not taken by agents `0, …, k - 1`.

* `SerialDictatorship.sd_injective`: no house is assigned twice;
* `SerialDictatorship.sd_max`: each agent gets its favourite among the houses still available;
* `SerialDictatorship.pareto`: the assignment is Pareto efficient: any assignment making no
  agent worse off coincides with it;
* `SerialDictatorship.strategyproof`: no agent can obtain a better house by misreporting its
  preferences.

## References

* A. Abdulkadiroğlu, T. Sönmez, *Random serial dictatorship and the core from random endowments
  in house allocation problems*, Econometrica 66 (1998).
* L.-G. Svensson, *Strategy-proof allocation of indivisible goods*, Soc. Choice Welf. 16 (1999).
-/

namespace SerialDictatorship

open Finset

variable {H : Type*} [Fintype H] [DecidableEq H] [Nonempty H]

/-- A favourite element of `S` for the utility `f` (an arbitrary house if `S = ∅`). -/
noncomputable def pick (S : Finset H) (f : H → ℕ) : H :=
  if h : S.Nonempty then Classical.choose (S.exists_max_image f h) else Classical.arbitrary H

omit [Fintype H] [DecidableEq H] in
theorem pick_spec {S : Finset H} (hS : S.Nonempty) (f : H → ℕ) :
    pick S f ∈ S ∧ ∀ x ∈ S, f x ≤ f (pick S f) := by
  unfold pick
  simp only [hS, ↓reduceDIte]
  exact Classical.choose_spec (S.exists_max_image f hS)

variable (U : ℕ → H → ℕ)

/-- The houses taken by agents `0, …, k - 1`. -/
noncomputable def taken : ℕ → Finset H
  | 0 => ∅
  | k + 1 => insert (pick (univ \ taken k) (U k)) (taken k)

/-- The house of agent `k`. -/
noncomputable def sd (k : ℕ) : H := pick (univ \ taken U k) (U k)

theorem taken_succ (k : ℕ) : taken U (k + 1) = insert (sd U k) (taken U k) := rfl

theorem mem_taken {k : ℕ} {x : H} : x ∈ taken U k ↔ ∃ j < k, sd U j = x := by
  induction k with
  | zero => simp [taken]
  | succ k ih =>
    rw [taken_succ, mem_insert, ih]
    constructor
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨k, by omega, rfl⟩
      · exact ⟨j, by omega, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
      · exact Or.inr ⟨j, h, rfl⟩
      · exact Or.inl rfl

theorem card_taken_le (k : ℕ) : (taken U k).card ≤ k := by
  induction k with
  | zero => simp [taken]
  | succ k ih => rw [taken_succ]; exact (card_insert_le _ _).trans (by omega)

variable {n : ℕ} (hn : n ≤ Fintype.card H)
include hn

theorem avail_nonempty {k : ℕ} (hk : k < n) : (univ \ taken U k).Nonempty := by
  rw [← ne_empty_iff_nonempty, Ne, sdiff_eq_empty_iff_subset]
  intro h
  have := card_le_card h
  rw [card_univ] at this
  have := card_taken_le U k
  omega

/-- Agent `k` gets a house still available at its turn. -/
theorem sd_avail {k : ℕ} (hk : k < n) : sd U k ∉ taken U k :=
  (mem_sdiff.1 (pick_spec (avail_nonempty U hn hk) (U k)).1).2

/-- Agent `k` gets its favourite available house. -/
theorem sd_max {k : ℕ} (hk : k < n) {x : H} (hx : x ∉ taken U k) : U k x ≤ U k (sd U k) :=
  (pick_spec (avail_nonempty U hn hk) (U k)).2 x (mem_sdiff.2 ⟨mem_univ _, hx⟩)

/-- No house is assigned twice. -/
theorem sd_injective {i j : ℕ} (hi : i < n) (hj : j < n) (h : sd U i = sd U j) : i = j := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact sd_avail U hn hj ((mem_taken U).2 ⟨i, hlt, h⟩)
  · exact sd_avail U hn hi ((mem_taken U).2 ⟨j, hlt, h.symm⟩)

/-- **Pareto efficiency.** If an injective assignment `ν` gives every agent a house at least as
good as under serial dictatorship, then it is the serial-dictatorship assignment. -/
theorem pareto (hU : ∀ k, Function.Injective (U k)) (ν : ℕ → H)
    (hν : ∀ i < n, ∀ j < n, ν i = ν j → i = j) (hge : ∀ k < n, U k (sd U k) ≤ U k (ν k)) :
    ∀ k < n, ν k = sd U k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    have hfree : ν k ∉ taken U k := by
      rw [mem_taken]
      rintro ⟨j, hj, hjk⟩
      rw [← ih j hj (by omega)] at hjk
      exact absurd (hν j (by omega) k hk hjk) (by omega)
    exact hU k (le_antisymm (sd_max U hn hk hfree) (hge k hk))

omit hn in
theorem taken_update {i : ℕ} (v : H → ℕ) : ∀ k ≤ i, taken (Function.update U i v) k = taken U k
  | 0, _ => rfl
  | k + 1, hk => by
    rw [taken_succ, taken_succ, sd, sd, taken_update v k (by omega),
      Function.update_of_ne (by omega)]

/-- **Strategy-proofness.** If agent `i` reports the utility `v` instead of `U i`, the house it
receives is no better for it (according to its true utility `U i`). -/
theorem strategyproof {i : ℕ} (hi : i < n) (v : H → ℕ) :
    U i (sd (Function.update U i v) i) ≤ U i (sd U i) := by
  apply sd_max U hn hi
  rw [← taken_update U v i le_rfl]
  exact sd_avail _ hn hi

end SerialDictatorship
