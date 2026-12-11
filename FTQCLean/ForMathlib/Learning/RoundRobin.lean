/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Basic.Real.Basic

/-!
# Round-robin allocation is envy-free up to one good

Agents `0, …, n-1` with additive nonnegative valuations `v i : I → ℝ` take turns in the order
`0, 1, …, n-1, 0, 1, …`, each choosing a most valuable remaining item. The resulting allocation is
**EF1**: for all agents `i, j`, removing at most one item from `j`'s bundle makes `i` not envy it.

The proof uses only the greedy property of the picking sequence `p : ℕ → I`: the picker at time
`a` weakly prefers `p a` to every later pick `p b`. Agent `i`'s bundle consists of the times
`t ≡ i (mod n)`. Shifting the times of `j`'s bundle (minus its first pick at time `j`) back by
`d ∈ [1, n)` lands injectively in `i`'s bundle at earlier times, and each such earlier pick of `i`
is at least as good for `i` as the corresponding pick of `j` (`RoundRobin.ef1_times`).

* `RoundRobin.exists_greedy`: the round-robin picking sequence exists (by recursion on the
  remaining items).
* `RoundRobin.round_robin_ef1`: an EF1 allocation for any number of agents with nonnegative
  additive valuations.
-/

namespace RoundRobin

open Finset

variable {I : Type*} (n : ℕ) (v : ℕ → I → ℝ)

/-- The greedy property of a picking sequence on times `< T`. -/
def Greedy (p : ℕ → I) (T : ℕ) : Prop :=
  ∀ a b, a < b → b < T → v (a % n) (p b) ≤ v (a % n) (p a)

/-- The times at which agent `i` picks. -/
def B (T i : ℕ) : Finset ℕ := (range T).filter fun t => t % n = i

omit v in
lemma mem_B {T i t : ℕ} : t ∈ B n T i ↔ t < T ∧ t % n = i := by simp [B]

/-- **EF1 on picking times.** Agent `i` values its own picks at least as much as `j`'s picks
other than `j`'s first one. -/
theorem ef1_times (hv : ∀ i x, 0 ≤ v i x) {p : ℕ → I} {T : ℕ} (hg : Greedy n v p T) {i j : ℕ}
    (hi : i < n) :
    ∑ t ∈ (B n T j).erase j, v i (p t) ≤ ∑ t ∈ B n T i, v i (p t) := by
  set d := if i < j then j - i else n + j - i with hd
  have hd0 : 0 < d := by rw [hd]; split_ifs <;> omega
  have key : ∀ t ∈ (B n T j).erase j, d ≤ t ∧ t - d ∈ B n T i := by
    intro t ht
    rw [mem_erase, mem_B] at ht
    obtain ⟨htj, htT, htm⟩ := ht
    have hdiv := Nat.div_add_mod t n
    rw [htm] at hdiv
    rw [mem_B]
    by_cases hlt : i < j
    · have hd' : d = j - i := by simp [hd, hlt]
      refine ⟨by omega, by omega, ?_⟩
      rw [show t - d = n * (t / n) + i by omega, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
    · have hd' : d = n + j - i := by simp [hd, hlt]
      obtain ⟨q, hq⟩ : ∃ q, t / n = q + 1 := by
        rcases Nat.eq_zero_or_pos (t / n) with h | h
        · rw [h] at hdiv; omega
        · exact ⟨t / n - 1, by omega⟩
      rw [hq, Nat.mul_succ] at hdiv
      refine ⟨by omega, by omega, ?_⟩
      rw [show t - d = n * q + i by omega, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
  calc ∑ t ∈ (B n T j).erase j, v i (p t)
      ≤ ∑ t ∈ (B n T j).erase j, v i (p (t - d)) := by
        refine sum_le_sum fun t ht => ?_
        obtain ⟨hdt, hmem⟩ := key t ht
        rw [mem_B] at hmem
        have htT : t < T := ((mem_B n).mp (mem_of_mem_erase ht)).1
        have := hg (t - d) t (by omega) htT
        rwa [hmem.2] at this
    _ = ∑ s ∈ ((B n T j).erase j).image (fun t : ℕ => t - d), v i (p s) := by
        rw [sum_image]
        intro a ha b hb h
        have := (key a ha).1
        have := (key b hb).1
        simp only at h
        omega
    _ ≤ ∑ s ∈ B n T i, v i (p s) :=
        sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr fun t ht => (key t ht).2)
          fun _ _ _ => hv _ _

/-- **The round-robin picking sequence exists**: starting at turn `s`, the items of `S` can be
picked one by one, each time a most valuable remaining one for the agent on turn. -/
theorem exists_greedy [Nonempty I] :
    ∀ (k : ℕ) (S : Finset I) (s : ℕ), S.card = k → ∃ p : ℕ → I, (∀ t < k, p t ∈ S) ∧
      (∀ a b, a < k → b < k → p a = p b → a = b) ∧
      ∀ a b, a < b → b < k → v ((s + a) % n) (p b) ≤ v ((s + a) % n) (p a) := by
  classical
  intro k
  induction k with
  | zero =>
    intro S s _
    exact ⟨fun _ => Classical.arbitrary I, by omega, by omega, by omega⟩
  | succ k ih =>
    intro S s hS
    have hne : S.Nonempty := card_pos.mp (by omega)
    obtain ⟨x, hxS, hx⟩ := exists_max_image S (v (s % n)) hne
    obtain ⟨p', hmem, hinj, hg⟩ := ih (S.erase x) (s + 1) (by rw [card_erase_of_mem hxS]; omega)
    have hmem' : ∀ t < k, p' t ∈ S ∧ p' t ≠ x := fun t ht => by
      have := hmem t ht
      rw [mem_erase] at this
      exact ⟨this.2, this.1⟩
    refine ⟨fun t => if t = 0 then x else p' (t - 1), fun t ht => ?_, fun a b ha hb h => ?_,
      fun a b hab hb => ?_⟩
    · beta_reduce
      split_ifs
      · exact hxS
      · exact (hmem' _ (by omega)).1
    · simp only at h
      split_ifs at h with h1 h2 h2
      · omega
      · exact absurd h.symm (hmem' _ (by omega)).2
      · exact absurd h (hmem' _ (by omega)).2
      · have := hinj _ _ (by omega) (by omega) h
        omega
    · have hb0 : b ≠ 0 := by omega
      simp only [hb0, ↓reduceIte]
      split_ifs with ha
      · subst ha
        simpa using hx _ (hmem' _ (by omega)).1
      · have := hg (a - 1) (b - 1) (by omega) (by omega)
        rwa [show s + 1 + (a - 1) = s + a by omega] at this

/-- **Round-robin is EF1.** For `n ≥ 1` agents with nonnegative additive valuations, there is
an allocation of all items into bundles `A 0, …, A (n-1)` in which, for all agents `i, j`, some
set `X` of at most one item of `A j` satisfies `v i (A j \ X) ≤ v i (A i)`. -/
theorem round_robin_ef1 [Finite I] [DecidableEq I] (hn : 0 < n) (hv : ∀ i x, 0 ≤ v i x) :
    ∃ A : ℕ → Finset I, (∀ i < n, ∀ j < n, i ≠ j → Disjoint (A i) (A j)) ∧
      (∀ x, ∃ i < n, x ∈ A i) ∧
      ∀ i < n, ∀ j < n, ∃ X ⊆ A j, X.card ≤ 1 ∧
        ∑ y ∈ A j \ X, v i y ≤ ∑ y ∈ A i, v i y := by
  have := Fintype.ofFinite I
  rcases isEmpty_or_nonempty I with hI | hI
  · exact ⟨fun _ => ∅, fun _ _ _ _ _ => disjoint_empty_left _, fun x => isEmptyElim x,
      fun _ _ _ _ => ⟨∅, subset_rfl, by simp, by simp⟩⟩
  set T := Fintype.card I
  obtain ⟨p, -, hinj, hg⟩ := exists_greedy n v T univ 0 (card_univ)
  simp only [zero_add] at hg
  have hinjOn : ∀ (s : Finset ℕ), (∀ t ∈ s, t < T) → Set.InjOn p s := fun s hs a ha b hb h =>
    hinj a b (hs a ha) (hs b hb) h
  have hBT : ∀ i, ∀ t ∈ B n T i, t < T := fun i t ht => ((mem_B n).mp ht).1
  refine ⟨fun i => (B n T i).image p, ?_, ?_, ?_⟩
  · intro i _ j _ hij
    rw [disjoint_left]
    intro y hyi hyj
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hyi
    obtain ⟨b, hb, hab⟩ := mem_image.mp hyj
    rw [mem_B] at ha hb
    have := hinj b a hb.1 ha.1 hab
    subst this
    exact hij (ha.2.symm.trans hb.2)
  · intro x
    obtain ⟨a, ha, hx⟩ := surj_on_of_inj_on_of_card_le (s := range T) (t := univ)
      (fun a _ => p a) (fun _ _ => mem_univ _)
      (fun a b ha hb h => hinj a b (mem_range.mp ha) (mem_range.mp hb) h) (by simp [T]) x
      (mem_univ x)
    exact ⟨a % n, Nat.mod_lt _ hn, mem_image.mpr ⟨a, (mem_B n).mpr ⟨mem_range.mp ha, rfl⟩,
      hx.symm⟩⟩
  · intro i hi j hj
    by_cases hij : i = j
    · subst hij
      exact ⟨∅, empty_subset _, by simp, by simp⟩
    refine ⟨((B n T j).image p).filter (· = p j), filter_subset _ _, ?_, ?_⟩
    · exact card_le_one.mpr fun a ha b hb => ((mem_filter.mp ha).2).trans (mem_filter.mp hb).2.symm
    have hsub : (B n T j).image p \ ((B n T j).image p).filter (· = p j) ⊆
        ((B n T j).erase j).image p := by
      intro y hy
      rw [mem_sdiff, mem_filter] at hy
      obtain ⟨hy1, hy2⟩ := hy
      obtain ⟨t, ht, hty⟩ := mem_image.mp hy1
      refine mem_image.mpr ⟨t, mem_erase.mpr ⟨fun h => hy2 ⟨hy1, ?_⟩, ht⟩, hty⟩
      rw [← hty, h]
    calc ∑ y ∈ (B n T j).image p \ ((B n T j).image p).filter (· = p j), v i y
        ≤ ∑ y ∈ ((B n T j).erase j).image p, v i y :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hv _ _
      _ = ∑ t ∈ (B n T j).erase j, v i (p t) :=
          sum_image (hinjOn _ fun t ht => hBT j t (mem_of_mem_erase ht))
      _ ≤ ∑ t ∈ B n T i, v i (p t) := ef1_times n v hv hg hi
      _ = ∑ y ∈ (B n T i).image p, v i y := (sum_image (hinjOn _ (hBT i))).symm

end RoundRobin
