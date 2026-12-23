/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.Tournament
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Fin

/-!
# Landau's theorem on score sequences

A tournament on `Fin n` is given by a *winner* function `w` assigning to each pair `i < j` one of
its two members (`Landau.IsWinner`). The *score* of `i` is the number of pairs it wins.

**Theorem** (`Landau.exists_tournament_iff`; Landau 1953). A sequence `s : Fin n → ℕ` is the
score sequence of a tournament if and only if `∑ s = C(n, 2)` and every set `W` of players
satisfies `C(|W|, 2) ≤ ∑_{i ∈ W} s i`. For nondecreasing `s` it suffices to check the initial
segments `W = {0, …, k - 1}` (`Landau.exists_tournament_of_monotone`), Landau's original form.

**Proof.** Necessity: the `C(|W|, 2)` pairs inside `W` are won by members of `W`. Sufficiency: make
`s i` copies of each player `i`; a tournament with scores `s` is an assignment of the pairs to
distinct copies of one of their members, that is a matching of all pairs into copies. Hall's
condition holds: the pairs in a family `P` lie inside the set `W` of their members, so
`|P| ≤ C(|W|, 2) ≤ ∑_{i ∈ W} s i`, the number of copies available to `P`. As there are exactly
`C(n, 2)` copies, the matching uses all of them, so player `i` wins exactly `s i` pairs.

## References

* H. G. Landau, *On dominance relations and the structure of animal societies III. The condition
  for a score structure*, Bull. Math. Biophys. 15 (1953).
* C. Thomassen, *Landau's characterization of tournament score sequences*, in The Theory and
  Applications of Graphs (1981).
-/

open Finset Tournament

namespace Landau

variable {n : ℕ}

/-- `w` picks one member of each pair: the winner. -/
def IsWinner (w : Pair n → Fin n) : Prop := ∀ p : Pair n, w p = p.val.1 ∨ w p = p.val.2

/-- The score of `i`: the number of pairs won by `i`. -/
def score (w : Pair n → Fin n) (i : Fin n) : ℕ := #{p | w p = i}

/-- The pairs inside `W`. -/
def inside (W : Finset (Fin n)) : Finset (Pair n) := {p | p.val.1 ∈ W ∧ p.val.2 ∈ W}

/-- There are `C(|W|, 2)` pairs inside `W`. -/
theorem card_inside (W : Finset (Fin n)) : #(inside W) = (#W).choose 2 := by
  rw [← card_powersetCard]
  have hinj : Set.InjOn (fun p : Pair n => ({p.val.1, p.val.2} : Finset (Fin n))) (inside W) := by
    rintro ⟨⟨a, b⟩, hab⟩ - ⟨⟨c, d⟩, hcd⟩ - h
    dsimp only at h hab hcd
    have ha : a ∈ ({c, d} : Finset (Fin n)) := h ▸ mem_insert_self a {b}
    have hb : b ∈ ({c, d} : Finset (Fin n)) := h ▸ mem_insert_of_mem (mem_singleton_self b)
    have hc : c ∈ ({a, b} : Finset (Fin n)) := h.symm ▸ mem_insert_self c {d}
    simp only [mem_insert, mem_singleton] at ha hb hc
    simp only [Subtype.mk.injEq, Prod.mk.injEq]
    rw [Fin.lt_def] at hab hcd
    simp only [Fin.ext_iff] at ha hb hc ⊢
    omega
  rw [← card_image_of_injOn hinj]
  congr 1
  ext t
  simp only [mem_image, inside, mem_filter, mem_univ, true_and, mem_powersetCard]
  constructor
  · rintro ⟨⟨⟨a, b⟩, hab⟩, ⟨ha, hb⟩, rfl⟩
    exact ⟨insert_subset ha (singleton_subset_iff.2 hb), card_pair hab.ne⟩
  · rintro ⟨htW, ht⟩
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 ht
    have ha : a ∈ W := htW (mem_insert_self a {b})
    have hb : b ∈ W := htW (mem_insert_of_mem (mem_singleton_self b))
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨⟨(a, b), h⟩, ⟨ha, hb⟩, rfl⟩
    · exact ⟨⟨(b, a), h⟩, ⟨hb, ha⟩, pair_comm b a⟩

/-- There are `C(n, 2)` pairs. -/
theorem card_pair : Fintype.card (Pair n) = n.choose 2 := by
  have h := card_inside (univ : Finset (Fin n))
  rw [card_univ, Fintype.card_fin] at h
  rw [← h, ← card_univ]
  congr 1
  ext p
  simp [inside]

/-- **Necessity.** The pairs inside `W` are won inside `W`. -/
theorem choose_two_le_sum {w : Pair n → Fin n} (hw : IsWinner w) (W : Finset (Fin n)) :
    (#W).choose 2 ≤ ∑ i ∈ W, score w i := by
  rw [← card_inside]
  unfold score
  rw [← card_biUnion fun i _ j _ hij => disjoint_filter.2 fun p _ h1 h2 => hij (h1 ▸ h2)]
  refine card_le_card fun p hp => ?_
  simp only [inside, mem_filter, mem_univ, true_and] at hp
  simp only [mem_biUnion, mem_filter, mem_univ, true_and, exists_eq_right']
  rcases hw p with h | h <;> rw [h]
  exacts [hp.1, hp.2]

/-- The scores add up to `C(n, 2)`. -/
theorem sum_score {w : Pair n → Fin n} : ∑ i, score w i = n.choose 2 := by
  unfold score
  rw [← card_biUnion fun i _ j _ hij => disjoint_filter.2 fun p _ h1 h2 => hij (h1 ▸ h2),
    ← card_pair, ← card_univ]
  congr 1
  ext p
  simp

/-- **Sufficiency (Landau).** If `∑ s = C(n, 2)` and `C(|W|, 2) ≤ ∑_{i ∈ W} s i` for all `W`,
some tournament has score sequence `s`. -/
theorem exists_tournament (s : Fin n → ℕ) (hs : ∀ W : Finset (Fin n), (#W).choose 2 ≤ ∑ i ∈ W, s i)
    (hsum : ∑ i, s i = n.choose 2) : ∃ w, IsWinner w ∧ ∀ i, score w i = s i := by
  classical
  let cop : Finset (Fin n) → Finset (Σ _ : Fin n, ℕ) := fun W => W.sigma fun i => range (s i)
  let t : Pair n → Finset (Σ _ : Fin n, ℕ) := fun p => cop {p.val.1, p.val.2}
  have hcop : ∀ W, #(cop W) = ∑ i ∈ W, s i := fun W => by simp [cop, card_sigma]
  have hall : ∀ P : Finset (Pair n), #P ≤ #(P.biUnion t) := by
    intro P
    set W := P.biUnion fun p => ({p.val.1, p.val.2} : Finset (Fin n))
    have hPW : P ⊆ inside W := fun p hp => by
      simp only [inside, mem_filter, mem_univ, true_and, W, mem_biUnion]
      exact ⟨⟨p, hp, by simp⟩, ⟨p, hp, by simp⟩⟩
    have hbU : P.biUnion t = cop W := by
      ext x
      simp only [t, cop, W, mem_biUnion, mem_sigma]
      constructor
      · rintro ⟨p, hp, hx1, hx2⟩; exact ⟨⟨p, hp, hx1⟩, hx2⟩
      · rintro ⟨⟨p, hp, hx1⟩, hx2⟩; exact ⟨p, hp, hx1, hx2⟩
    rw [hbU, hcop]
    exact (card_le_card hPW).trans ((card_inside W).trans_le (hs W))
  obtain ⟨f, hfi, hft⟩ := (all_card_le_biUnion_card_iff_exists_injective t).1 hall
  have hmem : ∀ p, (f p).1 = p.val.1 ∨ (f p).1 = p.val.2 := fun p => by
    have := hft p
    simp only [t, cop, mem_sigma, mem_insert, mem_singleton] at this
    exact this.1
  have himg : univ.image f = cop univ := by
    refine eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨p, -, rfl⟩ := mem_image.1 hx
      have := hft p
      simp only [t, cop, mem_sigma, mem_univ, true_and] at this ⊢
      exact this.2
    · rw [hcop, hsum, card_image_of_injective _ hfi, card_univ, card_pair]
  refine ⟨fun p => (f p).1, hmem, fun i => ?_⟩
  have himg' : (univ.filter fun p => (f p).1 = i).image f = cop {i} := by
    ext x
    simp only [mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨p, hp, rfl⟩
      have : f p ∈ cop univ := himg ▸ mem_image_of_mem f (mem_univ p)
      simp only [cop, mem_sigma, mem_univ, true_and] at this ⊢
      exact ⟨by simp [hp], this⟩
    · intro hx
      have hx' : x ∈ univ.image f := by
        rw [himg]
        simp only [cop, mem_sigma, mem_univ, true_and] at hx ⊢
        exact hx.2
      obtain ⟨p, -, rfl⟩ := mem_image.1 hx'
      simp only [cop, mem_sigma, mem_singleton] at hx
      exact ⟨p, hx.1, rfl⟩
  unfold score
  rw [← card_image_of_injective _ hfi, himg', hcop, sum_singleton]

/-- **Landau's theorem.** `s` is a score sequence iff `∑ s = C(n, 2)` and
`C(|W|, 2) ≤ ∑_{i ∈ W} s i` for every set `W`. -/
theorem exists_tournament_iff (s : Fin n → ℕ) :
    (∃ w, IsWinner w ∧ ∀ i, score w i = s i) ↔
      (∀ W : Finset (Fin n), (#W).choose 2 ≤ ∑ i ∈ W, s i) ∧ ∑ i, s i = n.choose 2 := by
  constructor
  · rintro ⟨w, hw, hs⟩
    refine ⟨fun W => ?_, ?_⟩
    · simp_rw [← hs]; exact choose_two_le_sum hw W
    · simp_rw [← hs]; exact sum_score
  · rintro ⟨h1, h2⟩
    exact exists_tournament s h1 h2

/-- For nondecreasing `s`, the sum over any `k` players is at least the sum of the first `k`. -/
theorem sum_initial_le {s : Fin n → ℕ} (hs : Monotone s) (W : Finset (Fin n)) :
    ∑ i ∈ univ.filter (fun i : Fin n => i.val < #W), s i ≤ ∑ i ∈ W, s i := by
  induction W using Finset.induction_on_max with
  | empty => simp
  | insert a W hlt ih =>
    have haW : a ∉ W := fun h => lt_irrefl a (hlt a h)
    have hcard : #W ≤ a.val := by
      have := card_le_card fun x hx => mem_Iio.2 (hlt x hx)
      rwa [Fin.card_Iio] at this
    have hk : #W < n := hcard.trans_lt a.isLt
    rw [card_insert_of_notMem haW, sum_insert haW]
    have hsplit : univ.filter (fun i : Fin n => i.val < #W + 1) =
        insert ⟨#W, hk⟩ (univ.filter fun i : Fin n => i.val < #W) := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
      omega
    rw [hsplit, sum_insert (by simp)]
    have : s ⟨#W, hk⟩ ≤ s a := hs (Fin.mk_le_of_le_val hcard)
    omega

/-- **Landau's theorem, original form.** A nondecreasing `s` with `∑ s = C(n, 2)` and
`C(k, 2) ≤ s 0 + ⋯ + s (k - 1)` for every `k` is a score sequence. -/
theorem exists_tournament_of_monotone (s : Fin n → ℕ) (hmono : Monotone s)
    (hs : ∀ k, k.choose 2 ≤ ∑ i ∈ univ.filter (fun i : Fin n => i.val < k), s i)
    (hsum : ∑ i, s i = n.choose 2) : ∃ w, IsWinner w ∧ ∀ i, score w i = s i :=
  exists_tournament s (fun W => (hs #W).trans (sum_initial_le hmono W)) hsum

end Landau
