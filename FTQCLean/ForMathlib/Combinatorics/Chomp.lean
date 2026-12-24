/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod

/-!
# Chomp: the first player wins by strategy stealing

A Chomp position is a finite set `P ⊆ ℕ × ℕ` of chocolate squares. A move picks a square
`c ∈ P` other than the poisoned square `(0, 0)` and eats every square `d ≥ c` (componentwise).
A player who cannot move — only the poisoned square is left to take — loses.

* `Chomp.win_of_top` (strategy stealing): if `P` has a largest square `k ≠ (0, 0)`, the first
  player wins. Either eating just `k` wins, or the opponent has a winning reply `c` to it; but
  eating `c` also eats `k`, so the first player could have played `c` directly.
* `Chomp.win_board`: on every rectangular `n × m` bar other than `1 × 1`, the first player has a
  winning strategy (Gale 1974) — although no explicit strategy is known in general.

## References

* D. Gale, *A curious Nim-type game*, Amer. Math. Monthly 81 (1974).
-/

namespace Chomp

open Finset

/-- Eat the square `c` and everything above and to the right of it. -/
def move (P : Finset (ℕ × ℕ)) (c : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  P.filter fun d => ¬ (c.1 ≤ d.1 ∧ c.2 ≤ d.2)

lemma card_move_lt {P : Finset (ℕ × ℕ)} {c : ℕ × ℕ} (hc : c ∈ P) : (move P c).card < P.card :=
  card_lt_card ⟨filter_subset _ _, fun h => by simpa using (mem_filter.mp (h hc)).2⟩

/-- The player to move wins from `P`. -/
def Win (P : Finset (ℕ × ℕ)) : Prop :=
  ∃ c : P, (c : ℕ × ℕ) ≠ (0, 0) ∧ ¬ Win (move P c)
termination_by P.card
decreasing_by exact card_move_lt c.property

lemma win_iff (P : Finset (ℕ × ℕ)) :
    Win P ↔ ∃ c ∈ P, c ≠ (0, 0) ∧ ¬ Win (move P c) := by
  rw [Win]
  exact ⟨fun ⟨c, h⟩ => ⟨c, c.property, h⟩, fun ⟨c, hc, h⟩ => ⟨⟨c, hc⟩, h⟩⟩

/-- Eating `c` after `k ≥ c` was eaten is the same as eating `c` directly. -/
lemma move_move {P : Finset (ℕ × ℕ)} {k c : ℕ × ℕ} (hck : c.1 ≤ k.1 ∧ c.2 ≤ k.2) :
    move (move P k) c = move P c := by
  ext d
  simp only [move, mem_filter]
  constructor
  · rintro ⟨⟨hd, -⟩, h⟩; exact ⟨hd, h⟩
  · rintro ⟨hd, h⟩
    refine ⟨⟨hd, fun hk => h ⟨hck.1.trans hk.1, hck.2.trans hk.2⟩⟩, h⟩

/-- **Strategy stealing.** A position with a largest square other than the poison is a
first-player win. -/
theorem win_of_top {P : Finset (ℕ × ℕ)} {k : ℕ × ℕ} (hk : k ∈ P) (hk0 : k ≠ (0, 0))
    (htop : ∀ c ∈ P, c.1 ≤ k.1 ∧ c.2 ≤ k.2) : Win P := by
  rw [win_iff]
  by_cases h : Win (move P k)
  · obtain ⟨c, hc, hc0, hlose⟩ := (win_iff _).mp h
    have hcP : c ∈ P := (mem_filter.mp hc).1
    exact ⟨c, hcP, hc0, by rwa [move_move (htop c hcP)] at hlose⟩
  · exact ⟨k, hk, hk0, h⟩

/-- **Gale.** The first player wins Chomp on every `n × m` bar except `1 × 1`. -/
theorem win_board {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (h11 : ¬ (n = 1 ∧ m = 1)) :
    Win (range n ×ˢ range m) := by
  refine win_of_top (k := (n - 1, m - 1)) (mem_product.mpr ⟨by simp; omega, by simp; omega⟩)
    (fun h => h11 ?_) fun c hc => ?_
  · simp only [Prod.mk.injEq] at h
    omega
  · rw [mem_product, mem_range, mem_range] at hc
    exact ⟨by omega, by omega⟩

/-- The `1 × 1` bar is lost: only the poisoned square remains. -/
theorem not_win_one : ¬ Win (range 1 ×ˢ range 1) := by
  rw [win_iff]
  rintro ⟨c, hc, hc0, -⟩
  simp only [mem_product, mem_range, Nat.lt_one_iff] at hc
  exact hc0 (Prod.ext hc.1 hc.2)

end Chomp
