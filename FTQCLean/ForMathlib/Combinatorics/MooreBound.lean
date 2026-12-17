/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# The Moore bound

A graph with maximum degree `d` and diameter `k` has at most
`1 + d (1 + (d-1) + ⋯ + (d-1)^(k-1))` vertices. The proof counts the vertices first reached at
step `r + 1` of breadth-first search. Each such vertex hangs off a vertex first reached at step
`r`. For `r ≥ 1` that vertex has used one edge to reach back, so it contributes at most `d - 1`.

## Main results

* `MooreBound.card_shell_le`: the `r`-th shell has at most `d (d-1)^r` vertices.
* `MooreBound.card_ball_le`: the ball of radius `r` has at most `1 + d ∑_{i<r} (d-1)^i`.
* `MooreBound.card_le`: the **Moore bound** for graphs of diameter `k`.
* `MooreBound.card_le_of_diam_two`: diameter two gives `n ≤ d² + 1`.
-/

open Finset

namespace MooreBound

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Vertices reachable from `v` in at most `r` steps. -/
def ball (v : V) : ℕ → Finset V
  | 0 => {v}
  | r + 1 => ball v r ∪ univ.filter fun w => ∃ u ∈ ball v r, G.Adj u w

/-- Vertices first reached at step `r + 1`. -/
def shell (v : V) (r : ℕ) : Finset V := ball G v (r + 1) \ ball G v r

variable {G}

theorem ball_subset_succ (v : V) (r : ℕ) : ball G v r ⊆ ball G v (r + 1) :=
  subset_union_left

theorem ball_mono (v : V) {r s : ℕ} (h : r ≤ s) : ball G v r ⊆ ball G v s := by
  induction s, h using Nat.le_induction with
  | base => exact Subset.rfl
  | succ s _ ih => exact ih.trans (ball_subset_succ v s)

theorem mem_ball_succ {v w : V} {r : ℕ} :
    w ∈ ball G v (r + 1) ↔ w ∈ ball G v r ∨ ∃ u ∈ ball G v r, G.Adj u w := by
  simp [ball]

theorem ball_subset_ball_succ {u x : V} (h : G.Adj u x) (n : ℕ) :
    ball G x n ⊆ ball G u (n + 1) := by
  induction n with
  | zero =>
    intro w hw
    rw [ball, mem_singleton] at hw
    subst hw
    exact mem_ball_succ.2 (Or.inr ⟨u, by simp [ball], h⟩)
  | succ n ih =>
    intro w hw
    rcases mem_ball_succ.1 hw with hw | ⟨y, hy, hyw⟩
    · exact ball_subset_succ u (n + 1) (ih hw)
    · exact mem_ball_succ.2 (Or.inr ⟨y, ih hy, hyw⟩)

theorem mem_ball_of_walk {v w : V} (p : G.Walk v w) : w ∈ ball G v p.length := by
  induction p with
  | nil => simp [ball]
  | cons h p ih =>
    rw [SimpleGraph.Walk.length_cons]
    exact ball_subset_ball_succ h _ ih

theorem card_ball_succ (v : V) (r : ℕ) :
    #(ball G v (r + 1)) = #(ball G v r) + #(shell G v r) := by
  rw [shell, ← card_union_of_disjoint disjoint_sdiff, union_sdiff_of_subset (ball_subset_succ v r)]

theorem card_shell_zero_le {d : ℕ} (hdeg : ∀ x, G.degree x ≤ d) (v : V) :
    #(shell G v 0) ≤ d := by
  refine le_trans (card_le_card fun w hw => ?_) (hdeg v)
  rw [shell, mem_sdiff, mem_ball_succ] at hw
  rcases hw with ⟨hw | ⟨u, hu, huw⟩, hw'⟩
  · exact absurd hw hw'
  · rw [ball, mem_singleton] at hu
    subst hu
    simpa using huw

theorem card_shell_succ_le {d : ℕ} (hdeg : ∀ x, G.degree x ≤ d) (v : V) (r : ℕ) :
    #(shell G v (r + 1)) ≤ (d - 1) * #(shell G v r) := by
  have hsub : shell G v (r + 1) ⊆
      (shell G v r).biUnion fun u => G.neighborFinset u \ ball G v (r + 1) := by
    intro w hw
    rw [shell, mem_sdiff, mem_ball_succ] at hw
    rcases hw with ⟨hw | ⟨u, hu, huw⟩, hw'⟩
    · exact absurd hw hw'
    · have hur : u ∉ ball G v r := fun hur => hw' (mem_ball_succ.2 (Or.inr ⟨u, hur, huw⟩))
      exact mem_biUnion.2 ⟨u, by rw [shell, mem_sdiff]; exact ⟨hu, hur⟩,
        mem_sdiff.2 ⟨by simpa using huw, hw'⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  rw [mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun u hu => ?_
  rw [shell, mem_sdiff, mem_ball_succ] at hu
  rcases hu with ⟨hu | ⟨x, hx, hxu⟩, hu'⟩
  · exact absurd hu hu'
  · have : G.neighborFinset u \ ball G v (r + 1) ⊆ (G.neighborFinset u).erase x := by
      intro w hw
      rw [mem_sdiff] at hw
      refine mem_erase.2 ⟨?_, hw.1⟩
      rintro rfl
      exact hw.2 (ball_subset_succ v r hx)
    refine (card_le_card this).trans ?_
    rw [card_erase_of_mem (by simpa using hxu.symm), SimpleGraph.card_neighborFinset_eq_degree]
    exact Nat.sub_le_sub_right (hdeg u) 1

/-- The `r`-th shell has at most `d (d-1)^r` vertices. -/
theorem card_shell_le {d : ℕ} (hdeg : ∀ x, G.degree x ≤ d) (v : V) (r : ℕ) :
    #(shell G v r) ≤ d * (d - 1) ^ r := by
  induction r with
  | zero => simpa using card_shell_zero_le hdeg v
  | succ r ih =>
    refine (card_shell_succ_le hdeg v r).trans ?_
    calc (d - 1) * #(shell G v r) ≤ (d - 1) * (d * (d - 1) ^ r) := Nat.mul_le_mul_left _ ih
      _ = d * (d - 1) ^ (r + 1) := by ring

/-- The ball of radius `r` has at most `1 + d ∑_{i<r} (d-1)^i` vertices. -/
theorem card_ball_le {d : ℕ} (hdeg : ∀ x, G.degree x ≤ d) (v : V) (r : ℕ) :
    #(ball G v r) ≤ 1 + d * ∑ i ∈ range r, (d - 1) ^ i := by
  induction r with
  | zero => simp [ball]
  | succ r ih =>
    rw [card_ball_succ, sum_range_succ, mul_add, ← add_assoc]
    exact Nat.add_le_add ih (card_shell_le hdeg v r)

omit [DecidableEq V] in
/-- **The Moore bound.** A connected graph of maximum degree `d` and diameter at most `k` has
at most `1 + d (1 + (d-1) + ⋯ + (d-1)^(k-1))` vertices. -/
theorem card_le {d k : ℕ} (hdeg : ∀ x, G.degree x ≤ d) (hconn : G.Connected)
    (hdiam : ∀ u w, G.dist u w ≤ k) :
    Fintype.card V ≤ 1 + d * ∑ i ∈ range k, (d - 1) ^ i := by
  classical
  obtain ⟨v⟩ := hconn.nonempty
  have : ball G v k = univ := by
    refine eq_univ_of_forall fun w => ?_
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist v w
    exact ball_mono v (hp ▸ hdiam v w) (mem_ball_of_walk p)
  rw [← card_univ, ← this]
  exact card_ball_le hdeg v k

omit [DecidableEq V] in
/-- Diameter two: `n ≤ d² + 1`. -/
theorem card_le_of_diam_two {d : ℕ} (hdeg : ∀ x, G.degree x ≤ d) (hconn : G.Connected)
    (hdiam : ∀ u w, G.dist u w ≤ 2) : Fintype.card V ≤ d ^ 2 + 1 := by
  have := card_le hdeg hconn hdiam
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simpa using this
  · simp only [sum_range_succ, sum_range_zero, pow_zero, pow_one, zero_add] at this
    have h : d * (1 + (d - 1)) = d ^ 2 := by
      rw [Nat.add_sub_cancel' hd]
      ring
    rw [h] at this
    omega

end MooreBound
