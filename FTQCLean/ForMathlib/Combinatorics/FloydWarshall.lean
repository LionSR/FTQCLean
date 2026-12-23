/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Order.MinMax
import Mathlib.Tactic.Linarith

/-!
# The Floyd–Warshall algorithm

Vertices are natural numbers and `W i j ≥ 0` is the weight of the edge `i → j`.  A walk from
`i` to `j` is given by its list of intermediate vertices `l`.  Its cost is `cost W i l j`.

Floyd–Warshall computes, in `O(n³)` time, the table

`d 0 i j = W i j`,  `d (k+1) i j = min (d k i j) (d k i k + d k k j)`.

**Theorem.**  `d k i j` is the minimum cost of a walk from `i` to `j` all of whose intermediate
vertices are `< k`:

* `exists_walk`: it is attained by such a walk;
* `le_cost`: no such walk is cheaper.

In particular `d n i j` is the shortest-path distance in the graph on `{0, …, n-1}`.  The
lower bound splits a walk at the occurrences of the new vertex `k`.  Nonnegativity of the
weights lets the closed walks `k → k` be discarded.
-/

namespace FloydWarshall

variable (W : ℕ → ℕ → ℝ)

/-- Cost of the walk `i → l₁ → ⋯ → lₘ → j`. -/
def cost : ℕ → List ℕ → ℕ → ℝ
  | i, [], j => W i j
  | i, v :: l, j => W i v + cost v l j

/-- The Floyd–Warshall table. -/
def d : ℕ → ℕ → ℕ → ℝ
  | 0, i, j => W i j
  | k + 1, i, j => min (d k i j) (d k i k + d k k j)

theorem cost_append (l₁ l₂ : List ℕ) (i v j : ℕ) :
    cost W i (l₁ ++ v :: l₂) j = cost W i l₁ v + cost W v l₂ j := by
  induction l₁ generalizing i with
  | nil => rfl
  | cons a l ih => simp only [List.cons_append, cost, ih, add_assoc]

variable {W}

theorem cost_nonneg (hW : ∀ i j, 0 ≤ W i j) (l : List ℕ) (i j : ℕ) : 0 ≤ cost W i l j := by
  induction l generalizing i with
  | nil => exact hW i j
  | cons a l ih => exact add_nonneg (hW i a) (ih a)

/-- **Upper bound.**  The value `d k i j` is the cost of a walk with intermediates `< k`. -/
theorem exists_walk (k i j : ℕ) : ∃ l : List ℕ, (∀ v ∈ l, v < k) ∧ cost W i l j = d W k i j := by
  induction k generalizing i j with
  | zero => exact ⟨[], by simp, rfl⟩
  | succ k ih =>
    rcases le_total (d W k i j) (d W k i k + d W k k j) with h | h
    · obtain ⟨l, hl, hc⟩ := ih i j
      exact ⟨l, fun v hv => Nat.lt_succ_of_lt (hl v hv), by rw [d, min_eq_left h, hc]⟩
    · obtain ⟨l₁, hl₁, hc₁⟩ := ih i k
      obtain ⟨l₂, hl₂, hc₂⟩ := ih k j
      refine ⟨l₁ ++ k :: l₂, fun v hv => ?_, ?_⟩
      · rcases List.mem_append.1 hv with hv | hv
        · exact Nat.lt_succ_of_lt (hl₁ v hv)
        · rcases List.mem_cons.1 hv with rfl | hv
          · exact Nat.lt_succ_self v
          · exact Nat.lt_succ_of_lt (hl₂ v hv)
      · rw [cost_append, hc₁, hc₂, d, min_eq_right h]

/-- **Lower bound.**  No walk with intermediates `< k` is cheaper than `d k i j`. -/
theorem le_cost (hW : ∀ i j, 0 ≤ W i j) (k : ℕ) :
    ∀ i j (l : List ℕ), (∀ v ∈ l, v < k) → d W k i j ≤ cost W i l j := by
  induction k with
  | zero => intro i j l hl; cases l with
    | nil => exact le_rfl
    | cons a l => exact absurd (hl a (List.mem_cons_self ..)) (Nat.not_lt_zero a)
  | succ k ih =>
    -- walks from `k`
    have hfrom : ∀ (n : ℕ) (j : ℕ) (l : List ℕ), l.length ≤ n → (∀ v ∈ l, v < k + 1) →
        d W k k j ≤ cost W k l j := by
      intro n
      induction n with
      | zero =>
        intro j l hlen hl
        exact ih k j l fun v hv => by
          have := List.length_pos_of_mem hv; omega
      | succ n ihn =>
        intro j l hlen hl
        by_cases hk : k ∈ l
        · obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hk
          rw [cost_append]
          have hlen' : l₂.length ≤ n := by simp at hlen; omega
          have := ihn j l₂ hlen' fun v hv => hl v (by simp [hv])
          linarith [cost_nonneg hW l₁ k k]
        · exact ih k j l fun v hv => by
            have := hl v hv
            have : v ≠ k := fun h => hk (h ▸ hv)
            omega
    -- walks into `k`
    have hto : ∀ (n : ℕ) (i : ℕ) (l : List ℕ), l.length ≤ n → (∀ v ∈ l, v < k + 1) →
        d W k i k ≤ cost W i l k := by
      intro n
      induction n with
      | zero =>
        intro i l hlen hl
        exact ih i k l fun v hv => by
          have := List.length_pos_of_mem hv; omega
      | succ n ihn =>
        intro i l hlen hl
        by_cases hk : k ∈ l
        · obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hk
          rw [cost_append]
          have hlen' : l₁.length ≤ n := by simp at hlen; omega
          have := ihn i l₁ hlen' fun v hv => hl v (by simp [hv])
          linarith [cost_nonneg hW l₂ k k]
        · exact ih i k l fun v hv => by
            have := hl v hv
            have : v ≠ k := fun h => hk (h ▸ hv)
            omega
    intro i j l hl
    by_cases hk : k ∈ l
    · obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hk
      rw [cost_append, d]
      have h1 := hto l₁.length i l₁ le_rfl fun v hv => hl v (by simp [hv])
      have h2 := hfrom l₂.length j l₂ le_rfl fun v hv => hl v (by simp [hv])
      exact (min_le_right _ _).trans (by linarith)
    · rw [d]
      refine (min_le_left _ _).trans (ih i j l fun v hv => ?_)
      have := hl v hv
      have : v ≠ k := fun h => hk (h ▸ hv)
      omega

/-- `d k` is pointwise nonincreasing in `k`. -/
theorem d_succ_le (k i j : ℕ) : d W (k + 1) i j ≤ d W k i j := min_le_left _ _

/-- With nonnegative weights the table entries are nonnegative. -/
theorem d_nonneg (hW : ∀ i j, 0 ≤ W i j) (k i j : ℕ) : 0 ≤ d W k i j := by
  obtain ⟨l, -, hc⟩ := exists_walk (W := W) k i j
  rw [← hc]
  exact cost_nonneg hW l i j

/-- **Triangle inequality** for the final table on `{0, …, n-1}`. -/
theorem d_triangle (hW : ∀ i j, 0 ≤ W i j) {n i j m : ℕ} (hm : m < n) :
    d W n i j ≤ d W n i m + d W n m j := by
  obtain ⟨l₁, hl₁, hc₁⟩ := exists_walk (W := W) n i m
  obtain ⟨l₂, hl₂, hc₂⟩ := exists_walk (W := W) n m j
  rw [← hc₁, ← hc₂, ← cost_append]
  apply le_cost hW
  intro v hv
  rcases List.mem_append.1 hv with hv | hv
  · exact hl₁ v hv
  · rcases List.mem_cons.1 hv with rfl | hv
    · exact hm
    · exact hl₂ v hv

end FloydWarshall
