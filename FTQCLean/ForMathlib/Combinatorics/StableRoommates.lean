/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Fin.VecNotation

/-!
# Stable roommates: stable matchings need not exist

In the *stable roommates* problem, an even set of agents is to be split into pairs; each agent
ranks the others (`rk i j`, lower is better). A pair `{i, j}` *blocks* a perfect matching `σ`
(a fixed-point-free involution) if `i` and `j` are not partners and each prefers the other to
its partner. Unlike the bipartite marriage problem (Gale–Shapley, see `StableMatching`), a
blocking-pair-free matching need not exist.

* `StableRoommates.not_stable_of_cycle`: if three agents `a → b → c → a` each rank their
  cyclic successor first and their cyclic predecessor above every outsider, then **no** perfect
  matching is stable. Indeed some `x ∈ {a, b, c}` is matched outside the triangle, and `x` with
  its predecessor `p` block: `p` ranks `x` first, and `x` prefers `p` to the outsider.
* `StableRoommates.gale_shapley_example`: the four-agent instance of Gale and Shapley (1962)
  has no stable matching.

## References

* D. Gale, L. S. Shapley, *College admissions and the stability of marriage*, Amer. Math.
  Monthly 69 (1962), 9–15.
* R. W. Irving, *An efficient algorithm for the "stable roommates" problem*, J. Algorithms 6
  (1985), 577–595.
-/

namespace StableRoommates

variable {α : Type*}

/-- A perfect matching: a fixed-point-free involution. -/
def IsPerfect (σ : α → α) : Prop := (∀ i, σ (σ i) = i) ∧ ∀ i, σ i ≠ i

/-- `{i, j}` blocks the matching `σ` under the rankings `rk` (lower is better). -/
def Blocks (rk : α → α → ℕ) (σ : α → α) (i j : α) : Prop :=
  i ≠ j ∧ σ i ≠ j ∧ rk i j < rk i (σ i) ∧ rk j i < rk j (σ j)

/-- A matching is stable if no pair blocks it. -/
def IsStable (rk : α → α → ℕ) (σ : α → α) : Prop := ∀ i j, ¬Blocks rk σ i j

/-- In a perfect matching, one of three distinct agents is matched outside the triangle. -/
theorem exists_out {σ : α → α} (hσ : IsPerfect σ) {a b c : α} (hab : a ≠ b) (hbc : b ≠ c)
    (hca : c ≠ a) : (σ a ≠ a ∧ σ a ≠ b ∧ σ a ≠ c) ∨ (σ b ≠ a ∧ σ b ≠ b ∧ σ b ≠ c) ∨
      (σ c ≠ a ∧ σ c ≠ b ∧ σ c ≠ c) := by
  obtain ⟨hinv, hfix⟩ := hσ
  by_cases h1 : σ a = b
  · -- `a ↔ b`, so `c` goes outside
    have hb : σ b = a := by rw [← h1, hinv]
    refine Or.inr (Or.inr ⟨fun h => ?_, fun h => ?_, hfix c⟩)
    · exact hbc (by rw [← hinv c, h, h1])
    · exact hca (by rw [← hinv c, h, hb])
  by_cases h2 : σ a = c
  · -- `a ↔ c`, so `b` goes outside
    have hc : σ c = a := by rw [← h2, hinv]
    refine Or.inr (Or.inl ⟨fun h => ?_, hfix b, fun h => ?_⟩)
    · exact hbc (by rw [← hinv b, h, h2])
    · exact hab (by rw [← hinv b, h, hc])
  · exact Or.inl ⟨hfix a, h1, h2⟩

/-- **A cyclic triangle of preferences admits no stable perfect matching.** Agents `a, b, c`
rank `b, c, a` respectively first, and `c, a, b` respectively above every agent outside
`{a, b, c}`. -/
theorem not_stable_of_cycle (rk : α → α → ℕ) {σ : α → α} (hσ : IsPerfect σ) {a b c : α}
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (ha : ∀ z, z ≠ b → rk a b < rk a z) (hb : ∀ z, z ≠ c → rk b c < rk b z)
    (hc : ∀ z, z ≠ a → rk c a < rk c z)
    (ha' : ∀ z, z ≠ a → z ≠ b → z ≠ c → rk a c < rk a z)
    (hb' : ∀ z, z ≠ a → z ≠ b → z ≠ c → rk b a < rk b z)
    (hc' : ∀ z, z ≠ a → z ≠ b → z ≠ c → rk c b < rk c z) : ¬IsStable rk σ := by
  intro hst
  have hinv := hσ.1
  rcases exists_out hσ hab hbc hca with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · -- `a` is matched outside; `c` and `a` block
    refine hst a c ⟨hca.symm, h3, ha' _ h1 h2 h3, hc _ fun h => h3 ?_⟩
    rw [← h, hinv]
  · -- `b` is matched outside; `a` and `b` block
    refine hst b a ⟨hab.symm, h1, hb' _ h1 h2 h3, ha _ fun h => h1 ?_⟩
    rw [← h, hinv]
  · -- `c` is matched outside; `b` and `c` block
    refine hst c b ⟨hbc.symm, h2, hc' _ h1 h2 h3, hb _ fun h => h2 ?_⟩
    rw [← h, hinv]

/-- The rankings of Gale and Shapley's four-agent example: agents `0, 1, 2` cyclically rank
`1, 2, 0` first, `2, 0, 1` second, and agent `3` last. -/
def gsRank : Fin 4 → Fin 4 → ℕ :=
  ![![3, 0, 1, 2], ![1, 3, 0, 2], ![0, 1, 3, 2], ![0, 1, 2, 3]]

/-- **Gale–Shapley (1962).** The four-agent roommates instance `gsRank` has no stable
matching. -/
theorem gale_shapley_example (σ : Fin 4 → Fin 4) (hσ : IsPerfect σ) : ¬IsStable gsRank σ :=
  not_stable_of_cycle gsRank hσ (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end StableRoommates
