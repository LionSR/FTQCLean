/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Lovász's partition lemma

**Theorem** (`LovaszPartition.exists_partition`; Lovász 1966). For every `k ≥ 1` the vertices of a
finite graph can be coloured with `k` colours so that every vertex `v` has at most `d(v) / k`
neighbours of its own colour. If the maximum degree is `Δ`, each colour class induces a graph of
maximum degree at most `Δ / k` (`LovaszPartition.exists_partition_degree_le`). For `k = 2` this
says that some cut contains at least half of the edges at every vertex.

**Proof.** Take a colouring with the fewest ordered monochromatic edges. If `v` had more than
`d(v) / k` neighbours of its colour, some other colour would occur on fewer of its neighbours;
recolouring `v` with it removes twice the first number of monochromatic ordered edges and adds
twice the second (`LovaszPartition.mono_eq`), a contradiction.

## References

* L. Lovász, *On decomposition of graphs*, Studia Sci. Math. Hungar. 1 (1966).
-/

open Finset

namespace LovaszPartition

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}

variable (G) in
/-- The neighbours of `v` with colour `j`. -/
def same (c : V → Fin k) (v : V) (j : Fin k) : ℕ := #{w | G.Adj v w ∧ c w = j}

variable (G) in
/-- The number of ordered monochromatic edges. -/
def mono (c : V → Fin k) : ℕ := ∑ a, ∑ b, if G.Adj a b ∧ c a = c b then 1 else 0

omit [DecidableEq V] in
theorem sum_same (c : V → Fin k) (v : V) : ∑ j, same G c v j = G.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
    card_eq_sum_card_fiberwise (f := c) (t := univ) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun j _ => ?_
  rw [same, filter_filter]

/-- Splitting off the vertex `v`: `mono c = 2 · same(v, c v) + (pairs avoiding v)`. -/
theorem mono_eq (c : V → Fin k) (v : V) :
    mono G c = 2 * same G c v (c v) +
      ∑ a ∈ univ.erase v, ∑ b ∈ univ.erase v, if G.Adj a b ∧ c a = c b then 1 else 0 := by
  have hrow : ∀ a, (∑ b, if G.Adj a b ∧ c a = c b then 1 else 0) =
      (if G.Adj a v ∧ c a = c v then 1 else 0) +
        ∑ b ∈ univ.erase v, if G.Adj a b ∧ c a = c b then 1 else 0 :=
    fun a => (add_sum_erase _ _ (mem_univ v)).symm
  have hv : (∑ b, if G.Adj v b ∧ c v = c b then 1 else 0) = same G c v (c v) := by
    rw [same, card_filter]
    refine sum_congr rfl fun b _ => ?_
    simp only [eq_comm]
  have hcol : ∑ a ∈ univ.erase v, (if G.Adj a v ∧ c a = c v then 1 else 0) =
      same G c v (c v) := by
    rw [same, card_filter, ← add_sum_erase _ _ (mem_univ v)]
    simp only [G.loopless.irrefl v, false_and, ↓reduceIte, zero_add]
    refine sum_congr rfl fun a _ => ?_
    simp only [G.adj_comm a v]
  unfold mono
  rw [← add_sum_erase _ _ (mem_univ v), hv]
  simp_rw [hrow]
  rw [sum_add_distrib, hcol]
  omega

/-- Recolouring `v`: the count changes from `2 · same(v, c v)` to `2 · same(v, j)`. -/
theorem mono_update (c : V → Fin k) (v : V) (j : Fin k) :
    mono G (Function.update c v j) + 2 * same G c v (c v) = mono G c + 2 * same G c v j := by
  have hs : same G (Function.update c v j) v j = same G c v j := by
    unfold same
    congr 1
    ext w
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h, h'⟩
      rw [Function.update_of_ne (G.ne_of_adj h).symm] at h'
      exact ⟨h, h'⟩
    · rintro ⟨h, h'⟩
      exact ⟨h, by rwa [Function.update_of_ne (G.ne_of_adj h).symm]⟩
  have hr : ∀ a ∈ univ.erase v, ∀ b ∈ univ.erase v,
      (if G.Adj a b ∧ Function.update c v j a = Function.update c v j b then 1 else 0) =
        (if G.Adj a b ∧ c a = c b then 1 else 0) := fun a ha b hb => by
    rw [Function.update_of_ne (ne_of_mem_erase ha), Function.update_of_ne (ne_of_mem_erase hb)]
  rw [mono_eq (Function.update c v j) v, mono_eq c v, Function.update_self, hs]
  rw [sum_congr rfl fun a ha => sum_congr rfl fun b hb => hr a ha b hb]
  omega

omit [DecidableEq V] in
/-- **Lovász.** Some `k`-colouring gives every vertex at most `d(v) / k` neighbours of its own
colour. -/
theorem exists_partition (hk : 0 < k) :
    ∃ c : V → Fin k, ∀ v, k * same G c v (c v) ≤ G.degree v := by
  classical
  obtain ⟨c, -, hc⟩ := exists_min_image (univ : Finset (V → Fin k)) (mono G)
    ⟨fun _ => ⟨0, hk⟩, mem_univ _⟩
  refine ⟨c, fun v => ?_⟩
  by_contra hlt
  push Not at hlt
  -- some colour is rarer among the neighbours of `v`
  obtain ⟨j, hj⟩ : ∃ j, same G c v j < same G c v (c v) := by
    by_contra hno
    push Not at hno
    have := sum_le_sum fun j (_ : j ∈ univ) => hno j
    rw [sum_same, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at this
    omega
  have h1 := mono_update (G := G) c v j
  have h2 := hc (Function.update c v j) (mem_univ _)
  omega

omit [DecidableEq V] in
/-- **Lovász.** If every degree is at most `Δ`, the vertices split into `k` classes each inducing
a graph of maximum degree at most `Δ / k`. -/
theorem exists_partition_degree_le (hk : 0 < k) {Δ : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ) :
    ∃ c : V → Fin k, ∀ v, k * #{w | G.Adj v w ∧ c w = c v} ≤ Δ := by
  obtain ⟨c, hc⟩ := exists_partition (G := G) hk
  exact ⟨c, fun v => (hc v).trans (hΔ v)⟩

end LovaszPartition
