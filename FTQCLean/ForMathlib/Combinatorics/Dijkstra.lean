/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.BellmanFord
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Correctness of Dijkstra's algorithm

Let `E` be the arc relation of a digraph with **nonnegative** integer arc weights `w`, and `s`
a source (walks and their costs are as in `BellmanFord`). A set `S` with labels `δ` is
**settled** if `s ∈ S` and every `u ∈ S` has `δ u` equal to the minimum cost of a walk
`s ⇝ u`: some walk attains `δ u`, and no walk is cheaper.

* `Dijkstra.settled_singleton`: `{s}` with label `0` is settled.
* `Dijkstra.cut_le` (Dijkstra's cut lemma): if `x → v` minimizes `δ x + w x v` over all arcs
  leaving `S`, then every walk `s ⇝ v` costs at least `δ x + w x v`.
* `Dijkstra.settled_insert`: hence adding `v` with label `δ x + w x v` keeps the set settled
  — this is one step of Dijkstra's algorithm.
* `Dijkstra.reach_subset`: once no arc leaves `S`, every vertex reachable from `s` is in `S`;
  so the algorithm ends with the exact distances to all reachable vertices.

## References

* E. W. Dijkstra, *A note on two problems in connexion with graphs*, Numer. Math. 1 (1959).
-/

namespace Dijkstra

open Finset BellmanFord

variable {V : Type*} (E : V → V → Prop) (w : V → V → ℤ) (s : V)

/-- `S` with labels `δ` is settled: the labels are the exact shortest-walk distances. -/
def Settled (S : Set V) (δ : V → ℤ) : Prop :=
  s ∈ S ∧ ∀ u ∈ S, (∃ f j, IsWalk E f j ∧ f 0 = s ∧ f j = u ∧ cost w f j = δ u) ∧
    ∀ f j, IsWalk E f j → f 0 = s → f j = u → δ u ≤ cost w f j

variable {E w s}

theorem cost_nonneg (hw : ∀ u v, E u v → 0 ≤ w u v) {f : ℕ → V} {j : ℕ} (hf : IsWalk E f j) :
    0 ≤ cost w f j :=
  sum_nonneg fun i hi => hw _ _ (hf i (mem_range.1 hi))

/-- The source alone is settled at distance `0`. -/
theorem settled_singleton (hw : ∀ u v, E u v → 0 ≤ w u v) :
    Settled E w s {s} (fun _ => 0) := by
  refine ⟨rfl, fun u hu => ?_⟩
  rw [Set.mem_singleton_iff] at hu
  subst hu
  exact ⟨⟨fun _ => u, 0, fun i hi => absurd hi (Nat.not_lt_zero _), rfl, rfl, by simp [cost]⟩,
    fun f j hf _ _ => cost_nonneg hw hf⟩

/-- **Dijkstra's cut lemma.** -/
theorem cut_le (hw : ∀ u v, E u v → 0 ≤ w u v) {S : Set V} {δ : V → ℤ} (hS : Settled E w s S δ)
    {x v : V} (hv : v ∉ S)
    (hmin : ∀ x' ∈ S, ∀ y ∉ S, E x' y → δ x + w x v ≤ δ x' + w x' y)
    (f : ℕ → V) (j : ℕ) (hf : IsWalk E f j) (h0 : f 0 = s) (hj : f j = v) :
    δ x + w x v ≤ cost w f j := by
  classical
  have hex : ∃ i, f i ∉ S := ⟨j, hj ▸ hv⟩
  obtain ⟨i, hiS, hij, hbelow⟩ : ∃ i, f i ∉ S ∧ i ≤ j ∧ ∀ t < i, f t ∈ S :=
    ⟨Nat.find hex, Nat.find_spec hex, Nat.find_min' hex (hj ▸ hv),
      fun t ht => by_contra fun hn => Nat.find_min hex ht hn⟩
  have hi0 : i ≠ 0 := fun h => hiS (by rw [h, h0]; exact hS.1)
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  have hi'S : f i' ∈ S := hbelow i' (by omega)
  have hpre := (hS.2 (f i') hi'S).2 f i' (fun t ht => hf t (by omega)) h0 rfl
  have hedge := hmin (f i') hi'S (f (i' + 1)) hiS (hf i' (by omega))
  have hrest : 0 ≤ ∑ t ∈ range (j - (i' + 1)), w (f (i' + 1 + t)) (f (i' + 1 + t + 1)) :=
    sum_nonneg fun t ht => hw _ _ (hf _ (by rw [mem_range] at ht; omega))
  have hsplit : cost w f j = cost w f (i' + 1) +
      ∑ t ∈ range (j - (i' + 1)), w (f (i' + 1 + t)) (f (i' + 1 + t + 1)) := by
    unfold cost
    rw [← sum_range_add, Nat.add_sub_cancel' (by omega : i' + 1 ≤ j)]
  rw [hsplit, cost_succ]
  linarith

/-- **One step of Dijkstra's algorithm** preserves settledness. -/
theorem settled_insert (hw : ∀ u v, E u v → 0 ≤ w u v) {S : Set V} {δ : V → ℤ}
    (hS : Settled E w s S δ) {x v : V} (hx : x ∈ S) (hv : v ∉ S) (hxv : E x v)
    (hmin : ∀ x' ∈ S, ∀ y ∉ S, E x' y → δ x + w x v ≤ δ x' + w x' y) [DecidableEq V] :
    Settled E w s (insert v S) (Function.update δ v (δ x + w x v)) := by
  refine ⟨Set.mem_insert_of_mem _ hS.1, fun u hu => ?_⟩
  rcases Set.mem_insert_iff.1 hu with rfl | hu
  · rw [Function.update_self]
    refine ⟨?_, cut_le hw hS hv hmin⟩
    obtain ⟨⟨f, j, hf, h0, hj, hc⟩, -⟩ := hS.2 x hx
    refine ⟨fun i => if i ≤ j then f i else u, j + 1, ?_, by simp [h0], by simp, ?_⟩
    · intro i hi
      by_cases hij : i < j
      · simp only [show i ≤ j by omega, show i + 1 ≤ j by omega, ↓reduceIte]
        exact hf i hij
      · obtain rfl : i = j := by omega
        simp only [le_refl, ↓reduceIte, show ¬ i + 1 ≤ i by omega, hj]
        exact hxv
    · rw [cost_succ]
      have : cost w (fun i => if i ≤ j then f i else u) j = cost w f j := by
        refine sum_congr rfl fun i hi => ?_
        rw [mem_range] at hi
        simp only [show i ≤ j by omega, show i + 1 ≤ j by omega, ↓reduceIte]
      simp only [le_refl, ↓reduceIte, show ¬ j + 1 ≤ j by omega, this, hc, hj]
  · have huv : u ≠ v := fun h => hv (h ▸ hu)
    rw [Function.update_of_ne huv]
    exact hS.2 u hu

/-- **Termination.** If no arc leaves the settled set, it contains every vertex reachable
from `s`. -/
theorem reach_subset {S : Set V} {δ : V → ℤ} (hS : Settled E w s S δ)
    (hclosed : ∀ x ∈ S, ∀ y, E x y → y ∈ S) {u : V} (hu : Reach E s u) : u ∈ S := by
  obtain ⟨f, j, hf, h0, rfl⟩ := hu
  induction j with
  | zero => rw [h0]; exact hS.1
  | succ j ih => exact hclosed _ (ih (fun i hi => hf i (by omega))) _ (hf j (by omega))

end Dijkstra
