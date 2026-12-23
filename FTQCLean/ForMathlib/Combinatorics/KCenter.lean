/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Farthest-first traversal is a 2-approximation for `k`-center

Let `X` be a finite metric space. **Farthest-first traversal** (Gonzalez) picks an
arbitrary first center `x₀` and then repeatedly adds a point farthest from the centers chosen so
far. After `n + 1` steps it has a set `S n` of at most `n + 1` centers.

* `KCenter.farthest_first`: if some set `O` of at most `n + 1` points covers `X` within radius
  `ρ`, then every point is within distance `2ρ` of `S n` (so the greedy radius is at most twice
  the optimal `(n+1)`-center radius).
* `KCenter.exists_center`: the same with an explicit nearest center in `S n`.

The proof: the `n + 1` greedy centers together with a farthest remaining point are `n + 2` points
pairwise at distance at least the greedy radius `R`; two of them share an optimal center, so
`R ≤ 2ρ`.

## References

* T. F. Gonzalez, *Clustering to minimize the maximum intercluster distance*,
  Theoret. Comput. Sci. 38 (1985).
* D. S. Hochbaum, D. B. Shmoys, *A best possible heuristic for the k-center problem*,
  Math. Oper. Res. 10 (1985).
-/

open Metric Finset

namespace KCenter

/-- A point maximising `f`. -/
noncomputable def far {X : Type*} [Finite X] [Nonempty X] (f : X → ℝ) : X :=
  (Finite.exists_max f).choose

lemma le_far {X : Type*} [Finite X] [Nonempty X] (f : X → ℝ) (x : X) : f x ≤ f (far f) :=
  (Finite.exists_max f).choose_spec x

variable {X : Type*} [MetricSpace X] [Finite X] [DecidableEq X]

/-- The greedy center sets: `S 0 = {x₀}` and `S (n+1)` adds a point farthest from `S n`. -/
noncomputable def S (x₀ : X) : ℕ → Finset X
  | 0 => {x₀}
  | n + 1 =>
    haveI : Nonempty X := ⟨x₀⟩
    insert (far fun x => infDist x (S x₀ n : Set X)) (S x₀ n)

/-- The `n`-th greedy center. -/
noncomputable def c (x₀ : X) : ℕ → X
  | 0 => x₀
  | n + 1 =>
    haveI : Nonempty X := ⟨x₀⟩
    far fun x => infDist x (S x₀ n : Set X)

variable (x₀ : X)

lemma S_succ (n : ℕ) : S x₀ (n + 1) = insert (c x₀ (n + 1)) (S x₀ n) := rfl

lemma S_mono {m n : ℕ} (h : m ≤ n) : S x₀ m ⊆ S x₀ n := by
  induction h with
  | refl => exact subset_rfl
  | step _ ih => exact ih.trans (by rw [S_succ]; exact subset_insert _ _)

lemma c_mem {i n : ℕ} (h : i ≤ n) : c x₀ i ∈ S x₀ n := by
  refine S_mono x₀ h ?_
  cases i with
  | zero => exact mem_singleton_self _
  | succ i => rw [S_succ]; exact mem_insert_self _ _

lemma S_nonempty (n : ℕ) : (S x₀ n : Set X).Nonempty :=
  ⟨c x₀ 0, c_mem x₀ (Nat.zero_le n)⟩

lemma card_S_le (n : ℕ) : (S x₀ n).card ≤ n + 1 := by
  induction n with
  | zero => simp [S]
  | succ n ih => rw [S_succ]; exact (card_insert_le _ _).trans (by omega)

/-- `c (n+1)` maximises the distance to `S n`. -/
lemma infDist_le_c (n : ℕ) (x : X) :
    infDist x (S x₀ n : Set X) ≤ infDist (c x₀ (n + 1)) (S x₀ n : Set X) :=
  haveI : Nonempty X := ⟨x₀⟩
  le_far (fun y => infDist y (S x₀ n : Set X)) x

/-- The separation property: earlier greedy centers are at distance at least the current greedy
radius from later ones. -/
lemma sep {i j n : ℕ} (hij : i < j) (hjn : j ≤ n) (x : X) :
    infDist x (S x₀ n : Set X) ≤ dist (c x₀ i) (c x₀ j) := by
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  calc infDist x (S x₀ n : Set X) ≤ infDist x (S x₀ j : Set X) :=
        infDist_le_infDist_of_subset (by exact_mod_cast S_mono x₀ (by omega)) (S_nonempty x₀ j)
    _ ≤ infDist (c x₀ (j + 1)) (S x₀ j : Set X) := infDist_le_c x₀ j x
    _ ≤ dist (c x₀ (j + 1)) (c x₀ i) := infDist_le_dist_of_mem (by
        exact_mod_cast c_mem x₀ (by omega))
    _ = dist (c x₀ i) (c x₀ (j + 1)) := dist_comm _ _

/-- **Gonzalez's theorem.** If `O` has at most `n + 1` points and every point is within `ρ` of
`O`, then every point is within `2ρ` of the greedy center set `S n`. -/
theorem farthest_first (n : ℕ) {O : Finset X} (hO : O.card ≤ n + 1) {ρ : ℝ}
    (hcov : ∀ x, ∃ o ∈ O, dist x o ≤ ρ) (x : X) :
    infDist x (S x₀ n : Set X) ≤ 2 * ρ := by
  have : Nonempty X := ⟨x₀⟩
  set xs := far fun y => infDist y (S x₀ n : Set X) with hxs
  set R := infDist xs (S x₀ n : Set X) with hR
  refine le_trans (le_far (fun y => infDist y (S x₀ n : Set X)) x) ?_
  change R ≤ 2 * ρ
  by_contra hlt
  replace hlt := not_le.mp hlt
  -- the `n + 2` points
  let p : Fin (n + 2) → X := fun i => if i.val ≤ n then c x₀ i.val else xs
  have hp : ∀ i j : Fin (n + 2), i ≠ j → R ≤ dist (p i) (p j) := by
    have key : ∀ i j : Fin (n + 2), i.val < j.val → R ≤ dist (p i) (p j) := by
      intro i j hij
      have hi : i.val ≤ n := by omega
      simp only [p, hi, ↓reduceIte]
      by_cases hj : j.val ≤ n
      · simp only [hj, ↓reduceIte]
        exact sep x₀ hij hj xs
      · simp only [hj, ↓reduceIte]
        rw [dist_comm]
        exact infDist_le_dist_of_mem (by exact_mod_cast c_mem x₀ hi)
    intro i j hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · exact key i j h
    · rw [dist_comm]; exact key j i h
  let f : Fin (n + 2) → O := fun i => ⟨(hcov (p i)).choose, (hcov (p i)).choose_spec.1⟩
  obtain ⟨i, j, hne, hfij⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp; omega)
  have hi := (hcov (p i)).choose_spec.2
  have hj := (hcov (p j)).choose_spec.2
  have heq : (hcov (p i)).choose = (hcov (p j)).choose := congrArg Subtype.val hfij
  have htri := dist_triangle_right (p i) (p j) (hcov (p i)).choose
  rw [heq] at hi htri
  have := hp i j hne
  linarith

/-- The greedy center set `S n` covers within `2ρ` explicitly. -/
theorem exists_center (n : ℕ) {O : Finset X} (hO : O.card ≤ n + 1) {ρ : ℝ}
    (hcov : ∀ x, ∃ o ∈ O, dist x o ≤ ρ) (x : X) :
    ∃ y ∈ S x₀ n, dist x y ≤ 2 * ρ := by
  obtain ⟨y, hy, hd⟩ := (S x₀ n).finite_toSet.isCompact.exists_infDist_eq_dist
    (S_nonempty x₀ n) x
  exact ⟨y, hy, hd ▸ farthest_first x₀ n hO hcov x⟩

end KCenter
