/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.BlossomRunLength

/-!
# Edmonds' algorithm as an iterated step function

Gottesman L16911–16912 states without proof that Edmonds' algorithm runs in polynomial time,
`O(m³)` for `m` defects in its best general version. The algorithm is Algorithm 17.6 of the book,
formalized as the step relation `Edmonds.Blossom.Step`, whose runs are finite and end with a
maximum-weight matching (`Edmonds.Blossom.algorithm_correct`) after fewer than
`4 (n + 1)² (2 n + 1)` steps on `n` vertices (`Edmonds.Blossom.run_length_lt`).

This file makes the algorithm a function with a step counter: `Edmonds.Blossom.next` takes one
step of Algorithm 17.6 when one applies and leaves a terminal state unchanged, and
`Edmonds.Blossom.run E w r k` is the state after `k` iterations from step 1 with root `r`.

## Main statements

* `Edmonds.Blossom.exists_run_terminal`: the iteration reaches a terminal state after
  `k < 4 (n + 1)² (2 n + 1)` iterations, each of which is a step of Algorithm 17.6.
* `Edmonds.Blossom.run_correct`: after `4 (n + 1)² (2 n + 1)` iterations or more the matching is
  a maximum-weight matching, with a feasible dual in complementary slackness.
* `Edmonds.Blossom.runBound_le`: `4 (n + 1)² (2 n + 1) ≤ 48 n³` for `n ≥ 1`.

**Scope restriction (cost model):** the cost counted is the number of steps of Algorithm 17.6
(augment, grow a tree, shrink a blossom, expand a blossom, adjust the weights, start a new tree),
each charged one unit; the work inside one step (finding a tight edge, the least weight
adjustment, an odd cycle) is not charged, and `next` chooses its step from the relation rather
than computing it. So the cubic bound is a bound on steps of the algorithm on `n` vertices, not
on elementary operations. The book's `O(m³)` refers to the best implementation of the
algorithm (Gabow's), measured in elementary operations, which is not formalized here.
-/

namespace Edmonds

namespace Blossom

variable {V : Type*} [DecidableEq V] [Fintype V] {E : Finset (Sym2 V)} {w : Sym2 V → ℚ}

variable (E w) in
open Classical in
/-- One step of Algorithm 17.6 as a function: some step of the relation `Step E w` when one
applies, and the state itself when the state is terminal. -/
noncomputable def next (σ : State V) : State V :=
  if h : ∃ τ, Step E w σ τ then h.choose else σ

variable (E w) in
/-- The state after `k` iterations of `next` from step 1 of Algorithm 17.6 with root `r`
(Gottesman L16911–16912). -/
noncomputable def run (r : V) (k : ℕ) : State V :=
  (next E w)^[k] (init E w r)

omit [Fintype V] in
theorem next_eq_of_terminal {σ : State V} (h : ∀ τ, ¬ Step E w σ τ) : next E w σ = σ := by
  rw [next, dite_eq_right fun ⟨τ, hτ⟩ ↦ h τ hτ]

omit [Fintype V] in
theorem step_next {σ : State V} (h : ∃ τ, Step E w σ τ) : Step E w σ (next E w σ) := by
  rw [next, dite_eq_left h]
  exact h.choose_spec

theorem run_succ (r : V) (k : ℕ) : run E w r (k + 1) = next E w (run E w r k) :=
  Function.iterate_succ_apply' _ _ _

/-- Every iterate is reached from step 1 by steps of Algorithm 17.6. -/
theorem reachable_run (r : V) (k : ℕ) :
    Relation.ReflTransGen (Step E w) (init E w r) (run E w r k) := by
  induction k with
  | zero => exact .refl
  | succ k ih =>
    rw [run_succ]
    by_cases h : ∃ τ, Step E w (run E w r k) τ
    · exact ih.tail (step_next h)
    · rw [next_eq_of_terminal fun τ hτ ↦ h ⟨τ, hτ⟩]
      exact ih

/-- Once a terminal state is reached, the iteration stays there. -/
theorem run_eq_of_terminal {r : V} {k : ℕ} (h : ∀ τ, ¬ Step E w (run E w r k) τ) {j : ℕ}
    (hj : k ≤ j) : run E w r j = run E w r k := by
  induction j, hj using Nat.le_induction with
  | base => rfl
  | succ j _ ih => rw [run_succ, ih, next_eq_of_terminal h]

/-- **The iteration stops within a cubic number of steps** (Gottesman L16911–16912): from step
1, the iteration of `next` reaches a terminal state after `k < 4 (n + 1)² (2 n + 1)` iterations,
`n = |V|`, each of which is a step of Algorithm 17.6. -/
theorem exists_run_terminal (hE : Loopless E) (r : V) :
    ∃ k < 4 * (Fintype.card V + 1) ^ 2 * (2 * Fintype.card V + 1),
      (∀ i < k, Step E w (run E w r i) (run E w r (i + 1))) ∧
        ∀ τ, ¬ Step E w (run E w r k) τ := by
  classical
  have hex : ∃ k, ∀ τ, ¬ Step E w (run E w r k) τ := by
    by_contra hne
    push Not at hne
    exact (algorithm_correct hE r).1
      ⟨run E w r, rfl, fun n ↦ by rw [run_succ]; exact step_next (hne n)⟩
  have hsteps : ∀ i < Nat.find hex, Step E w (run E w r i) (run E w r (i + 1)) := by
    intro i hi
    have h := Nat.find_min hex hi
    push Not at h
    rw [run_succ]
    exact step_next h
  exact ⟨Nat.find hex, run_length_lt hE r (run E w r) rfl hsteps, hsteps, Nat.find_spec hex⟩

/-- **Edmonds' algorithm as a function returns a maximum-weight matching** (Gottesman
L16911–16912 and Algorithm 17.6): after `k ≥ 4 (n + 1)² (2 n + 1)` iterations of `next` from step
1, the matching is a maximum-weight matching, certified by feasible vertex and blossom weights in
complementary slackness with it. -/
theorem run_correct (hE : Loopless E) (r : V) {k : ℕ}
    (hk : 4 * (Fintype.card V + 1) ^ 2 * (2 * Fintype.card V + 1) ≤ k) :
    IsMaxWeight E w (run E w r k).M ∧ (run E w r k).dual.Feasible E w ∧
      (run E w r k).dual.Slack w (run E w r k).M := by
  obtain ⟨j, hj, -, hterm⟩ := exists_run_terminal (w := w) hE r
  have h := (algorithm_correct hE r).2.2 _ (reachable_run r j) hterm
  rw [run_eq_of_terminal hterm (hj.le.trans hk)]
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- The step bound is cubic: `4 (n + 1)² (2 n + 1) ≤ 48 n³` for `n ≥ 1`. -/
theorem runBound_le {n : ℕ} (hn : 1 ≤ n) : 4 * (n + 1) ^ 2 * (2 * n + 1) ≤ 48 * n ^ 3 := by
  calc 4 * (n + 1) ^ 2 * (2 * n + 1) ≤ 4 * (2 * n) ^ 2 * (3 * n) := by gcongr <;> omega
    _ = 48 * n ^ 3 := by ring

end Blossom

end Edmonds
