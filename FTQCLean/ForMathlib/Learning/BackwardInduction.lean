/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Max
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Kuhn's theorem: backward induction in finite perfect-information games

A finite game tree (`BackwardInduction.Tree N`) is either a leaf with payoffs `u : N → ℝ`, or a
node where player `i` chooses one of finitely many (at least one) subtrees. A strategy profile
(`Strat t`) fixes a choice at every node of `t`, and determines an outcome. A deviation by
player `p` (`Dev p s s'`) may change `p`'s choices anywhere but nobody else's.

* `BackwardInduction.nash_of_oneShot` (**one-shot deviation principle**): if at every node the
  mover's choice is optimal given the continuation play (`OneShot s`), then no player can gain
  by any deviation, in the whole game and — since `OneShot` is inherited by subgames — in every
  subgame: the profile is a **subgame perfect equilibrium**.
* `BackwardInduction.exists_oneShot` (**Kuhn 1953**): backward induction (choosing at each node a
  child whose continuation outcome is best for the mover) produces such a profile; so every finite
  game of perfect information has a subgame perfect equilibrium in pure strategies.
* `BackwardInduction.zermelo`: in a two-player game with payoffs `± 1` that are zero-sum, one of
  the players can guarantee a win against every strategy of the other (**Zermelo 1913**).

## References

* E. Zermelo, *Über eine Anwendung der Mengenlehre auf die Theorie des Schachspiels* (1913).
* H. W. Kuhn, *Extensive games and the problem of information* (1953).
-/

namespace BackwardInduction

variable {N : Type*}

/-- A finite game tree with payoffs in `N → ℝ`. -/
inductive Tree (N : Type*) where
  | leaf (u : N → ℝ) : Tree N
  | node (i : N) (k : ℕ) (c : Fin (k + 1) → Tree N) : Tree N

/-- A pure strategy profile on a tree: a choice at every node. -/
inductive Strat : Tree N → Type _ where
  | leaf (u : N → ℝ) : Strat (Tree.leaf u)
  | node (i : N) (k : ℕ) (c : Fin (k + 1) → Tree N) (a : Fin (k + 1))
      (s : ∀ j, Strat (c j)) : Strat (Tree.node i k c)

/-- The outcome of a profile. -/
def Strat.outcome : {t : Tree N} → Strat t → N → ℝ
  | _, .leaf u => u
  | _, .node _ _ _ a s => (s a).outcome

/-- `s'` differs from `s` only in the choices of player `p`. -/
inductive Dev (p : N) : {t : Tree N} → Strat t → Strat t → Prop where
  | leaf (u : N → ℝ) : Dev p (.leaf u) (.leaf u)
  | node_self (k : ℕ) (c : Fin (k + 1) → Tree N) (a a' : Fin (k + 1)) (s s' : ∀ j, Strat (c j))
      (h : ∀ j, Dev p (s j) (s' j)) : Dev p (.node p k c a s) (.node p k c a' s')
  | node_other (i : N) (hi : i ≠ p) (k : ℕ) (c : Fin (k + 1) → Tree N) (a : Fin (k + 1))
      (s s' : ∀ j, Strat (c j)) (h : ∀ j, Dev p (s j) (s' j)) :
      Dev p (.node i k c a s) (.node i k c a s')

/-- At every node the mover's choice is optimal given the continuation play. -/
def OneShot : {t : Tree N} → Strat t → Prop
  | _, .leaf _ => True
  | _, .node i _ _ a s => (∀ j, OneShot (s j)) ∧ ∀ j, (s j).outcome i ≤ (s a).outcome i

/-- **One-shot deviation principle.** A profile with no profitable one-shot deviation admits no
profitable deviation at all. -/
theorem nash_of_oneShot (p : N) : ∀ {t : Tree N} {s s' : Strat t}, OneShot s → Dev p s s' →
    s'.outcome p ≤ s.outcome p := by
  intro t s s' hs hd
  induction hd with
  | leaf u => exact le_rfl
  | node_self k c a a' s s' h ih =>
    obtain ⟨hsub, hopt⟩ := hs
    exact (ih a' (hsub a')).trans (hopt a')
  | node_other i hi k c a s s' h ih =>
    obtain ⟨hsub, -⟩ := hs
    exact ih a (hsub a)

/-- **Kuhn's theorem.** Backward induction yields a profile with no profitable one-shot
deviation, hence a subgame perfect equilibrium. -/
theorem exists_oneShot : ∀ t : Tree N, ∃ s : Strat t, OneShot s
  | .leaf u => ⟨.leaf u, trivial⟩
  | .node i k c => by
    choose s hs using fun j => exists_oneShot (c j)
    obtain ⟨a, -, ha⟩ := Finset.exists_max_image Finset.univ (fun j => (s j).outcome i)
      Finset.univ_nonempty
    exact ⟨.node i k c a s, hs, fun j => ha j (Finset.mem_univ j)⟩

/-- `OneShot` is inherited by the subgames. -/
theorem OneShot.sub {i : N} {k : ℕ} {c : Fin (k + 1) → Tree N} {a : Fin (k + 1)}
    {s : ∀ j, Strat (c j)} (h : OneShot (Strat.node i k c a s)) (j : Fin (k + 1)) :
    OneShot (s j) := h.1 j

/-! ### Zermelo's theorem -/

/-- In a two-player game whose payoffs are `(1, -1)` or `(-1, 1)` at every leaf, one player has a
strategy profile with which she wins against every deviation of the opponent. -/
theorem zermelo (t : Tree Bool) (hzs : ∀ s : Strat t, s.outcome false = -s.outcome true)
    (hpm : ∀ s : Strat t, s.outcome true = 1 ∨ s.outcome true = -1) :
    ∃ (p : Bool) (s : Strat t), ∀ s', Dev (!p) s s' → s'.outcome p = 1 := by
  obtain ⟨s, hs⟩ := exists_oneShot t
  rcases hpm s with h1 | h1
  · refine ⟨true, s, fun s' hd => ?_⟩
    have hle := nash_of_oneShot false hs hd
    have e1 := hzs s
    have e2 := hzs s'
    rcases hpm s' with h2 | h2
    · exact h2
    · rw [e1, e2, h1, h2] at hle; linarith
  · refine ⟨false, s, fun s' hd => ?_⟩
    have hle := nash_of_oneShot true hs hd
    have e1 := hzs s
    have e2 := hzs s'
    rcases hpm s' with h2 | h2
    · rw [h1, h2] at hle; linarith
    · rw [e2, h2]; norm_num

end BackwardInduction
