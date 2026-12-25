/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Relation
import Mathlib.Tactic.Ring

/-!
# Local search with a list of pending sites

A local search changes a state at one site `v` at a time, by a rule `move v`, as long as some site
has a move. Each move lowers a potential, so the number of moves is at most the initial potential.
Looking through all sites for the next move would cost a factor of the number of sites. The
program `LocalSearch.run` keeps a list of pending sites instead. It takes a site off the list and
tests it. If the site has a move, the program makes it and puts back the sites `near v`, the only
ones that the move can have woken.

* `LocalSearch.move_run_eq_none`: started with every site on the list, the program ends in a state
  in which no site has a move.
* `LocalSearch.reflTransGen_run`: the final state is reached by moves.
* `LocalSearch.length_run_add_le`: if every list `near v` has at most `C` sites, the number of
  tests is at most the length of the list plus `C` times the potential.

So the number of tests is linear in the number of sites when `C` is a constant and the potential
is linear.
-/

/-- A local search on the states `S` with the sites `V`. -/
structure LocalSearch (S V : Type*) where
  /-- The move at a site, if it has one. -/
  move : V → S → Option S
  /-- The sites to test again after a move at a site. -/
  near : V → List V
  /-- The potential. -/
  pot : S → ℕ
  /-- A move lowers the potential. -/
  pot_lt : ∀ {v s t}, move v s = some t → pot t < pot s
  /-- The site of a move is tested again. -/
  self_mem : ∀ v, v ∈ near v
  /-- A move at `v` gives no move to a site outside `near v`. -/
  stuck : ∀ {v w s t}, move v s = some t → w ∉ near v → move w s = none → move w t = none

namespace LocalSearch

variable {S V : Type*} (P : LocalSearch S V)

/-- **The program**: it tests the first pending site, makes its move if there is one, and stops
when no site is pending. It returns the final state and the list of the tested sites. -/
def run (s : S) : List V → S × List V
  | [] => (s, [])
  | v :: q =>
    match h : P.move v s with
    | none => ((run s q).1, v :: (run s q).2)
    | some t =>
      have := P.pot_lt h
      ((run t (P.near v ++ q)).1, v :: (run t (P.near v ++ q)).2)
termination_by q => (P.pot s, q.length)

/-- **The final state is reached by moves.** -/
theorem reflTransGen_run (s : S) (q : List V) :
    Relation.ReflTransGen (fun s t => ∃ v, P.move v s = some t) s (P.run s q).1 := by
  fun_induction run P s q with
  | case1 => exact .refl
  | case2 s v q h ih => exact ih
  | case3 s v q t h _ ih => exact .head ⟨v, h⟩ ih

/-- **In the final state no site has a move**, if at the start every site with a move is
pending. -/
theorem move_run_eq_none (s : S) (q : List V) (hq : ∀ w ∉ q, P.move w s = none) (w : V) :
    P.move w (P.run s q).1 = none := by
  fun_induction run P s q with
  | case1 => exact hq w (by simp)
  | case2 s v q h ih =>
    refine ih fun w hw => ?_
    by_cases hwv : w = v
    · exact hwv ▸ h
    · exact hq w (by simp [hwv, hw])
  | case3 s v q t h _ ih =>
    refine ih fun w hw => ?_
    rw [List.mem_append, not_or] at hw
    have hwv : w ≠ v := fun e => hw.1 (e ▸ P.self_mem v)
    exact P.stuck h hw.1 (hq w (by simp [hwv, hw.2]))

/-- **The number of tests**: at most the number of pending sites, plus `C` for each unit of
potential that is lost. -/
theorem length_run_add_le {C : ℕ} (hC : ∀ v, (P.near v).length ≤ C) (s : S) (q : List V) :
    (P.run s q).2.length + C * P.pot (P.run s q).1 ≤ q.length + C * P.pot s := by
  fun_induction run P s q with
  | case1 => simp
  | case2 s v q h ih => simp only [List.length_cons]; omega
  | case3 s v q t h _ ih =>
    have h1 := Nat.mul_le_mul_left C (P.pot_lt h)
    have h2 := hC v
    rw [Nat.mul_succ] at h1
    simp only [List.length_cons, List.length_append] at ih ⊢
    omega

/-- **Started with all sites pending, the program makes at most `|V| + C pot` tests, and stops in
a state that is reached by moves and has none.** -/
theorem run_univ [Fintype V] {C : ℕ} (hC : ∀ v, (P.near v).length ≤ C) (s : S) :
    Relation.ReflTransGen (fun s t => ∃ v, P.move v s = some t) s
        (P.run s Finset.univ.toList).1 ∧
      (∀ w, P.move w (P.run s Finset.univ.toList).1 = none) ∧
      (P.run s Finset.univ.toList).2.length ≤ Fintype.card V + C * P.pot s := by
  refine ⟨P.reflTransGen_run _ _, P.move_run_eq_none _ _ (by simp), ?_⟩
  have := P.length_run_add_le hC s Finset.univ.toList
  rw [Finset.length_toList, Finset.card_univ] at this
  omega

end LocalSearch
