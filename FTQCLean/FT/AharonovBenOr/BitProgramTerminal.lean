/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Computability.TuringMachine.Computable

/-!
# Halting configurations are unique independently of any time bound
-/

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

variable {E : Type}

open StateTransition

theorem terminal_unique {f : E → Option E} {x y z : E}
    (h : EvalsTo f x (some y)) (g : EvalsTo f x (some z))
    (hy : f y = none) (hz : f z = none) : y = z := by
  let step (a : Option E) := a.bind f
  have aux (a b : E) (p : EvalsTo f x (some a)) (q : EvalsTo f x (some b))
      (ha : f a = none) (hle : p.steps ≤ q.steps) : a = b := by
    have hp : step^[p.steps] (some x) = some a := p.evals_in_steps
    have hq : step^[q.steps] (some x) = some b := q.evals_in_steps
    rw [← Nat.sub_add_cancel hle, Function.iterate_add_apply, hp] at hq
    generalize q.steps - p.steps = i at hq
    cases i with
    | zero => exact Option.some.inj hq
    | succ i =>
      have hn (j : ℕ) : step^[j] none = none := by
        induction j with
        | zero => rfl
        | succ j ih => rw [Function.iterate_succ_apply', ih]; rfl
      have hs : step (some a) = none := ha
      rw [Function.iterate_succ_apply, hs, hn] at hq
      cases hq
  rcases le_total h.steps g.steps with hl | hl
  · exact aux y z h g hy hl
  exact (aux z y g h hz hl).symm

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
