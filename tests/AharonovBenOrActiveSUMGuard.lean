/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi

/-! # Exact seven-dit guard for the last active extraction SUM -/

open scoped BigOperators

namespace FTQCLean.AharonovBenOr.ActiveSUMGuard

abbrev Data := Fin 7 → ZMod 11
abbrev Input := Data × (Fin 7 → Data)

/-- A clean final SUM. The full schedule can place the pair (6,6) last. -/
def cleanLast (v : Input) : Input :=
  (v.1, Function.update v.2 6 (Function.update (v.2 6) 6 (v.2 6 6 + v.1 6)))

/-- The fault applies a unitary shift to the data *after* the clean
controlled addition, within that same two-wire gate replacement. -/
def noisyLast (v : Input) : Input :=
  let w := cleanLast v
  (Function.update w.1 6 (w.1 6 + 1), w.2)

/-- The fault is inside the SUM gate; it cannot change the already
updated target wire, or any of the other report wires. -/
theorem reports_unchanged (v : Input) : (noisyLast v).2 = (cleanLast v).2 :=
  rfl

/-- On seven consecutive nonzero evaluation nodes, every quadratic
word has vanishing third difference at the last four nodes. -/
def thirdDifference (v : Data) : ZMod 11 := v 6 - 3 * v 5 + 3 * v 4 - v 3

def quadratic (a b c : ZMod 11) (i : Fin 7) : ZMod 11 :=
  let x : ZMod 11 := (i.val + 1 : ℕ)
  a + b * x + c * x ^ 2

theorem thirdDifference_quadratic (a b c : ZMod 11) :
    thirdDifference (quadratic a b c) = 0 := by
  change (a + b * 7 + c * 7 ^ 2) - 3 * (a + b * 6 + c * 6 ^ 2) +
    3 * (a + b * 5 + c * 5 ^ 2) - (a + b * 4 + c * 4 ^ 2) = 0
  ring

/-- A unit residue on the final wire sends the entire evaluation
space to a disjoint affine coset, not just one zero-codeword example. -/
theorem shiftedThirdDifference (v : Data) :
    thirdDifference (Function.update v 6 (v 6 + 1)) = thirdDifference v + 1 := by
  have h56 : (5 : Fin 7) ≠ 6 := by decide
  have h46 : (4 : Fin 7) ≠ 6 := by decide
  have h36 : (3 : Fin 7) ≠ 6 := by decide
  simp only [thirdDifference, Function.update_self, Function.update_of_ne h56,
    Function.update_of_ne h46, Function.update_of_ne h36]
  ring

/-- Even allowing all incoming errors removed by a radius-correct
tail, the one site shift inserted at the terminal extraction survives. -/
theorem noisyCorrectedWord (a b c : ZMod 11) (e : Data) (targets : Fin 7 → Data) :
    let v : Input := (quadratic a b c + e, targets)
    (fun i => (noisyLast v).1 i - e i) =
      Function.update (quadratic a b c) 6 (quadratic a b c 6 + 1) := by
  intro v
  funext i
  by_cases hi : i = 6
  · subst i
    simp only [v, noisyLast, cleanLast, Function.update_self, Pi.add_apply]
    ring
  · simp only [v, noisyLast, cleanLast, Function.update_of_ne hi, Pi.add_apply,
      add_sub_cancel_right]

theorem corrected_not_quadratic (a b c a' b' c' : ZMod 11)
    (e : Data) (targets : Fin 7 → Data) :
    (fun i => (noisyLast (quadratic a b c + e, targets)).1 i - e i) ≠
      quadratic a' b' c' := by
  intro h
  have hh := congrArg thirdDifference ((noisyCorrectedWord a b c e targets).symm.trans h)
  rw [shiftedThirdDifference, thirdDifference_quadratic, thirdDifference_quadratic, zero_add] at hh
  exact (by decide : (1 : ZMod 11) ≠ 0) hh

/-- The fault applies to a full schedule, not just an unidentified
two-wire update. Every report/data pair is visited exactly once. -/
def visits : List (Fin 7 × Fin 7) :=
  (List.finRange 7).flatMap fun r => (List.finRange 7).map fun i => (r, i)

theorem visits_exact :
    visits.Nodup ∧ (∀ r : Fin 7 × Fin 7, r ∈ visits) ∧ visits.getLast? = some (6, 6) := by
  decide

/-- A bare label adjoint contracts with an encoded bra supported on
third difference zero. Any coherent residual state supported on
third difference one is annihilated, at every live reference
coordinate. This is a support statement, not a phase-averaging step. -/
theorem bareDecode_zero {R S : Type} [Semiring S]
    (bra : Data → S) (v : R × Data → S) (r : R)
    (hbra : ∀ x, thirdDifference x ≠ 0 → bra x = 0)
    (hv : ∀ x, thirdDifference x ≠ 1 → v (r, x) = 0) :
    (∑ x : Data, bra x * v (r, x)) = 0 := by
  apply Finset.sum_eq_zero
  intro x _
  by_cases hx : thirdDifference x = 0
  · have hn : thirdDifference x ≠ 1 := by rw [hx]; decide
    rw [hv x hn, mul_zero]
  · rw [hbra x hx, zero_mul]

end FTQCLean.AharonovBenOr.ActiveSUMGuard
