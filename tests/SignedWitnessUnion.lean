/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.Location.SignedWitnessUnion
import Mathlib.Data.Matrix.Basic

/-! Exact shared-occurrence regressions for signed fault-path resummation. -/

open Finset
open FTQCLean.SignedExpansion

private def abc : Finset (Fin 4) := {0, 1, 2}
private def bcd : Finset (Fin 4) := {1, 2, 3}
private def witnesses : List (Finset (Fin 4)) := [abc, bcd]

example : witnessCoefficients witnesses abc = 1 ∧ witnessCoefficients witnesses bcd = 1 := by
  decide

-- Shared positions are idempotent: the cross term has degree four, not six.
example : witnessCoefficients witnesses univ = -1 := by decide

example : witnessCoefficients [abc, abc] abc = 1 := by decide

private def exactTerm (F : Finset (Fin 4)) : ℤ :=
  (if F ⊆ abc then (-1) ^ (abc.card - F.card) * 10 else 0) +
  (if F ⊆ bcd then (-1) ^ (bcd.card - F.card) * 10 else 0) -
    (-1) ^ (4 - F.card)

-- The inclusive values, in units of 1/10000, respect the ε = 1/10
-- bounds for those supports. A negative intersection is not a mass.
example : inclusiveTerm exactTerm abc = 10 ∧ inclusiveTerm exactTerm bcd = 10 ∧
    inclusiveTerm exactTerm univ = -1 := by decide

example : ∀ F : Finset (Fin 4), (inclusiveTerm exactTerm F).natAbs * 10 ^ F.card ≤ 10000 := by
  decide

-- 21/10000 exceeds the stochastic witness sum 20/10000.
example : badOperator exactTerm witnesses = 21 ∧ 20 < badOperator exactTerm witnesses := by
  decide

private def raise : Matrix (Fin 2) (Fin 2) ℤ := fun i j =>
  if i = 0 ∧ j = 1 then 1 else 0
private def lower : Matrix (Fin 2) (Fin 2) ℤ := fun i j =>
  if i = 1 ∧ j = 0 then 1 else 0

-- Reordering the same two marked matrices would flip this entry.
example :
    (MultilinearMap.mkPiAlgebraFin ℤ 2 (Matrix (Fin 2) (Fin 2) ℤ)
      (fun i => if i = 0 then raise else lower)) 0 0 = 1 := by
  rw [MultilinearMap.mkPiAlgebraFin_apply]
  decide

example :
    (MultilinearMap.mkPiAlgebraFin ℤ 2 (Matrix (Fin 2) (Fin 2) ℤ)
      (fun i => if i = 0 then lower else raise)) 0 0 = 0 := by
  rw [MultilinearMap.mkPiAlgebraFin_apply]
  decide
