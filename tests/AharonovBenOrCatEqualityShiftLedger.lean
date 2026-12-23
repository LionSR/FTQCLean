/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Cat.EqualityShiftLedger
import Mathlib.Tactic.FinCases

/-! Regression controls for the native cat comparator shift ledger. -/

namespace FTQCLean.AharonovBenOr.Cat.Equality

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private def chain : Addresses (Fin 3) (Fin 2) :=
  fun e => (e.castSucc, e.succ)

private def w : Candidate (Fin 3) 5 := fun i => if i = 1 then 1 else 0
private def zeroState : CatCompareState 5 (Fin 3) (Fin 2) := (w, 0)
private abbrev Steps := List ((Fin 2 × Bool) × (ZMod 5 × ZMod 5))
private def ideal : Steps := (comparisonSteps [0, 1]).map fun b => (b, 0, 0)
private def masked : Steps :=
  [((0, false), 0, 4), ((0, true), 0, 0),
    ((1, false), 0, 1), ((1, true), 0, 0)]

example : runNativeCompareX 5 chain ideal (split 5 zeroState) (.inr 0) = 1 := by
  decide

example : runNativeCompareX 5 chain ideal (split 5 zeroState) (.inr 1) = 4 := by
  decide

-- Two scratch shifts erase both discrepancies without repairing the word.
example (e : Fin 2) : runNativeCompareX 5 chain masked (split 5 zeroState) (.inr e) = 0 := by
  fin_cases e <;> decide

example : runNativeCompareX 5 chain masked (split 5 zeroState) (.inl 1) = 1 := by
  decide

private def repeated : Steps :=
  [((0, false), 2, 1), ((0, false), 4, 3), ((0, true), 0, 1)]

-- Reusing an address does not coalesce independent shifts in the ledger.
example : runNativeCompareX 5 chain repeated (split 5 zeroState) (.inl 0) = 1 := by
  decide

example : runNativeCompareX 5 chain repeated (split 5 zeroState) (.inr 0) = 4 := by
  decide

example (z : CatCompareState 5 (Fin 3) (Fin 2)) :
    runNativeCompareX 5 chain repeated (split 5 z) (.inl 2) = z.1 2 := by
  rw [runNativeCompareX_cat]
  have h : (repeated.map fun v =>
      if (2 : Fin 3) = (compareCell chain v.1).control then v.2.1 else 0).sum = 0 := by
    decide
  rw [h, add_zero]

end FTQCLean.AharonovBenOr.Cat.Equality
