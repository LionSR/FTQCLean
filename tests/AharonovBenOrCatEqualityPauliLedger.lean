/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Cat.EqualityPauliLedger

/-! # Exact phase and support regressions for the native comparison ledger -/

namespace FTQCLean.AharonovBenOr.Cat.Equality

private instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private def testEdges (_ : Fin 1) : Fin 3 × Fin 3 := (0, 1)

private def targetZ : Error (Fin 3) (Fin 1) 3 := GenPauli.Z (.inr 0)

private def targetX : Error (Fin 3) (Fin 1) 3 := GenPauli.X (.inr 0)

private def xThenZ : List (ComparePauli (Fin 3) (Fin 1) 3) :=
  [((0, false), targetX), ((0, true), targetZ)]

private def zThenX : List (ComparePauli (Fin 3) (Fin 1) 3) :=
  [((0, false), targetZ), ((0, true), targetX)]

example : (comparePauliFold 3 testEdges xThenZ 1).phase = 1 := by decide
example : (comparePauliFold 3 testEdges zThenX 1).phase = 0 := by decide
example : (comparePauliFold 3 testEdges zThenX 1).z (.inl 1) = 2 := by decide
example : (comparePauliFold 3 testEdges zThenX 1).z (.inl 2) = 0 := by decide
example : (comparePauliFold 3 testEdges zThenX 1).x (.inl 1) = 0 := by decide

private def catX : Error (Fin 3) (Fin 1) 3 := GenPauli.X (.inl 1)

private def catZ : Error (Fin 3) (Fin 1) 3 := GenPauli.Z (.inl 1)

private def leftFold : Error (Fin 3) (Fin 1) 3 :=
  comparePauliFold 3 testEdges [((0, true), catX), ((0, true), catZ)] 1

private def rightFold : Error (Fin 3) (Fin 1) 3 :=
  comparePauliFold 3 testEdges [((0, true), catZ), ((0, true), catX * targetX)] 1

-- The two histories occupy exactly the same packet locations.
example : leftFold.x = rightFold.x := by
  have h : ∀ i, leftFold.x i = rightFold.x i := by decide
  exact funext h
example : leftFold.z = rightFold.z := by
  have h : ∀ i, leftFold.z i = rightFold.z i := by decide
  exact funext h
example : leftFold.phase ≠ rightFold.phase := by decide

end FTQCLean.AharonovBenOr.Cat.Equality
