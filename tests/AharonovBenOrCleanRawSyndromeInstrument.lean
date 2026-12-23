/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.CleanRawSyndromeInstrument
import Mathlib.Data.ZMod.Basic

/-! Complete clean raw report, coherence, and complementary-code syndrome regressions. -/

open FTQCLean.AharonovBenOr.CleanRawSyndromeInstrument
open scoped BigOperators Matrix

private def second : ZMod 2 × ZMod 2 →+ ZMod 2 where
  toFun := Prod.snd
  map_zero' := rfl
  map_add' _ _ := rfl

private def rawOK (i : Fin 2) : ZMod 2 × ZMod 2 := (i.val, 1)
private def rawBad (i : Fin 2) : ZMod 2 × ZMod 2 := (0, i.val)

-- Private words can differ while giving the same report. The joint coherence
-- here includes different untouched reference coordinates.
example (ρ : Matrix ((ZMod 2 × ZMod 2) × Fin 2) ((ZMod 2 × ZMod 2) × Fin 2) ℂ) :
    branch second 1 rawOK ρ ((0, 1), 0) ((1, 1), 1) = ρ ((0, 1), 0) ((1, 1), 1) := by
  simp [branch, rawMultiplier_eq, rawOK, second]

example (ρ : Matrix ((ZMod 2 × ZMod 2) × Fin 2) ((ZMod 2 × ZMod 2) × Fin 2) ℂ) :
    branch second 1 rawBad ρ = 0 := by
  apply incompatible_branch (b := 0) (b' := 1)
  decide

example (c : ℂ) (ρ : Matrix ((ZMod 2 × ZMod 2) × Fin 2) ((ZMod 2 × ZMod 2) × Fin 2) ℂ) :
    branch second c rawOK ρ ((0, 1), 0) ((1, 0), 1) = 0 := by
  apply branch_support _ _ _ _ 0
  exact Or.inr (by decide)

private def w : Fin 7 → ZMod 11 := ![9, 1, 3, 7, 3, 1, 9]

private def check11 (x : Fin 7 → ZMod 11) : ZMod 11 × ZMod 11 :=
  (∑ i, w i * x i, ∑ i, (i.val + 1 : ℕ) * w i * x i)

-- Two distinct minimum-weight candidates have the same rejected syndrome.
-- This tests the finite syndrome arithmetic, not the compiled reserve swap.
example : check11 ![6, 1, 0, 0, 0, 0, 0] = (0, 1) := by decide
example : check11 ![0, 0, 0, 0, 0, 10, 5] = (0, 1) := by decide

example (i : Fin 7) (a : ZMod 11) :
    check11 (Function.update (fun _ => 0) i a) ≠ (0, 1) := by
  have h : ∀ (i : Fin 7) (a : ZMod 11),
      check11 (Function.update (fun _ => 0) i a) ≠ (0, 1) := by decide
  exact h i a
