/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.CharacterSyndromeFrame
import Mathlib.Data.ZMod.Basic

/-! A two-character table with exact normalization and distinct report sectors. -/

open FTQCLean.AharonovBenOr.CharacterSyndromeFrame
open scoped Matrix

private def v (r j : ZMod 2) : ℂ := if r = 1 ∧ j = 1 then -1 else 1

private theorem zCases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have h : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  exact h a


private theorem one_add_one_mod : (1 : ZMod 2) + 1 = 0 := by decide

private def binary : CharacterTable (ZMod 2) where
  value := v
  value_add := by
    intro r s j
    rcases zCases r with rfl | rfl <;> rcases zCases s with rfl | rfl <;>
      rcases zCases j with rfl | rfl <;> simp [v, one_add_one_mod]
  value_unit := by
    intro r j
    rcases zCases r with rfl | rfl <;> rcases zCases j with rfl | rfl <;>
      simp [v]
  separates := by
    intro i j h
    refine ⟨1, ?_⟩
    rcases zCases i with rfl | rfl <;> rcases zCases j with rfl | rfl <;>
      first | exact (h rfl).elim | norm_num [v]

example : binary.fourier 1 1 = -CharacterTable.scale (ZMod 2) := by
  norm_num [CharacterTable.fourier, binary, v]

example : binary.fourier 0 1 = CharacterTable.scale (ZMod 2) := by
  norm_num [CharacterTable.fourier, binary, v]

private abbrev E := Equiv.refl (Fin 2 × (Fin 2 × ZMod 2))

example : (partialFrame E binary).matrix (E (1, 0, 0)) (E (1, 1, 0)) = 0 := by
  rw [partialFrame_entry]
  norm_num

example : (partialFrame E binary).matrix (E (1, 0, 1)) (E (1, 0, 1)) =
    -CharacterTable.scale (ZMod 2) := by
  rw [partialFrame_entry]
  norm_num [CharacterTable.fourier, binary, v]

example : binary.fourierᴴ * binary.fourier = 1 := binary.fourier_adjoint_mul
