/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.PhaseSUMCompleteness

/-! Regression checks for placed extraction replacements. -/

open Matrix
open FTQCLean.AharonovBenOr
open FTQCLean.AharonovBenOr.FactoryPhaseSUMCompleteness
open JointExtractionFault

namespace FTQCLean.Tests.FactoryPhaseSUMCompleteness

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

private def cut : Cut (Fin 2) := ⟨[], 0, 1, []⟩

private abbrev Basis := Input (Fin 2) 2

private def allEntries : Matrix (Ports cut 2) (Ports cut 2) ℂ := Matrix.of fun _ _ => 1

-- The two original ports really can change in a single replacement.
example :
    sumPort cut allEntries (0 : Basis)
      (Pi.single (none, 1) 1 + Pi.single (some 0, 1) 1) = 1 := by
  rw [sumPort_apply, ite_eq_left]
  · rfl
  · intro s hs
    have h₁ : s ≠ (none, 1) := fun h => hs (by simp [h, cut, Cut.ports])
    have h₂ : s ≠ (some 0, 1) := fun h => hs (by simp [h, cut, Cut.ports])
    simp [h₁, h₂]

-- A different report wire is a spectator, even if it is at the same coordinate.
example :
    sumPort cut allEntries (0 : Basis) (Pi.single (some 1, 1) 1) = 0 := by
  rw [sumPort_apply, ite_eq_right]
  intro h
  have hh := h (some 1, 1) (by decide)
  simp at hh

-- The identity replacement is normalized on the whole extraction register.
example : sumPort cut (1 : Matrix (Ports cut 2) (Ports cut 2) ℂ) = 1 := map_one _

end FTQCLean.Tests.FactoryPhaseSUMCompleteness
