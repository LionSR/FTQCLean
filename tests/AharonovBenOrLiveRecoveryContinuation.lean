/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Paired.LiveRecoveryContinuation

/-! The early extraction checks use the union of the actual shared columns. -/

open FTQCLean.AharonovBenOr.RecoveryFaultSets

private def masks : RecoveryMasks (Fin 4) := ⟨{1}, ∅, {2}, ∅⟩

-- The old residual and new SUM touch the same column. The old column
-- enters the dit radius once; the phase check sees its extra extraction column.
example : masks.InputFits (({0} : Finset (Fin 4)) ∪ {0}) 2 3 := by
  constructor <;> decide

-- Replacing the second hit with a genuinely fresh column exceeds the dit radius.
example : ¬ masks.InputFits (({0} : Finset (Fin 4)) ∪ {3}) 2 3 := by
  intro h
  exact (by decide : ¬ (({0} : Finset (Fin 4)) ∪ {3} ∪ masks.ditExtract).card ≤ 2) h.dit

-- Even with no new SUM column, the later phase extraction cannot use the dit budget.
example : ¬ masks.InputFits ({0} : Finset (Fin 4)) 2 2 := by
  intro h
  exact (by decide : ¬ (({0} : Finset (Fin 4)) ∪ masks.beforePhaseTail).card ≤ 2) h.phase
