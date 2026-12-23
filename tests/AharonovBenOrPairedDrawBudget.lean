/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Paired.DrawBudget

/-! # Regressions for draw-dependent recovery masks -/

open Finset
open FTQCLean.AharonovBenOr.RecoveryFaultSets

private def shared : RecoveryMasks (Fin 3) := ⟨{0}, ∅, ∅, {1, 2}⟩
private def distinct : RecoveryMasks (Fin 3) := ⟨{1}, ∅, ∅, {0, 2}⟩

/-- An older fault and a new fault in one column use one unit of
headroom. The latest tail does not consume early correction budget. -/
example : shared.InputFits {0} 1 1 := by
  constructor <;> decide

example : ¬ distinct.InputFits {0} 1 1 := by
  intro h
  have hn : ¬ (({0} ∪ distinct.ditExtract).card ≤ 1) := by decide
  exact hn h.dit

example : shared.terminal.card = 3 := by decide

/-- Despite equal incoming and terminal cardinalities, the actual
overlap determines whether the early response can be certified. -/
example : shared.terminal = distinct.terminal := by decide
