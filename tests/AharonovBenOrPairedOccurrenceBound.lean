/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Paired.OccurrenceBound

/-! # Regressions for the original-location budget -/

open Finset
open FTQCLean.AharonovBenOr
open FTQCLean.AharonovBenOr.RecoveryFaultSets

private def ownsThree : Fin 3 ↪ Fin 4 :=
  ⟨fun i => ⟨i.val, by omega⟩, fun _ _ h => Fin.ext (congrArg (fun t : Fin 4 => t.val) h)⟩

private def columnsAt (i : Fin 3) : Finset (Fin 3) := if i.val ≤ 1 then {0} else {1}

/-- Two original occurrences hitting the same column have one
coordinate of damage; an unowned position adds none. -/
example : OccurrenceCover.columns ownsThree columnsAt {0, 1, 3} = {0} := by decide

/-- Adding a distinct column crosses a one-column budget. -/
example : (OccurrenceCover.columns ownsThree columnsAt {0, 1, 2, 3}).card = 2 := by decide

private def oldNew (i : Fin 2) : RecoveryMasks (Fin 3) :=
  if i = 0 then ⟨{0}, ∅, ∅, {2}⟩ else ⟨∅, {0}, {1}, {2}⟩

/-- Both unions deduplicate columns across native stages, but only
the terminal union sees the late tail. -/
example : (RecoveryMasks.ofOccurrences oldNew univ).beforePhaseTail = {0, 1} ∧
    (RecoveryMasks.ofOccurrences oldNew univ).terminal = {0, 1, 2} := by decide

example : (RecoveryMasks.ofOccurrences oldNew univ).InputFits ∅ 1 2 := by
  constructor <;> decide

example : ¬ (RecoveryMasks.ofOccurrences oldNew univ).InputFits ∅ 1 1 := by
  intro h
  have hn : ¬ ((∅ ∪ (RecoveryMasks.ofOccurrences oldNew univ).beforePhaseTail).card ≤ 1) := by
    decide
  exact hn h.phase
