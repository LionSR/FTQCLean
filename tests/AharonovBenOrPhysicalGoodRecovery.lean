/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Paired.GoodRecovery

/-! Regression checks for physical masks with incoming errors. -/

namespace FTQCLean.AharonovBenOr.RecoveryFaultSets

open JointExtractionFault JointPhaseExtractionFault

private def repeatedLane : RecoveryMasks (Fin 2) :=
  ⟨{0}, {0}, {0}, {0}⟩

private def lateLane : RecoveryMasks (Fin 2) :=
  ⟨{0}, {0}, {0}, {1}⟩

private def otherLane : DitWord (Fin 2) 3 :=
  fun i => if i = 1 then 1 else 0

example : repeatedLane.Good (0 : DitWord (Fin 2) 3) 0 1 1 := by
  apply (RecoveryMasks.good_zero_iff repeatedLane 1 1).2
  decide

example : ¬ lateLane.Good (0 : DitWord (Fin 2) 3) 0 1 1 := by
  intro h
  have hh := (RecoveryMasks.good_zero_iff lateLane 1 1).1 h
  exact (by decide : ¬ lateLane.terminal.card ≤ min 1 1) hh

example : ¬ repeatedLane.Good (0 : DitWord (Fin 2) 3) otherLane 1 1 := by
  intro h
  have hh := h.phase
  rw [phaseBudget_eq_card_union] at hh
  exact (by decide : ¬ (wordSupport otherLane ∪ repeatedLane.beforePhaseTail).card ≤ 1) hh

example (v w : Bool × DitWord (Fin 2) 3 → ℂ) :
    jointPair (dataWeyl otherLane otherLane v) (dataWeyl otherLane otherLane w) = jointPair v w :=
  dataWeyl_jointPair otherLane otherLane v w

end FTQCLean.AharonovBenOr.RecoveryFaultSets
