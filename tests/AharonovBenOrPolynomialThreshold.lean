/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Threshold.Threshold
import FTQCLean.FT.AharonovBenOr.Gadget.Rectangle.SUMThreshold

/-!
# Recursive operation of the thirteen-site polynomial library

The implementation has no recovery or recipe parameter. Both the
charged input example and the arbitrary source family quantify over
the actual compiled set of physical occurrences.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {A B C D E F Q X Y Z : Ports}

open PhysicalClock TwoBlockSumBoundary TwoBlockSumBoundary.PolynomialFrame
open TwoBlockSumBoundary.PolynomialFrame.Thirteen PolynomialMachine

attribute [local instance] Thirteen.prime

local notation "Q₁₇" => fieldPorts 17
local notation "G₁" => polynomialAlphabet 17
local notation "Sites" => positionsOf (Fin 13)

example : 0 < Thirteen.rate := Thirteen.rate_pos

example : Thirteen.recipes.LocalRule frame.nativeBoundary 1 := Thirteen.reduction

example : Thirteen.recipes.Schedule frame.machineTime Thirteen.scripts.capacity :=
  frame.library_schedule positive radius Thirteen.single

example : Repair comparison frame.repairStage := (frame.repair_stage positive radius).2.2.2.2

example {A} (h : frame.physicalRepair.act 0 A) :
    ∃ L, A = frame.encodeWord * L := frame.physical_repair_reset h

example {a b A B} (ha : frame.physicalRepair.act a A) (hb : frame.physicalRepair.act b B)
    (hn : a + b ≤ 1) : frame.Handoff b (B * A) :=
  frame.two_repair_handoff radius ha hb hn

example : Moves frame.physicalRaise 1 frame.encodeWord frame.highEncoding :=
  frame.physical_raise_moves (by decide)

example : Moves frame.physicalToffoli 1 frame.tripleCode
    (frame.tripleCode * ReversibleArithmetic.forwardMatrix (tripleAdd 17)) :=
  frame.toffoli_moves (by decide)

example (U : Space Q₁₇ one one) :
    (1 : Act (words Sites Q₁₇) one one) ∉
      frame.nativeBoundary.through (Clean one) (Clean one) U :=
  frame.raw_delay_excluded positive U

private def loadThenRotate : Net G₁ Bool start one :=
  (Net.gate (G := G₁) false (Sum.inr Extra.blank)).thenDo
    (Net.gate (G := G₁) true (Sum.inr (Extra.fourier 1)))

private theorem numbered : loadThenRotate.Numbered := by
  constructor
  · change [false, true].Nodup
    decide
  intro j
  change j ∈ [false, true]
  cases j <;> decide

private theorem kept : retains loadThenRotate := by
  constructor
  · intro h
    cases h
  intro h
  cases h

example {ε : ℝ} (hε : 0 < ε) :
    let r := depth 1 loadThenRotate.events.length ε
    recipes.Accurate comparison r loadThenRotate (fun x => x ()) Thirteen.rate ε :=
  (retained_threshold loadThenRotate kept numbered ⟨trivial, trivial⟩
    (fun x => x ()) hε).2.2.2

example : ¬ retains (Net.gate (G := G₁) () (Sum.inr Extra.discard)) :=
  fun h => h rfl

example {J O : Type} [Fintype J] [DecidableEq J] [Fintype O] [DecidableEq O]
    (v : Net G₁ J start B) (hv : retains v) (hn : v.Numbered) (ht : v.Timed)
    (read : Wire B Q₁₇ → O) {ε : ℝ} (hε : 0 < ε) :
    let r := depth 1 v.events.length ε
    recipes.Overhead frame.machineTime scripts.capacity 1 ε r v ∧
      Fintype.card (recipes.Occurrence r v) = (recipes.compile r v).events.length ∧
      recipes.Accurate comparison r v read Thirteen.rate ε :=
  (retained_threshold v hv hn ht read hε).2

end

end FTQCLean.AharonovBenOr.LevelReduction
