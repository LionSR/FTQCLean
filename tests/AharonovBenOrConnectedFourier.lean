/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Library.Blank
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Program.ShiftTest
import FTQCLean.FT.AharonovBenOr.Gadget.Rectangle.PolynomialHighPhase
import FTQCLean.FT.AharonovBenOr.Gadget.Rectangle.PolynomialRecursion

/-!
# Thirteen-site private correction tests

All hardware branches and input columns are universally quantified.
The load takes no auxiliary resource as a premise. Both negative
tests are about individual implementations.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {A B C D E F Q X Y Z : Ports}

open TwoBlockSumBoundary TwoBlockSumBoundary.PolynomialFrame PhysicalClock
open TwoBlockSumBoundary.PolynomialFrame.Thirteen PolynomialMachine

attribute [local instance] Thirteen.prime

local notation "G₁" => polynomialAlphabet 17
local notation "Sites" => positionsOf (Fin 13)
local notation "Wd" => Fin 13 → ZMod 17

private theorem room : 0 < frame.budget := by rw [Thirteen.single]; decide

example : frame.blankStage.Timed ∧ frame.blankStage.events.Nodup :=
  ⟨(frame.blank_stage positive room).2.1, (frame.blank_stage positive room).1⟩

example : Procedure (frame.polynomialCoding positive room)
    (alphabetSpace G₁ (Sum.inr Extra.blank)) frame.blankStage :=
  (frame.blank_stage positive room).2.2.2.2

example (c : (ZMod 17)ˣ) : (frame.fourierStage c).Timed ∧
    (frame.fourierStage c).ticks = (frame.physicalFourier c).time ∧
    (frame.fourierStage c).space = (frame.physicalFourier c).space :=
  ⟨(frame.fourier_stage positive room c).2.1, (frame.fourier_stage positive room c).2.2.1,
    (frame.fourier_stage positive room c).2.2.2.1⟩

example (c : (ZMod 17)ˣ) (a : Fin (frame.physicalFourier c).size → Bool)
    (ha : tally a ≤ 1) : Stage.spread (frame.polynomialCoding positive room)
    (frame.fourierStage c) a (alphabetSpace G₁ (Sum.inr (Extra.fourier c))) :=
  (frame.fourier_stage positive room c).2.2.2.2 a ha

example (c : (ZMod 17)ˣ) : Carries (frame.polynomialCoding positive room)
    (frame.fourierStage c) (alphabetSpace G₁ (Sum.inr (Extra.fourier c))) :=
  frame.fourier_carries positive room c (Script.place_forget _ _)

example (r : Wd) (hr : r ∈ reedSolomon frame.points (2 * frame.degree + 1)) :
    decided frame.transferDecision r * rows frame.transferInput r =
      frame.transferScale • frame.encodeWord :=
  frame.transfer_record hr

example (z : ℂ) : rows frame.transferInput (fun _ => 1) ≠ z • frame.encodeWord :=
  frame.transfer_needs_shift z

example (D : Fin 13 → ZMod 17 → ZMod 17 → ℂ) :
    ¬ frame.HighPhase (-1) D 1 :=
  frame.high_phase_impossible positive (neg_ne_zero.mpr one_ne_zero) D one_ne_zero

end

end FTQCLean.AharonovBenOr.LevelReduction
