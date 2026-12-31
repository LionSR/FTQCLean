/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Readout.QuantumOutput
import FTQCLean.FT.AharonovBenOr.Gadget.Native.SUMHistories

/-! The labeled output distinguishes errors invisible to the erased marginal. -/

open Matrix
open scoped BigOperators
open FTQCLean.AharonovBenOr.TwoBlockSumBoundary

namespace FTQCLean.Tests.AharonovBenOr.ReadoutCQOutput

private def enumeration : Fin 2 ≃ Unit × Fin 2 where
  toFun j := ((), j)
  invFun x := x.2
  left_inv _ := rfl
  right_inv := by rintro ⟨⟨⟩, j⟩; rfl

private def tagged (label : Fin 2) (j : Fin 2) : Matrix Unit Unit ℂ :=
  fun _ _ => if j = label then 1 else 0

/-- Loss of the classical register would hide this output error. -/
example : (∑ j, tagged 0 j) = ∑ j, tagged 1 j := by
  ext u v
  simp [tagged]

example : readoutCQ enumeration (tagged 0) 0 0 = 1 ∧
    readoutCQ enumeration (tagged 1) 0 0 = 0 := by
  simp [readoutCQ, blockDiagonal, enumeration, tagged]

local instance primeEleven : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- At logical output (3,8) the ideal reference is the input
slice (3,5), not the unchanged second coordinate. -/
example (ψ : Unit × (ZMod 11 × ZMod 11) → ℂ) :
    sumLabels ψ ((), 3, 8) = ψ ((), 3, 5) := by
  change ψ ((), 3, (8 : ZMod 11) - 3) = _
  rw [show (8 : ZMod 11) - 3 = 5 by decide]

end FTQCLean.Tests.AharonovBenOr.ReadoutCQOutput
