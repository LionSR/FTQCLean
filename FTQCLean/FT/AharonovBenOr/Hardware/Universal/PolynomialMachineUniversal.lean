/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.PolynomialMachineGenerator
import FTQCLean.FT.AharonovBenOr.Compiler.Program.Synthesis

/-!
# Synthesis from the installed polynomial machinery

The required gate set is derived from the actual local alphabet,
including fresh preparations and trace. The extra digit is still
an exposed port at this stage.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.PolynomialMachine

open LevelReduction ReversibleArithmetic TwoBlockSumBoundary.PolynomialFrame

noncomputable section

variable {p : ℕ} [Fact p.Prime] {I J X Y Z : Type}

local notation "κ" => ZMod p
local notation "Σp" => fieldPorts p
local notation "G₁" => polynomialAlphabet p
local notation "C₁" => cell p
local notation "∅ₚ" => vacuum p
local notation "Wₚ" => registers p

open PolynomialDensity

attribute [local instance] prime17
local notation "Q₁" => ZMod 17
local notation "G₁₇" => polynomialAlphabet 17
local notation "XQ" => X × ZMod 17
local notation "UQ" => Matrix.unitaryGroup (X × ZMod 17) ℂ
local notation "MQ" => Matrix (X × ZMod 17) (X × ZMod 17) ℂ

variable [Fintype X] [DecidableEq X] (L : Layout (fieldPorts 17) X) [Occupied L]
local notation "Wide" => L.pair (cell 17)

theorem extended_synthesis [Nontrivial X] : Program.Synthesis G₁₇ Wide := by
  have h : Program.Available G₁₇ Wide (insert 1 (gates X)) := by
    rintro v (rfl | hv)
    · exact ⟨hold Wide, (hold_exact Wide).line⟩
    exact generator_line L v hv
  exact h.synthesis gates_finite gates_universal

end

end FTQCLean.AharonovBenOr.PolynomialMachine
