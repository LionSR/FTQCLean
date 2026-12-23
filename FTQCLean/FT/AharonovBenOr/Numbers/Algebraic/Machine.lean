/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Numbers.Algebraic.Fourier
import FTQCLean.FT.AharonovBenOr.Numbers.Algebraic.Timed
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.PolynomialMachineUniversal

/-!
# The installed connected polynomial library has a timed instruction compiler
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.PolynomialMachine

noncomputable section

open LevelReduction ReversibleArithmetic TwoBlockSumBoundary.PolynomialFrame
open FinitePrecision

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

theorem effective_builder [Nontrivial X] :
    ∃ (w : ℕ) (B : Program.Builder G₁₇ Wide (PolynomialDensity.gates X) w),
      0 < w ∧ B.Effective := by
  have h : Program.Available G₁₇ Wide (insert 1 (PolynomialDensity.gates X)) := by
    rintro v (rfl | hv)
    · exact ⟨hold Wide, (hold_exact Wide).line⟩
    exact generator_line L v hv
  obtain ⟨w, hw, ⟨B⟩⟩ := h.builder gates_finite gates_universal
  exact ⟨w, B, hw, B.timed_algebraic (algebraic_gates X)⟩

end

end FTQCLean.AharonovBenOr.PolynomialMachine
