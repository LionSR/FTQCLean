/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.PolynomialMachineTrace
import FTQCLean.FT.AharonovBenOr.Compiler.Program.Environment

/-!
# Universal approximation on the requested data register

The extra field digit is internal. Both its preparation and its
release are charged to the implementing program.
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

attribute [local instance] prime17

local notation "Q₁" => ZMod 17
local notation "G₁₇" => polynomialAlphabet 17

variable [Fintype X] [DecidableEq X] (L : Layout (fieldPorts 17) X) [Occupied L]

include L in
omit [Fintype X] [DecidableEq X] in
theorem two_words : Nontrivial X := by
  obtain ⟨i⟩ := Occupied.site (L := L)
  refine ⟨L.unpack (fun _ => (0 : Q₁)), L.unpack (fun _ => (1 : Q₁)), fun h => ?_⟩
  exact (zero_ne_one : (0 : Q₁) ≠ 1) (congrFun (L.unpack.injective h) i)

theorem synthesize : Program.Synthesis G₁₇ L := by
  let := two_words L
  exact (extended_synthesis L).shrink (allocate L (cell 17)) (release L (cell 17))
    (basisInclusion_isIsometry (Function.Embedding.sectL X (origin (cell 17))))
    (allocate_channel L (cell 17)) (trace_channel L (cell 17)) (0 : Q₁)

theorem compile_unitary :
    ∃ w d : ℕ, 0 < w ∧ ∀ U : Matrix.unitaryGroup X ℂ,
      Program.Achieves G₁₇ L L w d (KrausFamily.single (U : Matrix X X ℂ)).map :=
  synthesize L

end

end FTQCLean.AharonovBenOr.PolynomialMachine
