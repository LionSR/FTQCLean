/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.PolynomialMachineEnvironment
import FTQCLean.FT.AharonovBenOr.Compiler.Program.EnvironmentSize

/-!
# A polylogarithmic source compiler for any finite channel

The constants depend only on the two data layouts. There is no
gate-set assumption on the source channel, and no bound on the
number of Kraus operators in its presentation.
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
local notation "F₁" => fieldPorts 17

variable (L : Layout (fieldPorts 17) X) (M : Layout (fieldPorts 17) Y)

variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

theorem compile_channel :
    ∃ w d : ℕ, 0 < w ∧ ∀ T : KrausFamily X Y, T.IsTP →
      Program.Achieves G₁₇ L M w d T.map := by
  let E := registers 17 (Option (Y × X))
  let hx : Nonempty X := ⟨origin L⟩
  let hm := rightOccupied L E
  let hn := rightOccupied M (L.pair E)
  let P := enter L M E
  let R := returnWork M (L.pair E)
  obtain ⟨w, d, hw, hh⟩ := (synthesize (M.pair (L.pair E))).dilate P R
  refine ⟨w, d, hw, fun K hk => ?_⟩
  obtain ⟨T, ht, he, ⟨i⟩⟩ := Program.bounded_environment K hk
  obtain ⟨j⟩ := environment_code L (Y × X)
  have ha : (basisInclusion (inset L M E))ᴴ * basisInclusion (inset L M E) = 1 :=
    basisInclusion_isIsometry _
  obtain ⟨U, hu⟩ := Program.realizes_environment P R ha
    ((enter_exact L M E).line.channel ha)
    (return_channel M (L.pair E)) T ht (i.trans j)
  rw [← he, ← hu]
  exact hh U

end

end FTQCLean.AharonovBenOr.PolynomialMachine
