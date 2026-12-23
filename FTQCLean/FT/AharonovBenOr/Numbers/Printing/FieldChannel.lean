/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Numbers.Printing.Dilation
import FTQCLean.FT.AharonovBenOr.Numbers.Computable.Dilation
import FTQCLean.FT.AharonovBenOr.Numbers.Algebraic.Machine
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.PolynomialMachineChannel

/-!
# Printing a mixed operation into the installed field-17 library
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.PolynomialMachine

noncomputable section

open LevelReduction ReversibleArithmetic TwoBlockSumBoundary.PolynomialFrame
open FinitePrecision CircuitCode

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

theorem print_poly_unitary [Occupied L] : PolyUnitaries G₁₇ L := by
  let := two_words L
  obtain ⟨w, B, hw, _⟩ := effective_builder L
  have h := print_poly_unitaries B hw (algebraic_gates X).poly
  let j := Function.Embedding.sectL X (origin (cell 17))
  exact h.shrink (allocate L (cell 17)) (release L (cell 17))
    (basisInclusion_isIsometry j) (allocate_channel L (cell 17)) (trace_channel L (cell 17))
    (Program.algebraic_inclusion _).polynomial (0 : Q₁)

theorem print_poly_channel (K : KrausFamily X Y) (hk : K.IsTP)
    (ha : Program.PolyKraus K) : Generates G₁₇ L M K.map := by
  classical
  let : Nonempty X := ⟨origin L⟩
  let E := registers 17 (Option K.Index)
  let hm := rightOccupied L E
  let hn := rightOccupied M (L.pair E)
  obtain ⟨j⟩ := environment_code L K.Index
  have hb : (basisInclusion (inset L M E))ᴴ * basisInclusion (inset L M E) = 1 :=
    basisInclusion_isIsometry _
  exact (print_poly_unitary (M.pair (L.pair E))).dilate (enter L M E) (returnWork M (L.pair E))
    hb ((enter_exact L M E).line.channel hb) (return_channel M (L.pair E)) K hk
    (Program.algebraic_inclusion _).polynomial ha j

theorem print_unitary [Occupied L] : Unitaries G₁₇ L :=
  fun U h => print_poly_unitary L U h.polynomial

theorem print_channel (K : KrausFamily X Y) (hk : K.IsTP)
    (ha : Program.AlgebraicKraus K) : Generates G₁₇ L M K.map :=
  print_poly_channel L M K hk ha.poly

end

end FTQCLean.AharonovBenOr.PolynomialMachine
