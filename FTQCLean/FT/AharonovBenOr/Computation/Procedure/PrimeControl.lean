/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Procedure.Control
import FTQCLean.FT.AharonovBenOr.Gates.Prime.Hardware
import FTQCLean.FT.AharonovBenOr.Density.Polynomial.Exchange
import FTQCLean.FT.AharonovBenOr.Network.Induction.Monomial
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Program.Focus

/-!
# One printed SUM instruction is an exact logical-input control
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open TwoBlockSumBoundary TwoBlockSumBoundary.PolynomialFrame
open ReversibleArithmetic PolynomialDensity Target

namespace PrimeInput

def shift (p : ℕ) [Fact p.Prime] (a : fieldPorts p) : Matrix.unitaryGroup (fieldPorts p) ℂ :=
  show Matrix.unitaryGroup (ZMod p) ℂ from permutation (Equiv.addRight (FieldGate.letter a))

theorem sum_matrix (p : ℕ) [Fact p.Prime] :
    forwardMatrix (FieldGate.adder p) = controlled (shift p) := by
  ext x y
  rw [PolynomialMachine.fwd, controlled, Matrix.of_apply]
  by_cases h : x none = y none
  · rw [ite_eq_left h]
    let t := Equiv.addRight (FieldGate.letter (y none))
    change _ = forwardMatrix t (FieldGate.letter (x (some ()))) (FieldGate.letter (y (some ())))
    rw [PolynomialMachine.fwd]
    apply if_congr _ rfl rfl
    rw [← (twoBasis (fieldPorts p)).injective.eq_iff]
    change (x none, x (some ())) = (y none, t (FieldGate.letter (y (some ())))) ↔ _
    exact ⟨fun e => congrArg Prod.snd e, fun e => Prod.ext h e⟩
  have he : x ≠ FieldGate.adder p y := fun e => h (congrArg (fun u => u none) e)
  rw [ite_eq_right h, ite_eq_right he]

def printedSum (p : ℕ) [Fact p.Prime] : Control (PrimeGates.printed p).clocked where
  shift := shift p
  circuit := Net.gate (G := (PrimeGates.printed p).clocked) ()
    (some ⟨Sum.inl ⟨true, .plus⟩, trivial⟩)
  timed := trivial
  channel := by
    intro M
    change (KrausFamily.single (forwardMatrix (FieldGate.adder p))).map
      (1 * M * (1 : Act (fieldPorts p) two two)ᴴ) = _
    rw [KrausFamily.map_single, sum_matrix, Matrix.conjTranspose_one,
      Matrix.one_mul, Matrix.mul_one]

end PrimeInput

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
