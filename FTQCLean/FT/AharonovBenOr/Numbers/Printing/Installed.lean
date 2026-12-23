/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Numbers.Printing.Source
import FTQCLean.FT.AharonovBenOr.Numbers.Algebraic.Prime
import FTQCLean.FT.AharonovBenOr.Numbers.Algebraic.CSS

/-!
# The exact installed polynomial alphabet admits algebraic descriptions
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision FinitePrecision.BitTime
open Turing

variable {Q A B C D : Ports} {G H : Alphabet Q} {I J E F : Type}
    {m n w t d : ℕ}

open ReversibleArithmetic PolynomialMachine TwoBlockSumBoundary.PolynomialFrame

variable {p : ℕ} [Fact p.Prime]

theorem forward_algebraic {X : Type} [DecidableEq X] (e : Equiv.Perm X) :
    Algebraic (forwardMatrix e) := by
  intro i j
  rw [LevelReduction.forward_entry]
  split
  · exact isAlgebraic_one
  exact isAlgebraic_zero

theorem field_algebraic {b : Bool} (g : FieldGate p b) : Algebraic g.matrix := by
  cases g with
  | idle => exact Algebraic.one _
  | shift | scale | plus | minus | reflect | swap => exact forward_algebraic _
  | phase a => exact algebraic_diag (v := FieldGate.linear a) (fun _ => algebraic_character _)
  | coupled a =>
    exact algebraic_diag (v := FieldGate.quadratic a) (fun _ => algebraic_character _)

theorem extra_algebraic (g : Extra p) : Program.AlgebraicKraus g.operation := by
  cases g with
  | fourier a =>
    exact fun _ i j => algebraic_weighted a (oneBasis (fieldPorts p) i)
      (oneBasis (fieldPorts p) j)
  | toffoli => exact fun _ => forward_algebraic (productShift p)
  | blank => exact fun _ => load_algebraic (Q := fieldPorts p) (A := one) (fun _ => (0 : ZMod p))
  | discard => exact trace_algebraic _ _

theorem source_polynomial (p : ℕ) [Fact p.Prime] : Source (polynomialAlphabet p) := by
  intro g
  refine ⟨polynomial_used g, ?_⟩
  rcases g with ⟨_, g⟩ | g
  · exact fun _ => field_algebraic g
  exact extra_algebraic g

theorem theorem7_prime (hp : 3 < p) :
    Efficient (polynomialAlphabet p) (Target.alphabet (PrimeGates.presentation p)) :=
  theorem7_algebraic (source_polynomial p) (PrimeGates.valid hp)
    PrimeGates.algebraic_presentation

theorem theorem7_css {K : Alphabet CSSGates.bit} [Finite K.Symbol] (hk : Source K) :
    Efficient K (Target.alphabet CSSGates.presentation) :=
  theorem7_algebraic hk CSSGates.presentation_valid CSSGates.algebraic_presentation

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
