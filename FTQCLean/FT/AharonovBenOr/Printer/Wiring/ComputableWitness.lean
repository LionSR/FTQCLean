/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.ComputableCoin
import FTQCLean.FT.AharonovBenOr.Numbers.Computable.Liouville
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.ComputableSeven

/-!
# A genuinely transcendental finite universal source, and its compiler
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.GateNames

noncomputable section

open Turing StateTransition FinitePrecision.BitTime

variable {α β L J : Type} {n m k : ℕ}

open LevelReduction FinitePrecision CircuitCode

def parameterL := Real.log (liouvilleNumber 2)

theorem bias_formula :
    (bias parameterL : ℂ) = (1 + (liouvilleNumber 2 : ℂ))⁻¹ := by
  have ht : 0 < liouvilleNumber 2 := by
    rw [← LiouvilleNumber.partialSum_add_remainder (show (1 : ℝ) < 2 by norm_num) 0]
    apply add_pos _ (LiouvilleNumber.remainder_pos (by norm_num) _)
    norm_num [LiouvilleNumber.partialSum]
  rw [bias, parameterL, Real.exp_log ht, Complex.ofReal_inv, Complex.ofReal_add,
    Complex.ofReal_one]

theorem bias_poly : PolyNumber (bias parameterL : ℂ) := by
  rw [bias_formula]
  exact (PolyNumber.one.add liouville_poly).inv

theorem bias_transcendental : ¬IsAlgebraic ℤ (bias parameterL : ℂ) := by
  rw [bias_formula]
  intro h
  have he := h.inv.sub isAlgebraic_one
  rw [inv_inv, add_sub_cancel_left] at he
  exact liouville_transcendental he

abbrev exampleSource := withCoin parameterL

theorem measured_transcendental :
    Transcendental ℤ (Entrance.expected (toss parameterL) high id low) := by
  rw [toss_probability]
  exact fun h => bias_transcendental (cast_algebraic.mpr h)

theorem example_compiled : exampleSource.Valid ∧ exampleSource.letters.Finite ∧
    PolySet exampleSource.letters ∧ ¬AlgebraicSet exampleSource.letters ∧
    Efficient (Target.source exampleSource) (Target.alphabet CSSGates.presentation) :=
  ⟨withCoin_valid _, withCoin_finite _, coin_poly bias_poly,
    coin_not_algebraic bias_transcendental,
    theorem7_universal_polytime (withCoin_valid _) (withCoin_finite _) (coin_poly bias_poly)
      CSSGates.presentation_valid CSSGates.algebraic_presentation.poly⟩

end

end FTQCLean.AharonovBenOr.GateNames
