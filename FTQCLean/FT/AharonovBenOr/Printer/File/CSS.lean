/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Numbers.Printing.Installed
import FTQCLean.FT.AharonovBenOr.Gates.CSS.Complete

/-!
# Kraus entries of all ten native qubit instructions
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.CSSGates

noncomputable section

open PolynomialDensity FinitePrecision FinitePrecision.BitTime
open LevelReduction LevelReduction.CircuitCode

theorem unary_algebraic (g : Unary) : Algebraic (unary g).val := by
  cases g with
  | wait => exact Algebraic.one _
  | bitFlip => exact algebraic_perm _
  | phase => exact algebraic_axis true i_algebraic Complex.norm_I
  | hadamard => exact algebraic_hadamard

theorem binary_algebraic (g : Binary) : Algebraic (binary g).val := by
  cases g with
  | cnot | swap => exact algebraic_perm _
  | controlledPhase =>
    exact algebraic_axis (true, true) (isAlgebraic_one.neg) (by simp)

theorem algebraic_action (g : Gate) : Program.AlgebraicKraus g.action := by
  cases g with
  | single g => exact fun _ => (unary_algebraic g).reindex _
  | pair g => exact fun _ => (binary_algebraic g).reindex _
  | toffoli => exact fun _ => (algebraic_perm toffoli).reindex _
  | blank => exact fun _ => load_algebraic (Q := bit) (A := one) (fun _ => false)
  | discard => exact trace_algebraic _ _

theorem native_source : Source alphabet :=
  fun g => ⟨(bounded g).1, algebraic_action g⟩

end

end FTQCLean.AharonovBenOr.CSSGates
