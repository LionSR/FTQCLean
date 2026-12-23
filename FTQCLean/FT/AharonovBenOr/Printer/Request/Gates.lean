/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Numbers.Printing.Installed
import FTQCLean.FT.AharonovBenOr.Numbers.Printing.ComputableLibrary
import FTQCLean.FT.AharonovBenOr.Gates.CSS.Complete

/-!
# Computable descriptions of every elementary CSS and prime-field instruction
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

open FinitePrecision
open PolynomialDensity

theorem printed_prime_entries (p : ℕ) [Fact p.Prime] :
    PolySource (PrimeGates.printed p) := by
  intro g
  exact (source_polynomial p).poly g.val

theorem printed_prime_finite (p : ℕ) [Fact p.Prime] :
    Finite (PrimeGates.printed p).Symbol :=
  inferInstanceAs (Finite {g // PrimeGates.listed (p := p) g})

open CSSGates

theorem css_single (s : Unary) : Algebraic (unary s).val := by
  cases s with
  | wait => exact Algebraic.one Bool
  | bitFlip => exact algebraic_perm _
  | phase => exact algebraic_axis true i_algebraic Complex.norm_I
  | hadamard => exact algebraic_hadamard

theorem css_pair (s : Binary) : Algebraic (binary s).val := by
  cases s with
  | cnot | swap => exact algebraic_perm _
  | controlledPhase =>
    exact algebraic_axis (true, true) (IsAlgebraic.neg isAlgebraic_one) (by simp)

theorem css_step {N : Type} [Fintype N] [DecidableEq N]
    (d : Layout CSSGates.bit N) (u : Matrix.unitaryGroup N ℂ)
    (h : Algebraic u.val) : Program.AlgebraicKraus (Gate.step d u) :=
  fun _ => h.reindex d.unpack

theorem printed_css_entries : PolySource CSSGates.alphabet := by
  apply Source.poly
  intro g
  refine ⟨(CSSGates.bounded g).1, ?_⟩
  change Program.AlgebraicKraus (Gate.action g)
  change CSSGates.Gate at g
  cases g with
  | single s => exact css_step cell (unary s) (css_single s)
  | pair s => exact css_step duo (binary s) (css_pair s)
  | toffoli => exact css_step triple _ (algebraic_perm CSSGates.toffoli)
  | blank => exact fun _ => load_algebraic (Q := CSSGates.bit) (A := one) (fun _ => false)
  | discard => exact trace_algebraic _ _

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
