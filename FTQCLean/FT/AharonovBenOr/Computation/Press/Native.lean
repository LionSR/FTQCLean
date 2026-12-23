/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Press.Compilation
import FTQCLean.FT.AharonovBenOr.Computation.Printer.RequestLetters

/-!
# The supplied alphabet also admits polynomial-time source descriptions
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Press

open Stored CircuitCode FinitePrecision.BitTime

variable {x : Q} {ε μ : ℝ} {W : Target.SetUp Q}

open Target Program FinitePrecision

theorem poly_clocked (hw : W.Valid) (hp : PolySet W.letters) :
    PolySource (Target.alphabet W).clocked := by
  apply PolySource.clocked
  intro g
  refine ⟨(clocked_arity hw (some g)).1, ?_⟩
  change PolyKraus (Instruction.operation g)
  cases g with
  | apply u => exact fun _ => hp _ u.property
  | wait => exact fun _ => (Algebraic.one _).polynomial
  | fresh => exact fun _ => (load_algebraic (A := one) (Q := Q) (fun _ => W.blank)).polynomial
  | discard => exact (trace_algebraic Q one).poly

end Press

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
