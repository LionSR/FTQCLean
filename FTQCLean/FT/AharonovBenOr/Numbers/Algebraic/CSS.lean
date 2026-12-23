/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Numbers.Algebraic.Target
import FTQCLean.FT.AharonovBenOr.Gates.CSS.TheoremEleven

/-!
# Algebraic generation of the five-qubit CSS instruction addresses
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.CSSGates

noncomputable section

open PolynomialDensity
open ClosedSubgroupTangent

local notation "U₁" => Matrix.unitaryGroup Bool ℂ
local notation "U₂" => Matrix.unitaryGroup (Bool × Bool) ℂ
local notation "U₃" => Matrix.unitaryGroup ((Bool × Bool) × Bool) ℂ

open FinitePrecision FinitePrecision.BitTime

theorem algebraic_hadamard : Algebraic hadamard := by
  have h : IsAlgebraic ℤ Complex.invSqrtTwo := by
    apply IsAlgebraic.of_pow (show 0 < 2 by decide)
    rw [pow_two, Complex.invSqrtTwo_mul_self]
    exact half_algebraic
  intro i j
  rw [hadamard, Matrix.of_apply]
  split
  · exact h.neg
  exact h

theorem algebraic_seed (s : Seed) : Algebraic (matrix s).val := by
  cases s with
  | rotate => exact algebraic_perm _
  | flip => exact algebraic_perm _
  | toffoli => exact algebraic_perm _
  | hadamards =>
    exact algebraic_tensor (algebraic_tensor algebraic_hadamard algebraic_hadamard)
      algebraic_hadamard
  | phase =>
    exact algebraic_tensor (Algebraic.one Pair)
      (algebraic_axis true i_algebraic Complex.norm_I)

theorem algebraic_presentation : AlgebraicSet presentation.letters :=
  (algebraic_generators (f := matrix) algebraic_seed).relabeling _

theorem algebraic_five : AlgebraicSet five := algebraic_presentation.placed

theorem theorem8_css :
    ∃ (m : ℕ) (A : Fin m → Matrix.unitaryGroup (Fin 5 → Bool) ℂ) (B f : ℕ),
      Compiles five A B f :=
  theorem8_algebraic five_universal algebraic_five

end

end FTQCLean.AharonovBenOr.CSSGates
