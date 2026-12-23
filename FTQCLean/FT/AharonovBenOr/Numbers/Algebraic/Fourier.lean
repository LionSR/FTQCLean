/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Numbers.Algebraic.Placement

/-!
# Algebraicity of the installed field characters and Fourier matrices
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.FinitePrecision

noncomputable section

open PolynomialDensity BitTime

variable {p : ℕ} [Fact p.Prime]

theorem algebraic_character (x : ZMod p) : IsAlgebraic ℤ (QuditPauli.phaseChar p x) := by
  apply IsAlgebraic.of_pow (Nat.Prime.pos (Fact.out : Nat.Prime p))
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
    AddChar.map_zero_eq_one]
  exact isAlgebraic_one

theorem algebraic_radical {x : ℝ} (h : 0 ≤ x) (ha : IsAlgebraic ℤ x) :
    IsAlgebraic ℤ (Real.sqrt x) := by
  apply IsAlgebraic.of_pow (show 0 < 2 by decide)
  rwa [Real.sq_sqrt h]

theorem algebraic_weighted (c : (ZMod p)ˣ) : Algebraic (weightedFourier p c) := by
  intro y x
  rw [weightedFourier_apply]
  have h : IsAlgebraic ℤ (p : ℝ) := isAlgebraic_natCast p
  exact (cast_algebraic.mpr (algebraic_radical (by positivity) h)).inv.mul
    (algebraic_character _)

local instance algebraicPrime17 : Fact (Nat.Prime 17) := ⟨by decide⟩

theorem algebraic_basic {N : Type} [Fintype N] [DecidableEq N] (i : Core N) :
    Algebraic (basic N i).val := by
  rcases i with e | i | t
  · exact algebraic_perm e
  · exact algebraic_axis i (algebraic_character (1 : ZMod 17)) omega_norm
  exact algebraic_tensor (Algebraic.one N) (algebraic_weighted (1 : (ZMod 17)ˣ))

theorem algebraic_gates (N : Type) [Fintype N] [DecidableEq N] :
    AlgebraicSet (PolynomialDensity.gates N) :=
  algebraic_generators (f := basic N) algebraic_basic

end

end FTQCLean.AharonovBenOr.FinitePrecision
