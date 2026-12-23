/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gates.Names.TheoremEight
import FTQCLean.FT.AharonovBenOr.Numbers.Algebraic.Align

/-!
# A gate family with a real parameter visible in a single readout
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.GateNames

noncomputable section

open Turing StateTransition FinitePrecision.BitTime

variable {α β L J : Type} {n m k : ℕ}

open LevelReduction

def bias (x : ℝ) := (1 + Real.exp x)⁻¹

theorem bias_injective : Function.Injective bias := by
  intro x y h
  exact Real.exp_injective (add_left_cancel (inv_injective h : 1 + Real.exp x = 1 + Real.exp y))

theorem bias_bounds (x : ℝ) : 0 ≤ bias x ∧ bias x ≤ 1 := by
  unfold bias
  exact ⟨by positivity, inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))⟩

theorem distinct : high ≠ low := CSSGates.triple.unpack.symm.injective.ne
  (by decide : CSSGates.top ≠ CSSGates.origin)

def seed : States → ℂ := Pi.single high 1

def coin (x : ℝ) : States → ℂ :=
  Pi.single high (Real.sqrt (1 - bias x) : ℂ) + Pi.single low (Real.sqrt (bias x) : ℂ)

theorem seed_unit : star seed ⬝ᵥ seed = 1 := by
  simp [seed]

theorem coin_unit (x : ℝ) : star (coin x) ⬝ᵥ coin x = 1 := by
  have he : Real.sqrt (bias x) * Real.sqrt (bias x) = bias x :=
    Real.mul_self_sqrt (bias_bounds x).1
  have hf : Real.sqrt (1 - bias x) * Real.sqrt (1 - bias x) = 1 - bias x :=
    Real.mul_self_sqrt (sub_nonneg.mpr (bias_bounds x).2)
  simp [coin, dotProduct_add, distinct, Ne.symm distinct, ← Complex.ofReal_mul, he, hf]

def rotation (x : ℝ) : Gates :=
  ⟨Column.correction (seed - coin x) (star (seed - coin x) ⬝ᵥ seed),
    Column.correction_unitary (Column.identity seed_unit (coin_unit x))⟩

theorem amplitude (x : ℝ) :
    (rotation x).val low high = (Real.sqrt (bias x) : ℂ) := by
  have h : (rotation x).val *ᵥ seed = coin x :=
    Column.correction_moves seed_unit (coin_unit x)
  simpa [seed, coin, distinct.symm] using congrFun h low

end

end FTQCLean.AharonovBenOr.GateNames
