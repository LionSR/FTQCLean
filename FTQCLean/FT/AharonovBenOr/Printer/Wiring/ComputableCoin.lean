/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Names.Coin
import FTQCLean.FT.AharonovBenOr.Numbers.Computable.Lift
import FTQCLean.FT.AharonovBenOr.Numbers.Algebraic.CSS

/-!
# A three-qubit source whose output parameter can be computed in polynomial time
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.GateNames

noncomputable section

open Turing StateTransition FinitePrecision.BitTime

variable {α β L J : Type} {n m k : ℕ}

open LevelReduction FinitePrecision

theorem root_poly {x : ℝ} (h : PolyNumber (x : ℂ)) (hx : 0 ≤ x) :
    PolyNumber (Real.sqrt x : ℂ) := by
  apply PolyNumber.of_pow (n := 2) (by decide)
  rw [← Complex.ofReal_pow, Real.sq_sqrt hx]
  exact h

theorem rotation_poly {x : ℝ} (h : PolyNumber (bias x : ℂ)) :
    PolyEntries (rotation x).val := by
  have hh := root_poly h (bias_bounds x).1
  have h' : PolyNumber ((1 - bias x : ℝ) : ℂ) := by
    rw [Complex.ofReal_sub, Complex.ofReal_one]
    exact PolyNumber.one.sub h
  have hl := root_poly h' (sub_nonneg.mpr (bias_bounds x).2)
  have atom (i : States) (z : ℂ) (hz : PolyNumber z) (j : States) :
      PolyNumber ((Pi.single i z : States → ℂ) j) := by
    rw [Pi.single_apply]
    split
    · exact hz
    exact PolyNumber.zero
  have hs (i : States) : PolyNumber (seed i) := atom high _ PolyNumber.one i
  have hd (i : States) : PolyNumber ((seed - coin x) i) :=
    (hs i).sub ((atom high _ hl i).add (atom low _ hh i))
  have hc : PolyNumber (star (seed - coin x) ⬝ᵥ seed) :=
    PolyNumber.sum _ fun i => (hd i).starred.mul (hs i)
  intro i j
  exact ((Algebraic.one States).polynomial i j).sub
    (hc.inv.mul ((hd i).mul (hd j).starred))

theorem coin_poly {x : ℝ} (h : PolyNumber (bias x : ℂ)) :
    PolySet (withCoin x).letters := by
  rintro g (rfl | rfl | hg)
  · exact rotation_poly h
  · exact fun i j => (rotation_poly h j i).starred
  exact CSSGates.algebraic_presentation.poly _ hg

theorem coin_not_algebraic {x : ℝ} (h : ¬IsAlgebraic ℤ (bias x : ℂ)) :
    ¬AlgebraicSet (withCoin x).letters := by
  intro ha
  have hv : IsAlgebraic ℤ ((rotation x).val low high) :=
    ha (rotation x) (.inl rfl) low high
  have hk := hv.pow 2
  rw [amplitude, ← Complex.ofReal_pow, Real.sq_sqrt (bias_bounds x).1] at hk
  exact h hk

end

end FTQCLean.AharonovBenOr.GateNames
