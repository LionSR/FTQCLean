/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Names.Bias
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.SourceWidth
import FTQCLean.FT.AharonovBenOr.Numbers.Printing.Efficient

/-!
# A finite inverse-closed universal source exposes the parameter in one tick
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.GateNames

noncomputable section

open Turing StateTransition FinitePrecision.BitTime

variable {α β L J : Type} {n m k : ℕ}

open LevelReduction PolynomialDensity

def withCoin (x : ℝ) : Target.SetUp CSSGates.bit :=
  ⟨false, wires, insert (rotation x) (insert (rotation x)⁻¹ CSSGates.presentation.letters)⟩

theorem withCoin_finite (x : ℝ) : (withCoin x).letters.Finite :=
  (CSSGates.presentation_finite.insert _).insert _

theorem withCoin_valid (x : ℝ) : (withCoin x).Valid := by
  have h := CSSGates.presentation_valid
  refine ⟨h.alphabet_size, h.fan_in, ?_, ?_⟩
  · rintro g (rfl | rfl | hg)
    · exact .inr (.inl rfl)
    · exact .inl (inv_inv _)
    exact .inr (.inr (h.universal.inverse _ hg))
  apply h.universal.projective.mono
  change Subgroup.closure _ ≤ Subgroup.closure _
  apply Subgroup.closure_mono
  rintro g (hg | hg)
  · exact .inl (.inr (.inr hg))
  exact .inr hg

def toss (x : ℝ) : Net (Target.source (withCoin x)) Unit wires wires :=
  Net.gate (G := Target.source (withCoin x)) ()
    (some (⟨rotation x, Set.mem_insert _ _⟩ : (withCoin x).letters))

theorem toss_timed (x : ℝ) : (toss x).Timed := trivial

local instance emptyStart : IsEmpty start.Carrier := ⟨fun e => Empty.elim e⟩

theorem read_entry {A Q : Ports} (U : Act Q A A) (i j : Wire A Q) :
    SupportedChannel.born id ((KrausFamily.single U).map (Entrance.density i)) j =
    (U j i * star (U j i)).re := by
  rw [KrausFamily.map_single, Entrance.density_formula, ← Matrix.mul_assoc, Matrix.mul_assoc,
    ← Matrix.conjTranspose_mul]
  simp [SupportedChannel.born, SupportedChannel.mass, Finset.sum_filter, Matrix.mul_apply,
    loadWord]

theorem read_source {Q : Ports} (W : Target.SetUp Q) (U : W.letters)
    (i j : Wire W.arity Q) :
    Entrance.expected (Net.gate (G := Target.source W) () (some U)) i id j =
    (U.val.val j i * star (U.val.val j i)).re :=
  read_entry U.val.val i j

theorem toss_probability (x : ℝ) : Entrance.expected (toss x) high id low = bias x := by
  refine (read_entry (rotation x).val high low).trans ?_
  rw [amplitude]
  simp [← Complex.ofReal_mul, Real.mul_self_sqrt (bias_bounds x).1]

end

end FTQCLean.AharonovBenOr.GateNames
