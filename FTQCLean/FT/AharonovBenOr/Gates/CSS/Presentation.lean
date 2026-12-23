/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gates.CSS.Dense
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.PlacedLetter

/-!
# The three-port presentation and its placement on five qubits

The labels of an elementary wire are Boolean. Relabeling through
the layout preserves the generated projective group.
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

open LevelReduction

abbrev bit : Ports := Ports.of Bool
abbrev cell : Layout bit Bool := Layout.atom bit
abbrev duo : Layout bit Pair := cell.pair cell
abbrev triple : Layout bit Cube := duo.pair cell

def presentation : Target.SetUp bit where
  blank := false
  arity := triple.ports
  letters := relabel triple.unpack '' letters

theorem presentation_valid : presentation.Valid := by
  refine ⟨inferInstanceAs (Nontrivial Bool), ?_, universal.relabeling triple.unpack⟩
  exact inferInstanceAs (Nontrivial ((Unit ⊕ Unit) ⊕ Unit))

theorem presentation_finite : presentation.letters.Finite :=
  finite.image _

def five : Set (Matrix.unitaryGroup (Fin 5 → Bool) ℂ) :=
  placements (Fin 5) (Fin 2) presentation.letters

theorem five_universal : Universal five := by
  let := presentation_valid.fan_in
  let e : Fin 5 ≃ presentation.arity ⊕ Fin 2 := Fintype.equivOfCardEq (by decide)
  exact presentation_valid.universal.extension e

theorem five_finite : five.Finite := by
  let I := Fin 5 ≃ presentation.arity ⊕ Fin 2
  let : Fintype presentation.letters := presentation_finite.fintype
  let f (p : I × presentation.letters) := located (cut bit p.1) p.2.val
  apply (Set.finite_range f).subset
  rintro _ ⟨e, u, hu, rfl⟩
  exact ⟨(e, ⟨u, hu⟩), rfl⟩

end

end FTQCLean.AharonovBenOr.CSSGates
