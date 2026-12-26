/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Definitions of the twirl-gate counterexample

The definitions that the statement of `TwirledHamiltonian.Counterexample.flip_prob` uses, kept
apart from the proofs in `FTQCLean.FT.Assumptions.TwirledHamiltonianCounterexample` so that a
reader can check the statement in `comparator/FTQCComparator/TwirledHamiltonian/Challenge.lean`
against this file alone: the single-qubit rotation `R(θ) = exp(-i θ X)`, the Pauli operators
`1, X, Y, Z` and their signs against `X`.
-/

open Matrix Complex

namespace TwirledHamiltonian.Counterexample

/-- The rotation `R(θ) = exp(-i θ X) = cos θ · 1 - i sin θ · X`. -/
noncomputable def rotX (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.cos θ : ℂ), -I * Real.sin θ; -I * Real.sin θ, Real.cos θ]

/-- The single-qubit Pauli operators `1, X, Y, Z`, indexed by `Fin 4`. -/
def pauli : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => !![1, 0; 0, 1]
  | 1 => !![0, 1; 1, 0]
  | 2 => !![0, -I; I, 0]
  | 3 => !![1, 0; 0, -1]

/-- The sign `s_u` of `σ_u` against `X`: `1` if they commute, `-1` if they anticommute. -/
def sgn : Fin 4 → ℝ
  | 0 => 1
  | 1 => 1
  | 2 => -1
  | 3 => -1

end TwirledHamiltonian.Counterexample
