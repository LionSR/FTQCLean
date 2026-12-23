/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gates.Names.Limit
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Computability.PartrecCode

/-!
# An obstruction to an unconditional classical compiler

Fix a countable supply of programs, including their output
convention. Even a single swap and rational tolerances suffice.
The compiling program may depend on the gate library.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.GateNames

noncomputable section

variable {N : Type} [Fintype N] [DecidableEq N]

local notation "Mat" => Matrix N N ℂ
local notation "Un" => Matrix.unitaryGroup N ℂ

variable {K : Subgroup (Matrix.unitaryGroup N ℂ)} {i j k : N}

open ClosedSubgroupTangent
open scoped Matrix.Norms.L2Operator

open PolynomialDensity Filter Topology

variable {Γ : Type} {G : Γ → Matrix.unitaryGroup N ℂ}

theorem obstruction {C : Type} [Countable C] (program : C → ℕ → List Γ)
    (hji : j ≠ i) (hki : k ≠ i) (hkj : k ≠ j) (h : Universal (Set.range G)) :
    ∃ H : Γ → Un, Universal (Set.range H) ∧
      ∀ c, ¬Approximates H (permutation (Equiv.swap i j)) (program c) := by
  by_contra! he
  choose f hf using fun x : ℝ => he (label G i x) (universal h i x)
  have hi : Function.Injective f := by
    intro x y heq
    have hx := hf x
    rw [heq] at hx
    exact unique hji hki hkj hx (hf y)
  exact not_countable hi.countable

theorem no_machine (decode : ℕ → List Γ)
    (hji : j ≠ i) (hki : k ≠ i) (hkj : k ≠ j) (h : Universal (Set.range G)) :
    ∃ H : Γ → Un, Universal (Set.range H) ∧
      ∀ f : ℕ → ℕ, Computable f →
      ¬Approximates H (permutation (Equiv.swap i j)) (decode ∘ f) := by
  let P := {f : ℕ → ℕ // Computable f}
  obtain ⟨H, hu, hf⟩ := obstruction (fun f : P => decode ∘ f.val) hji hki hkj h
  exact ⟨H, hu, fun f hc => hf ⟨f, hc⟩⟩

end

end FTQCLean.AharonovBenOr.GateNames
