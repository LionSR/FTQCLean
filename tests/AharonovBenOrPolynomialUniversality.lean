/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.PolynomialMachine
import FTQCLean.FT.AharonovBenOr.Density.Polynomial.ProjectiveDensity

/-!
# Projective universality and the installed channel compiler

Test the phase-free counterexample, arbitrary unitary and mixed
source operations, and both directions of an empty data bus.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
open PolynomialDensity PolynomialMachine TwoBlockSumBoundary.PolynomialFrame
open scoped Matrix.Norms.L2Operator

attribute [local instance] PolynomialMachine.prime17

local notation "Q₁" => ZMod 17
local notation "Wide" => ZMod 17 × ZMod 17
local notation "Mat" => Matrix (ZMod 17 × ZMod 17) (ZMod 17 × ZMod 17) ℂ
local notation "Un" => Matrix.unitaryGroup (ZMod 17 × ZMod 17) ℂ
local notation "G₁" => polynomialAlphabet 17

example : (gates Q₁).Finite ∧ Universal (gates Q₁) := ⟨gates_finite, gates_universal⟩

example (n : ℕ) (hn : 0 < n) (z : ℂ) :
    ((turn ((0 : Q₁), 0) (1, 0) (spread Q₁) ^ n : Un) : Mat) ≠ z • 1 :=
  no_scalar_power _ (by simp) (spread_overlap zero_ne_one) (by decide) n hn z

example : ∃ S : Set Un, S.Finite ∧ Universal S ∧
    ∃ (V : Un) (ε : ℝ), 0 < ε ∧ ∀ l : List Un, (∀ g ∈ l, g ∈ S) →
      ε ≤ ‖(l.prod : Mat) - (V : Mat)‖ :=
  finite_phase_gap

example : Program.Synthesis G₁ (cell 17) := synthesize _

example : ∃ w d : ℕ, 0 < w ∧ ∀ K : KrausFamily (Q₁ × Q₁) Q₁, K.IsTP →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    ∃ P : Program G₁ (twoCells 17) (cell 17), P.net.Timed ∧ P.space ≤ w ∧
      P.time ≤ w * (⌈Real.log (2 / ε)⌉₊ + 1) ^ d ∧
      P.size ≤ w * (⌈Real.log (2 / ε)⌉₊ + 1) ^ d ∧
      Diamond (P.channel.map - K.map) ε := by
  obtain ⟨w, d, hw, h⟩ := compile_channel (twoCells 17) (cell 17)
  refine ⟨w, d, hw, fun K hk ε hp hb => ?_⟩
  obtain ⟨P, hu, he⟩ := h K hk ε hp hb
  exact ⟨P, P.timed, hu.space, hu.time, hu.size, he⟩

example : ∃ w d : ℕ, 0 < w ∧ ∀ T : KrausFamily Unit Q₁, T.IsTP →
    Program.Achieves G₁ (vacuum 17) (cell 17) w d T.map :=
  compile_channel _ _

example : ∃ w d : ℕ, 0 < w ∧ ∀ T : KrausFamily Q₁ Unit, T.IsTP →
    Program.Achieves G₁ (cell 17) (vacuum 17) w d T.map :=
  compile_channel _ _

end

end FTQCLean.AharonovBenOr.LevelReduction
