/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gates.Prime.Step
import FTQCLean.FT.AharonovBenOr.Gates.Prime.Adjoints

/-!
# Executing the symmetric alphabet on three sites

Each forward instruction and each inverse instruction receives
the same three-tick budget. Multiplication by minus one occupies
a target location and both control sites wait.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.PrimeGates

noncomputable section

variable {p : ℕ} [Fact p.Prime]

local notation "F" => ZMod p
local notation "D" => ZMod p × ZMod p
local notation "T" => (ZMod p × ZMod p) × ZMod p

open Equiv

open PolynomialDensity ClosedSubgroupTangent LevelReduction

local notation "U₂" => Matrix.unitaryGroup (ZMod p × ZMod p) ℂ
local notation "U₃" => Matrix.unitaryGroup ((ZMod p × ZMod p) × ZMod p) ℂ
local notation "M₂" => Matrix (ZMod p × ZMod p) (ZMod p × ZMod p) ℂ

local notation "W" => Fin 5 → ZMod p
local notation "U₅" => Matrix.unitaryGroup (Fin 5 → ZMod p) ℂ

open ReversibleArithmetic TwoBlockSumBoundary.PolynomialFrame
open PolynomialMachine (cell twoCells threeCells registers)

local notation "Q" => fieldPorts p
local notation "C₁" => cell p
local notation "C₂" => Layout.pair (cell p) (cell p)
local notation "C₃" => Layout.pair (Layout.pair (cell p) (cell p)) (cell p)

def Installed (u : U₃) : Prop :=
  ∃ P : Layer p, P.Exact u.val ∧ P.time = 3 ∧ P.size ≤ 9 ∧ P.space = 3

theorem forward (x : Basic p) : Installed (primitive x) := by
  obtain ⟨ht, hs, hw⟩ := step_cost x
  refine ⟨pad (step x), padded (step_exact x), ?_, ?_, ?_⟩
  · change (step x).time + 1 + 1 = 3
    rw [ht]
  · change (((step x).net.events ++ (keep p).net.events) ++ (keep p).net.events).length ≤ 9
    rw [List.length_append, List.length_append]
    change (step x).size + 3 + 3 ≤ 9
    omega
  change max (max (step x).space 3) 3 = 3
  rw [hw]
  rfl

theorem subtract :
    Installed ((primitive (.toffoli : Basic p))⁻¹) := by
  rw [toffoli_inverse]
  have h := step_exact (Basic.scale (-1 : Fˣ))
  exact ⟨_, (h.seq (step_exact .toffoli)).seq h, rfl, show 7 ≤ 9 by decide, rfl⟩

theorem backward : ∀ x : Basic p, Installed ((primitive x)⁻¹)
  | .shift c => by rw [shift_inverse]; exact forward _
  | .scale u => by rw [scale_inverse]; exact forward _
  | .swapXY => by rw [pair_inverse]; exact forward _
  | .swapXZ => by rw [outside_inverse]; exact forward _
  | .toffoli => subtract
  | .phase c => by
    rw [primitive, ← map_inv, phase_inverse]
    exact forward (.phase (-c))
  | .fourier c => by
    rw [primitive, ← map_inv, fourier_inverse]
    exact forward (.fourier (-c))

end

end FTQCLean.AharonovBenOr.PrimeGates
