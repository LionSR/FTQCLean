/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gates.Prime.Routing
import FTQCLean.FT.AharonovBenOr.Gates.Prime.Single

/-!
# Realizing every native generator in one tick

Adding identities on inactive wires gives a uniform three-site
layout. The maximum number of occupied locations is three.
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

def step : Basic p → Layer p
  | .shift c => onFirst (.shift c)
  | .scale u => onFirst (.scale u)
  | .swapXY => left p
  | .swapXZ => ends p
  | .toffoli => mulAdd p
  | .phase c => onSecond (.phase c)
  | .fourier c => wave c

theorem step_exact : ∀ x : Basic p, (step x).Exact (primitive x).val
  | .shift c => onFirst_exact (shift_exact c)
  | .scale u => onFirst_exact (scale_exact u)
  | .swapXY => left_exact
  | .swapXZ => ends_exact
  | .toffoli => mulAdd_exact
  | .phase c => onSecond_exact c
  | .fourier c => wave_exact c

theorem step_cost (g : Basic p) :
    (step g).time = 1 ∧ (step g).size ≤ 3 ∧ (step g).space = 3 := by
  cases g <;> refine ⟨rfl, ?_, rfl⟩ <;>
    first | exact le_rfl | exact show 2 ≤ 3 by decide | exact show 1 ≤ 3 by decide

variable (p)

def keep : Layer p := onFirst .idle

variable {p}

theorem keep_exact : (keep p).Exact 1 := by
  have h := ((idle_exact (p := p)).par idle_exact rfl).par idle_exact rfl
  rwa [Matrix.one_kronecker_one, Matrix.one_kronecker_one] at h

def pad (P : Layer p) := (P.seq (keep p)).seq (keep p)

theorem padded {P : Layer p} {U : U₃} (h : P.Exact U.val) :
    (pad P).Exact U.val := by
  have hp := (h.seq keep_exact).seq keep_exact
  rwa [Matrix.one_mul, Matrix.one_mul] at hp

end

end FTQCLean.AharonovBenOr.PrimeGates
