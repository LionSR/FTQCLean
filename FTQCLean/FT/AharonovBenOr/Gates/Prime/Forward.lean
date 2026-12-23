/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gates.Prime.Install

/-!
# Positive generators on the five physical registers

Each native matrix is the exact forward program on three
registers with two spectator waits. This execution uses
one clock tick and does not pad the adjoint presentation.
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

abbrev Run (p : ℕ) [Fact p.Prime] :=
  Program (printed p) (Script.bus (fieldPorts p) five) (Script.bus (fieldPorts p) five)

theorem one_tick {u : U₅} (h : u ∈ native p) :
    ∃ P : Run p, P.Exact u.val ∧ P.time = 1 ∧ P.size ≤ 5 ∧ P.space = 5 := by
  obtain ⟨⟨e, g⟩, rfl⟩ := h
  obtain ⟨ht, hs, hw⟩ := step_cost g
  have hd : (step g).time = (stay p).time := ht
  let i := addresses p e
  exact ⟨_, ((step_exact g).par stay_exact hd).route i i,
    show max (step g).time 1 = 1 by rw [ht]; rfl,
    show ((step g).net.events ++ (stay p).net.events).length ≤ 5 by
      rw [List.length_append]
      change (step g).size + 2 ≤ 5
      omega,
    show (step g).space + 2 = 5 by rw [hw]⟩

theorem native_one : (1 : U₅) ∈ native p := by
  let e : Slot := Fintype.equivOfCardEq (by decide)
  have hh : (slide (fun _ => (0 : F))) = 1 := by
    apply Equiv.ext
    rintro ⟨⟨x, y⟩, z⟩
    change ((x + 0, y), z) = ((x, y), z)
    rw [add_zero]
  refine ⟨(e, .shift 0), ?_⟩
  change located (active F e) (permutation (slide (fun _ => (0 : F)))) = 1
  rw [hh, permutation_one, map_one]

end

end FTQCLean.AharonovBenOr.PrimeGates
