/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gates.Prime.FiveLayout
import FTQCLean.FT.AharonovBenOr.Gates.Prime.Triples
import FTQCLean.FT.AharonovBenOr.Gates.Prime.Positive
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.TimedReplacement

/-!
# Three ticks and fifteen physical locations on five wires

Every inverse uses forward native hardware. The two spectator
wires contribute six of the locations.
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

abbrev five := Ports.of (Fin 5)

theorem Installed.place {u : U₃} (h : Installed u) (e : Slot) :
    (printed p).Realizes
      (KrausFamily.single (located (active F e) u).val : Device Q five five) 3 15 := by
  obtain ⟨P, hp, ht, hs, hw⟩ := h
  let i := addresses p e
  have hd : P.time = (spectators p).time := ht
  let R := (P.par (spectators p) hd).route i i
  refine ⟨R.net, R.timed, ?_, ?_, ?_, ?_⟩
  · change max P.time 3 = 3
    rw [ht]
    rfl
  · change (P.net.events ++ (spectators p).net.events).length ≤ 15
    rw [List.length_append]
    change P.size + 6 ≤ 15
    omega
  · change P.space + 2 = arity five five
    rw [hw]
    decide
  have hx : R.Exact (located (active F e) u).val :=
    (hp.par spectators_exact hd).route i i
  exact hx.line.unitary_channel (u := located (active F e) u)

theorem realize (u : U₅) (hu : u ∈ symmetric p) :
    (printed p).Realizes (KrausFamily.single u.val : Device Q five five) 3 15 := by
  rcases hu with ⟨⟨e, g⟩, rfl⟩ | ⟨u, ⟨⟨e, g⟩, rfl⟩, rfl⟩
  · exact (forward g).place e
  have h := (backward g).place e
  rw [map_inv] at h
  exact h

end

end FTQCLean.AharonovBenOr.PrimeGates
