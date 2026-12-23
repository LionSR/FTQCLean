/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gates.Prime.Hardware
import FTQCLean.FT.AharonovBenOr.Gates.CSS.Idle

/-!
# Single-site storage, blank and trace on the printed alphabet

A waiting program exists on every nonempty register. Each
one-site wait uses the explicit storage symbol.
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

variable (p)

def laboratory : Target.SetUp Q := ⟨(0 : F), one, ∅⟩

def rest : Script (printed p) one one :=
  Net.gate (G := printed p) () ⟨.inl ⟨false, .idle⟩, trivial⟩

def blank : Script (printed p) start one :=
  Net.gate (G := printed p) () ⟨.inr Extra.blank, trivial⟩

def discard : Script (printed p) one start :=
  Net.gate (G := printed p) () ⟨.inr Extra.discard, trivial⟩

theorem rest_timed : (rest p).Timed := trivial
theorem rest_map : (rest p).ideal.map = LinearMap.id := CSSGates.idle_as Q one

theorem contains_lab : (printed p).Contains (Target.alphabet (laboratory p)) := by
  intro g
  change Target.Instruction (laboratory p) at g
  cases g with
  | apply u => exact (show False from u.property).elim
  | wait => exact Alphabet.contains_self (printed p) ⟨.inl ⟨false, .idle⟩, trivial⟩
  | fresh => exact Alphabet.contains_self (printed p) ⟨.inr Extra.blank, trivial⟩
  | discard => exact Alphabet.contains_self (printed p) ⟨.inr Extra.discard, trivial⟩

theorem pulses : (printed p).Pulses := by
  intro A h
  let B := Script.bus Q A
  let : Nonempty B.ports.Carrier := h
  let : Nonempty (fieldPorts p).Carrier := ⟨(0 : F)⟩
  let T₀ := laboratory p
  have hp := Script.pulse_of_line (Target.hold T₀ B) (Target.hold_time T₀ B)
    (Target.hold_exact T₀ B).line
  exact ⟨_, (contains_lab p).pulse hp⟩

end

end FTQCLean.AharonovBenOr.PrimeGates
