/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gates.Prime.Install
import FTQCLean.FT.AharonovBenOr.Gates.Prime.Idle
import FTQCLean.FT.AharonovBenOr.Gates.Prime.Universal
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.TargetChannel
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.ReplacementComplete

/-!
# From projective universality to timed synthesis

The three-tick replacement includes the operations used for
dilation and channel synthesis. New wires wait only after
preparation and discarded wires wait only before the trace.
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

def presentation : Target.SetUp Q where
  blank := (0 : F)
  arity := five
  letters := symmetric p

variable {p}

theorem valid (hp : 3 < p) : (presentation p).Valid :=
  ⟨inferInstanceAs (Nontrivial F), inferInstanceAs (Nontrivial (Fin 5)),
    (theorem10 hp).2.2.2.1⟩

theorem replaces : (printed p).Replaces (Target.alphabet (presentation p)) 3 15 := by
  intro g
  change Target.Instruction (presentation p) at g
  cases g with
  | apply u => exact realize u.val u.property
  | wait =>
    change (printed p).Realizes (KrausFamily.single (1 : Act Q one one)) 3 15
    refine ⟨((rest p).thenDo (rest p)).thenDo (rest p),
      ⟨⟨trivial, trivial⟩, trivial⟩, rfl, show 3 ≤ 15 by decide, rfl, ?_⟩
    rw [Script.ideal_then, Script.ideal_then, rest_map]
    exact (CSSGates.idle_as Q one).symm
  | fresh =>
    change (printed p).Realizes (blank p).ideal 3 15
    refine ⟨((blank p).thenDo (rest p)).thenDo (rest p),
      ⟨⟨trivial, trivial⟩, trivial⟩, rfl, show 3 ≤ 15 by decide, rfl, ?_⟩
    rw [Script.ideal_then, Script.ideal_then, rest_map]
    rfl
  | discard =>
    change (printed p).Realizes (discard p).ideal 3 15
    refine ⟨((rest p).thenDo (rest p)).thenDo (discard p),
      ⟨⟨trivial, trivial⟩, trivial⟩, rfl, show 3 ≤ 15 by decide, rfl, ?_⟩
    rw [Script.ideal_then, Script.ideal_then, rest_map]
    rfl

theorem complete (hp : 3 < p) : Script.Complete (printed p) :=
  replaces.complete (by decide) (by decide) (pulses p)
    (Target.complete (presentation p) (valid hp))

end

end FTQCLean.AharonovBenOr.PrimeGates
