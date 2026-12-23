/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gates.CSS.Apply
import FTQCLean.FT.AharonovBenOr.Gates.CSS.Idle
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.TargetChannel

/-!
# A synthesis compiler for the elementary CSS hardware

The universal letters, blank, discard and one-wire idle all
use three ticks in the replacement. Padding occurs only while
the relevant qubit is live.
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

def rest : Script alphabet one one := idle.net
theorem rest_timed : rest.Timed := idle.timed
theorem rest_map : rest.ideal.map = LinearMap.id := idle_map

def blank : Script alphabet start one := Net.gate (G := alphabet) () Gate.blank
def discard : Script alphabet one start := Net.gate (G := alphabet) () Gate.discard

theorem replaces : alphabet.Replaces (Target.alphabet presentation) 3 9 := by
  intro g
  change Target.Instruction presentation at g
  cases g with
  | apply u => exact realize u
  | wait =>
    change alphabet.Realizes (KrausFamily.single (1 : Act bit one one)) 3 9
    refine ⟨(rest.thenDo rest).thenDo rest,
      ⟨⟨rest_timed, rest_timed⟩, rest_timed⟩, rfl, by decide, by decide, ?_⟩
    rw [Script.ideal_then, Script.ideal_then, rest_map]
    exact (idle_as bit one).symm
  | fresh =>
    change alphabet.Realizes blank.ideal 3 9
    refine ⟨(blank.thenDo rest).thenDo rest,
      ⟨⟨trivial, rest_timed⟩, rest_timed⟩, rfl, by decide, by decide, ?_⟩
    rw [Script.ideal_then, Script.ideal_then, rest_map]
    rfl
  | discard =>
    change alphabet.Realizes discard.ideal 3 9
    refine ⟨(rest.thenDo rest).thenDo discard,
      ⟨⟨rest_timed, rest_timed⟩, trivial⟩, rfl, by decide, by decide, ?_⟩
    rw [Script.ideal_then, Script.ideal_then, rest_map]
    rfl

theorem complete : Script.Complete alphabet :=
  replaces.complete (by decide) (by decide) pulses
    (Target.complete presentation presentation_valid)

end

end FTQCLean.AharonovBenOr.CSSGates
