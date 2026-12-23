/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gates.CSS.Vertices

/-!
# Native waits and laboratory operations

This subalphabet has no unitary letters. Its only operations are
a single paid idle, a blank and a partial trace.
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

def laboratory : Target.SetUp bit := ⟨false, one, ∅⟩

theorem idle_action :
    Gate.action (.single .wait) = KrausFamily.single (1 : Act bit one one) := by
  change KrausFamily.single (relabel cell.unpack (1 : U₁)).val = _
  rw [map_one]
  rfl

theorem idle_as (Q A : Ports) :
    (KrausFamily.single (1 : Act Q A A)).map = LinearMap.id := by
  apply LinearMap.ext
  intro M
  simp [KrausFamily.map_single]

theorem idle_map : idle.net.ideal.map = LinearMap.id := by
  change (Gate.action (.single .wait)).map = _
  rw [idle_action]
  exact idle_as bit one

theorem contains_lab : alphabet.Contains (Target.alphabet laboratory) := by
  intro g
  change Target.Instruction laboratory at g
  cases g with
  | apply u => exact (show False from u.property).elim
  | wait =>
    have hw : alphabet.Has (Gate.action (.single .wait)) :=
      Alphabet.contains_self alphabet (Gate.single .wait)
    rw [idle_action] at hw
    exact hw
  | fresh => exact Alphabet.contains_self alphabet Gate.blank
  | discard => exact Alphabet.contains_self alphabet Gate.discard

theorem pulses : alphabet.Pulses := by
  intro A h
  let B := Script.bus bit A
  let : Nonempty B.ports.Carrier := h
  let : Nonempty bit.Carrier := ⟨false⟩
  have hp := Script.pulse_of_line (Target.hold laboratory B) (Target.hold_time laboratory B)
    (Target.hold_exact laboratory B).line
  exact ⟨_, contains_lab.pulse hp⟩

end

end FTQCLean.AharonovBenOr.CSSGates
