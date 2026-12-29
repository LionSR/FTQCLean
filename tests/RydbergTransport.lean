/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Zoo.Iceberg
import FTQCLean.Machine.Transport.CZLimit
import FTQCLean.Machine.Transport.GatePulse
import FTQCLean.Machine.Transport.WireVolume

/-! # Two pulses, two translated atoms and one cut -/

open AtomArray AtomArray.Transport AtomArray.Transport.PhaseNoise
open Finset Real

namespace RydbergTransportRegression

private abbrev A := Fin 4

private def params : Params where
  rGate2 := 1
  rSafe2 := 1
  minSep := 1
  tMove := 1
  tRydberg := 1
  tRaman := 1
  tMeasure := 1

private def start : Conf A :=
  ⟨![(0, 0), (1, 0), (4, 0), (5, 0)], fun _ => .entangle⟩

private def finish : A → Point := ![(0, 0), (1, 0), (5, 0), (6, 0)]
private def pulse : Op A := .rydberg [(0, 1), (2, 3)]
private def ops : List (Op A) := [pulse, .move finish 7, pulse, .wait 4]
private def left : Fin 2 ↪ A := ⟨![0, 1], by decide +kernel⟩
private def right : Fin 2 ↪ A := ⟨![2, 3], by decide +kernel⟩

example : (Schedule.run (AtomArray.Machine params A) start ops).isSome := by decide +kernel

-- The input and output each contribute two live intervals and the bulk contributes four.
example : wireIntervals left right [] ops [] = 8 := by decide +kernel

-- Width four is sharp for the smallest nontrivial member of the iceberg family.
example : survivingDemand 4 (Zoo.Iceberg.code 2).numLogical
    (Zoo.Iceberg.code 2).distance.toNat 4 0 = 4 := by
  rw [Zoo.Iceberg.numLogical_code (m := 2) (by decide), Zoo.Iceberg.distance_code (m := 2) le_rfl]
  decide +kernel

private def cut : Finset Point := {(0, 0), (1, 0), (4, 0)}

private theorem pulse_sites : coupled pulse = {0, 1, 2, 3} := by decide +kernel

-- Exactly one contact crosses. The other crossing is the wire from x=4 to x=5.
example {T : ℝ} (hT : 0 < T) :
    (SiteLaw.movingOnly A hT).networkProduct params start
      (fun e => 2 ^ crosses cut e) ops = 2 * (1 + exp (-(7 / T))) := by
  have hps (p : A → Point) : contacts p pulse = [(p 0, p 1), (p 2, p 3)] := rfl
  simp [ops, SiteLaw.networkProduct, pulse_sites, SiteLaw.linkFactor, SiteLaw.survival,
    SiteLaw.openTo, nextContact, cut, crosses, hps]
  simp [SiteLaw.movingOnly, pulse, coupled, contacts, AtomArray.Machine, start, finish]
  norm_num

end RydbergTransportRegression
