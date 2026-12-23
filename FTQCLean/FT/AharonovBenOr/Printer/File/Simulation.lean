/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.File.Machine
import FTQCLean.FT.AharonovBenOr.Printer.File.Estimate
import FTQCLean.FT.AharonovBenOr.Printer.File.Request
import FTQCLean.FT.AharonovBenOr.Numbers.Printing.Fourteen
import FTQCLean.FT.AharonovBenOr.Threshold.Backend.BinaryCompiler

/-!
# The computer selects the very depth of both physical noise proofs
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open LevelReduction ReversibleArithmetic PolynomialMachine RecoveryFaultSets

noncomputable section

variable {I J : Type}

open PhysicalClock

namespace Thirteen

attribute [local instance] prime
local instance jrjoint1751Inst1 : Nonempty (positionsOf (Fin 13)).Carrier :=
  inferInstanceAs (Nonempty (Fin 13))

attribute [local irreducible] SignedClock.limit

local notation "G₁" => polynomialAlphabet 17
local notation "Q₁" => fieldPorts 17

local notation "Sites" => positionsOf (Fin 13)
local notation "Count" => frame.boundarySlots positive radius Thirteen.single
local notation "Period" => Entrance.cycleTime sourceLoader sourceDecoder frame.machineTime
local notation "Storage" => Entrance.workspace sourceLoader sourceDecoder synchronized.capacity


open Turing CircuitCode

attribute [local instance] jrjoint34one jrjoint34five

local notation "U" => LevelReduction.one
local notation "H" => (panel.gates G₁)

variable {K W : Alphabet bit} {w d k : ℕ} {A B : Ports} [Nonempty A] [Nonempty B]
    (R : Bank (liftBit.gates K) G₁ w d)

def offset (w d : ℕ) := installation (work w d) d

theorem compiled_simulation (u : Net K J A B) (ht : u.Timed) (k : ℕ) :
    let c := offset w d
    Entrance.Simulation sourceBook sourceLoader sourceDecoder (liftBit.expand u)
      (translated liftBit R c u k) (work w d) d frame.machineTime synchronized.capacity
      (rounds c k u.events.length) sourceRate sourceLimit (reserve c k u.events.length) := by
  let c := offset w d
  let e := reserve c k u.events.length
  let v := translated liftBit R c u k
  have he : 0 < e := reserve_pos _ _ _
  have hm : min e 1 = e := reserve_one _ _ _
  have hv := front_estimate liftBit R c u ht k
  have ht' : Entrance.Translation (liftBit.expand u) v (work w d) d (min e 1) := by
    rw [hm]
    exact hv
  have hp : 0 < min e 1 := by rwa [hm]
  obtain ⟨hc, _, hj⟩ := frame.full_stochastic positive radius Thirteen.single v
    hv.numbered hv.timed (show 0 < min e 1 / 2 / 2 by positivity)
  obtain ⟨_, _, _, hl⟩ := frame.full_coherent positive radius Thirteen.single v
    hv.numbered hv.timed (show 0 < min e 1 / 2 by positivity)
  have hs := Entrance.simulation sourceBook sourceLoader sourceDecoder he ht'
    (frame.boundary_pos positive radius Thirteen.single) frame.machineTime_pos
    synchronized.capacity_pos hc hj hl
  have hd : rounds c k u.events.length = depth 1 (Entrance.volume v) (min e 1 / 2 / 2) := by
    rw [hm]
    exact front_depth liftBit R (polynomial_small 17) u ht k
  rw [← hd] at hs
  exact hs

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
