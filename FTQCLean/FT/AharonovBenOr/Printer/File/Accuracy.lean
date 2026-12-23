/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.File.Request
import FTQCLean.FT.AharonovBenOr.Numbers.Printing.Fourteen

/-!
# Converting the internal tolerance to the paper's unhalved variation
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
local instance jrjoint938Inst1 : Nonempty (positionsOf (Fin 13)).Carrier :=
  inferInstanceAs (Nonempty (Fin 13))

attribute [local irreducible] SignedClock.limit

local notation "G₁" => polynomialAlphabet 17
local notation "Q₁" => fieldPorts 17

local notation "Sites" => positionsOf (Fin 13)
local notation "Count" => frame.boundarySlots positive radius Thirteen.single
local notation "Period" => Entrance.cycleTime sourceLoader sourceDecoder frame.machineTime
local notation "Storage" => Entrance.workspace sourceLoader sourceDecoder synchronized.capacity


open Turing CircuitCode

theorem physical_of_reserve {T A B : Ports} {G : Alphabet T} [DecidableEq I]
    {z : Rows G I A B} {x : LevelReduction.Wire A T}
    {O : Type} [Fintype O] [DecidableEq O] {f : LevelReduction.Wire B T → O}
    {ideal : O → ℝ} {q ε : ℝ} {k c v : ℕ} (hp : Precision k ε)
    (hs : z.Accurate x f ideal q (reserve c k v))
    (hd : z.net.LocalOutput x f ideal q (reserve c k v)) :
    physicalAccuracy z x f ideal q ε := by
  have es : z.Accurate x f ideal q (ε / 2) := by
    intro Ω _ p h d
    obtain ⟨ho, he⟩ := hs Ω p h d
    exact ⟨ho, he.trans (hp.local c v)⟩
  have ed : z.net.LocalOutput x f ideal q (ε / 2) := by
    intro η h₀ h d hg
    obtain ⟨ho, he⟩ := hd η h₀ h d hg
    exact ⟨ho, he.trans (hp.local c v)⟩
  exact ⟨fun _ _ => es.recorded, fun _ => ed.physical⟩

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
