/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.File.Mixed
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Ballot
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Unique

/-!
# Word-level interfaces for the preparation and measurement hardware
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open LevelReduction ReversibleArithmetic PolynomialMachine RecoveryFaultSets

noncomputable section

variable {I J : Type}

open PhysicalClock

namespace Thirteen

attribute [local instance] prime jrjoint2321Inst1 jrjoint34one jrjoint34five
attribute [local irreducible] SignedClock.limit

open CircuitCode Turing FinitePrecision.BitTime

local notation "U" => LevelReduction.one
local notation "Sites" => positionsOf (Fin 13)
local notation "Q₁" => fieldPorts 17

def logicalWord {A : Ports} (x : LevelReduction.Wire A bit) : Bits :=
  symbols (natural_order A) x

theorem ordered_hardware (r : ℕ) (A : Ports) :
    Numbering (A := bundle r A) (orderBits r A) :=
  hardware_order U Sites five r A

def hardwareWord {A : Ports} (r : ℕ) (x : LevelReduction.Wire (bundle r A) bit) : Bits :=
  symbols (ordered_hardware r A) x

def prepareWord (r : ℕ) (x : Bits) : Bits :=
  broadcast (Fintype.card five) ((broadcast (Fintype.card Sites))^[r]
    (broadcast (Fintype.card U) x))

def recoverWord (r : ℕ) (x : Bits) : Bits :=
  groups U liftBit.report (0 : ZMod 17) ((groups Sites sourceDecoder.vote (0 : ZMod 17))^[r]
    (groups five panel.report false x))

theorem prepare_word {A : Ports} (r : ℕ) (x : LevelReduction.Wire A bit) :
    prepareWord r (logicalWord x) = hardwareWord r (supply r x) := by
  let a := Entrance.duplicate (S := U) (Q := bit) x
  let n := (natural_order A).blocks U
  have e : broadcast (Fintype.card U) (logicalWord x) = symbols n a :=
    broadcast_word U (natural_order A) x
  have h := (congrArg ((broadcast (Fintype.card Sites))^[r]) e).trans
    (repeated_word Sites r n a)
  exact (congrArg (broadcast (Fintype.card five)) h).trans
    (broadcast_word five (n.region Sites r) (Entrance.repetition Sites r a))

theorem recover_word {B : Ports} (r : ℕ) (x : LevelReduction.Wire (bundle r B) bit) :
    recoverWord r (hardwareWord r x) = logicalWord (tallyBits r B x) := by
  let h := (natural_order B).blocks U
  have e := digit_word panel false (h.region Sites r) x
  have f := ballot_word sourceDecoder (0 : ZMod 17) r h (panel.read x)
  have g := digit_word liftBit (0 : ZMod 17) (natural_order B)
    (sourceDecoder.ballot r (grid B U) (panel.read x))
  change groups U liftBit.report (0 : ZMod 17) ((groups Sites sourceDecoder.vote
    (0 : ZMod 17))^[r] (groups five panel.report false
      (symbols ((h.region Sites r).blocks five) x))) = _
  rw [e, f]
  exact g

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
