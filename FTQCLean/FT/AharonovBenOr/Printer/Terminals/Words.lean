/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Raw.Universal
import FTQCLean.FT.AharonovBenOr.Printer.Terminals.Program
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Ballot
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Broadcast

/-!
# Ordered lists of raw qudits at both boundaries
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

noncomputable section

open LevelReduction ReversibleArithmetic PolynomialMachine RecoveryFaultSets

variable {I J O : Type} {A B : Ports} {r : ℕ} {ε μ : ℝ}

namespace Thirteen

attribute [local instance] prime
attribute [local instance] rawSites

attribute [local irreducible] SignedClock.limit

local notation "G₁" => polynomialAlphabet 17
local notation "Q₁" => fieldPorts 17
local notation "Sites" => positionsOf (Fin 13)
local notation "Count" => frame.boundarySlots positive radius Thirteen.single

open Turing CircuitCode PhysicalClock FinitePrecision.BitTime

variable {T : Ports} {K W : Alphabet T} {w d k : ℕ}

def rawWord (x : LevelReduction.Wire A T) := symbols (natural_order A) x

theorem rawOrder (T : Ports) (r : ℕ) (A : Ports) :
    Numbering (A := ports T r A) (hardwareOrder T Sites Q₁ r A) :=
  hardware_order T Sites Q₁ r A

def pinWord (r : ℕ) (x : LevelReduction.Wire (ports T r A) T) :=
  symbols (rawOrder T r A) x

def copyLetters (r : ℕ) (x : List T) : List T :=
  broadcast (Fintype.card Q₁) ((broadcast (Fintype.card Sites))^[r]
    (broadcast (Fintype.card T) x))

def decodeLetters (g : Adapter Q₁ (words Q₁ T)) (a : Adapter T (words T Q₁))
    (zero : T) (r : ℕ) (x : List T) : List T :=
  groups T a.report (0 : ZMod 17) ((groups Sites sourceDecoder.vote (0 : ZMod 17))^[r]
    (groups Q₁ g.report zero x))

theorem copy_letters (r : ℕ) (x : LevelReduction.Wire A T) :
    copyLetters (T := T) r (rawWord x) =
      pinWord (A := A) (T := T) r (Entrance.copies Sites T Q₁ r x) := by
  let a := Entrance.duplicate (S := T) (Q := T) x
  let n := (natural_order A).blocks T
  have e : broadcast (Fintype.card T) (rawWord x) = symbols n a :=
    broadcast_word T (natural_order A) x
  have h := (congrArg ((broadcast (Fintype.card Sites))^[r]) e).trans
    (repeated_word Sites r n a)
  exact (congrArg (broadcast (Fintype.card Q₁)) h).trans
    (broadcast_word Q₁ (n.region Sites r) (Entrance.repetition Sites r a))

theorem decode_letters [Nonempty T] (g : Adapter Q₁ (words Q₁ T))
    (a : Adapter T (words T Q₁)) (zero : T) (r : ℕ)
    (x : LevelReduction.Wire (ports T r B) T) :
    decodeLetters g a zero r (pinWord (A := B) r x) = rawWord (readQudits g a r B x) := by
  let : Nonempty Q₁ := ⟨(0 : ZMod 17)⟩
  let h := (natural_order B).blocks T
  have e := digit_word g zero (h.region Sites r) x
  have f := ballot_word sourceDecoder (0 : ZMod 17) r h (g.read x)
  have he := digit_word a (0 : ZMod 17) (natural_order B)
    (sourceDecoder.ballot r (grid B T) (g.read x))
  change groups T a.report (0 : ZMod 17) ((groups Sites sourceDecoder.vote
    (0 : ZMod 17))^[r] (groups Q₁ g.report zero
      (symbols ((h.region Sites r).blocks Q₁) x))) = _
  rw [e, f]
  exact he

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
