/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.BinaryRegister

/-!
# Supplying the hardware with repeated raw bits

At depth r the panel receives five times thirteen to the power r
copies of each input bit. Every supplied letter is an ordinary bit.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open LevelReduction ReversibleArithmetic PolynomialMachine RecoveryFaultSets

noncomputable section

variable {I J : Type}

namespace Thirteen

attribute [local instance] prime

local notation "Sites" => positionsOf (Fin 13)
local notation "U" => LevelReduction.one

def bundle (r : ℕ) (A : Ports) : Ports :=
  grid (LevelReduction.region Sites r (grid A U)) five

theorem bundle_card (r : ℕ) (A : Ports) :
    Fintype.card (bundle r A) = Fintype.card A * (13 ^ r * 5) := by
  rw [bundle, grid_card, Entrance.region_count, grid_card,
    show Fintype.card U = 1 by decide, show Fintype.card five = 5 by decide,
    show Fintype.card Sites = 13 by decide, Nat.mul_one, Nat.mul_assoc]

def supply (r : ℕ) {A : Ports} (x : LevelReduction.Wire A bit) :
    LevelReduction.Wire (bundle r A) bit :=
  Entrance.duplicate (Entrance.repetition Sites r (Entrance.duplicate (S := U) x))

def tallyBits (r : ℕ) (B : Ports) :
    LevelReduction.Wire (bundle r B) bit → LevelReduction.Wire B bit :=
  liftBit.read ∘ sourceDecoder.ballot r (grid B U) ∘ panel.read

theorem digit_repetition (r : ℕ) {A : Ports} (x : LevelReduction.Wire A bit) :
    Entrance.repetition Sites r (Q := fieldPorts 17) (digit ∘ x) =
      digit ∘ Entrance.repetition Sites r x := by
  induction r generalizing A with
  | zero => rfl
  | succ r ih => exact ih (Entrance.duplicate (S := Sites) x)

theorem supply_eq (r : ℕ) (A : Ports) :
    (panel.load ∘ Entrance.repetition Sites r ∘ liftBit.load) =
      supply (A := A) r := by
  funext x i
  let y : LevelReduction.Wire (grid A U) bit := Entrance.duplicate x
  change bitPattern (Entrance.repetition Sites r (Q := fieldPorts 17) (digit ∘ y) i.1) i.2 =
    Entrance.repetition Sites r y i.1
  rw [digit_repetition]
  exact panel_digit _ _

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
