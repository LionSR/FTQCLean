/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.File.Simulation

/-!
# The compiled protected file describes the clock used by both guarantees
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
local instance jrjoint2088Inst1 : Nonempty (positionsOf (Fin 13)).Carrier :=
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

def orderBits (r : ℕ) (A : Ports) : bundle r A → ℕ := hardwareOrder U Sites five r A

/-- Keep exactly the equality test used to form the events of this installation. -/
def deploymentPorts {I : Type} {inst : DecidableEq I} [Fintype I] {C D : Ports}
    {u : Net K J A B} {z : Rows W I C D}
    {s : LevelReduction.Wire A bit → LevelReduction.Wire C bit}
    {f : LevelReduction.Wire D bit → LevelReduction.Wire B bit}
    {w d a b c g h j l n : ℕ} {q ε : ℝ}
    (_ : @Entrance.JointCompiled bit A B C D K J bit W I inst
      u z s f w d a b c g h j l n q ε) : Ports :=
  @Ports.of I _ inst

theorem deployed_file (Y : JointBackend H W Count) (u : Net K J A B) (ht : u.Timed) (k : ℕ) :
    let c := offset w d
    let r := rounds c k u.events.length
    let ε := reserve c k u.events.length
    ∃ (I : Ports) (z : Rows W I (bundle r A) (bundle r B)),
      Scheduled z (orderBits r A) (orderBits r B)
        (printHardware liftBit panel R sourceBook sourceLoader sourceDecoder Y.compiler c
          (query u k)) ∧
      Entrance.JointCompiled u z (supply r) (tallyBits r B) (work w d) d 13 Count
        Period Storage 5 Y.slots Y.ticks (5 * Y.width) Y.threshold ε := by
  let c := offset w d
  have hv := compiled_simulation R u ht k
  let p := panel.expand (protectedNet liftBit R sourceBook sourceLoader sourceDecoder c u k)
  let e := Y.clock p ((panel.timed _).mpr hv.clock) (by rw [panel.events]; exact hv.packed.once)
  have hz := hv.deploy_both (c := polynomialCoding frame positive radius)
    (frame.full_rule positive radius Thirteen.single) (frame.polynomial_margin positive radius)
    (frame.full_writes positive radius Thirteen.single)
    (frame.full_correct positive radius Thirteen.single)
    (frame.full_aligned positive radius Thirteen.single) (polynomial_complete _)
    (reserve_pos _ _ _) Y e
  rw [supply_eq, show Fintype.card LevelReduction.one = 1 by decide,
    show Fintype.card five = 5 by decide, show Fintype.card Sites = 13 by decide,
    Nat.one_mul, Nat.one_mul] at hz
  exact ⟨deploymentPorts hz, e.rows,
    scheduled_file liftBit panel R sourceBook sourceLoader sourceDecoder Y.compiler c u k e, hz⟩

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
