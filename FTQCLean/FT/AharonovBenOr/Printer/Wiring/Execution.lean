/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Endpoints

/-!
# Operational meaning of a protected job with three classical machines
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

/-- The printer emits the schedule. The initializer and measurement
processor operate on the pins of precisely that schedule. Accuracy holds
for every result of those machines, including every measurement word
outside the classical code. -/
structure Execution {K W : Alphabet bit} (M : Printer K W) (L R : Processor)
    (C : Entrance.Budget) {A B : Ports} (u : Net K J A B) (n k r : ℕ) {D : Ports}
    (z : Rows W D (bundle r A) (bundle r B)) (q ε : ℝ) : Prop where
  printed : M.Fabricates u k z (orderBits r A) (orderBits r B)
  once : z.net.events.Nodup
  timed : z.net.Timed
  cost : C.Holds u z.net n ε
  start : ∀ x : LevelReduction.Wire A bit,
    L.Runs M.read (query u k) (logicalWord x) (hardwareWord r (supply r x))
  finish : ∀ y : LevelReduction.Wire (bundle r B) bit,
    R.Runs M.read (query u k) (hardwareWord r y) (logicalWord (tallyBits r B y))
  accurate : ∀ (x : LevelReduction.Wire A bit) (w : LevelReduction.Wire (bundle r A) bit),
    L.Runs M.read (query u k) (logicalWord x) (hardwareWord r w) →
    ∀ g : LevelReduction.Wire (bundle r B) bit → LevelReduction.Wire B bit,
    (∀ y, R.Runs M.read (query u k) (hardwareWord r y) (logicalWord (g y))) →
    ∀ (O : Type) [Fintype O] [DecidableEq O] (f : LevelReduction.Wire B bit → O),
      physicalAccuracy z w (f ∘ g) (Entrance.expected u x f) q ε

variable {K W : Alphabet bit} {A B : Ports} {u : Net K J A B}
    {M : Printer K W} {C : Entrance.Budget} {L R : Processor}
    {n k r : ℕ} {D : Ports} {z : Rows W D (bundle r A) (bundle r B)} {q ε : ℝ}

theorem ProtectedFile.execute (h : ProtectedFile M C u n k r z q ε)
    (hl : ∀ x : LevelReduction.Wire A bit,
      L.Runs M.read (query u k) (logicalWord x) (hardwareWord r (supply r x)))
    (hr : ∀ y : LevelReduction.Wire (bundle r B) bit,
      R.Runs M.read (query u k) (hardwareWord r y) (logicalWord (tallyBits r B y))) :
    Execution M L R C u n k r z q ε := by
  refine ⟨h.printed, h.once, h.timed, h.cost, hl, hr, ?_⟩
  intro x w hw g hg O _ _ f
  have he : w = supply r x := hardware_inj r A (Processor.unique hw (hl x))
  have hd : g = tallyBits r B :=
    funext fun y => logical_inj B (Processor.unique (hg y) (hr y))
  rw [he, hd]
  exact h.robust x O f

theorem Execution.protectedFile (h : Execution M L R C u n k r z q ε) :
    ProtectedFile M C u n k r z q ε :=
  ⟨h.printed, h.once, h.timed, h.cost,
    fun x => h.accurate x _ (h.start x) _ h.finish⟩

theorem Execution.distribution (h : Execution M L R C u n k r z q ε)
    (x : LevelReduction.Wire A bit) :
    physicalAccuracy z (supply r x) (tallyBits r B) (Entrance.expected u x id) q ε :=
  h.protectedFile.robust x _ id

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
