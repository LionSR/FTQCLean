/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Terminals.Programs

/-!
# Determinism of the two classical runs and unconditional distribution accuracy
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
variable {M : Printer K W} {C : Entrance.Budget} {u : Net K J A B}
    {a : Adapter T (words T Q₁)} {g : Adapter Q₁ (words Q₁ T)}
    {s : ℕ} {l : List (Token W.Symbol)} {p : CircuitCode.Wiring W}
    {L R : Processor}

variable [DecidableEq I] {X Y : Ports} {x : X → ℕ} {y : Y → ℕ}
    {v : Rows W I X Y} {ht : FitsTable p.table v x y}

-- Two actually returned pin words cannot differ, including on an invalid codeword.
example (h : QuditInstalled M L R C u s k p v ht μ ε)
    (z : LevelReduction.Wire Y T) {b b' : LevelReduction.Wire B T}
    (hb : R.applies (T := T) M.read (query u k) (symbols ht.last z) (rawWord b))
    (hb' : R.applies (T := T) M.read (query u k) (symbols ht.last z) (rawWord b'))
    (he : b ≠ b') : False :=
  he ((h.word_unique z).unique hb hb')

-- The actual start and finish programs supply values for all their inputs.
example (h : QuditInstalled M L R C u s k p v ht μ ε) (z : LevelReduction.Wire A T) :
    ∃ (i : LevelReduction.Wire X T) (o : LevelReduction.Wire Y T → LevelReduction.Wire B T),
      L.applies (T := T) M.read (query u k) (rawWord z) (symbols ht.first i) ∧
      (∀ b, R.applies (T := T) M.read (query u k) (symbols ht.last b) (rawWord (o b))) ∧
      physicalAccuracy v i o (Entrance.expected u z id) μ ε := by
  obtain ⟨i, o, hi, ho, ha⟩ := h.run
  exact ⟨i z, o, hi z, ho, ha z⟩

#check QuditIssued.resources
#check QuditIssued.installed
#check QuditInstalled.pin_unique
#check QuditInstalled.word_unique
#check theorem14_qudit_machines
#check theorem14_qudit_universal
#check theorem14_qudit_executable

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
