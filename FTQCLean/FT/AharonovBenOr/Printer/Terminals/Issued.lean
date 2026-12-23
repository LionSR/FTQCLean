/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Terminals.Pair
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Billing

/-!
# One physical wiring table and actual classical input and measurement runs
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

structure QuditIssued (M : Printer K W) (L R : Processor) (C : Entrance.Budget)
    (u : Net K J A B) (s k r : ℕ) (g : Adapter Q₁ (words Q₁ T))
    (a : Adapter T (words T Q₁)) (l : List (Token W.Symbol))
    (p : CircuitCode.Wiring W) (μ ε : ℝ) : Prop where
  file : QuditFile M C u s k r g a l p μ ε
  start : ∀ x : LevelReduction.Wire A T,
    L.applies (T := T) M.read (query u k) (rawWord x)
      (pinWord (A := A) (T := T) r (Entrance.copies Sites T Q₁ r x))
  finish : ∀ y : LevelReduction.Wire (ports T r B) T,
    R.applies (T := T) M.read (query u k) (pinWord (A := B) r y)
      (rawWord (readQudits g a r B y))

structure QuditInstalled [DecidableEq I] {X Y : Ports}
    {x : X → ℕ} {y : Y → ℕ} (M : Printer K W) (L R : Processor) (C : Entrance.Budget)
    (u : Net K J A B) (s k : ℕ) (p : CircuitCode.Wiring W) (v : Rows W I X Y)
    (h : FitsTable p.table v x y) (μ ε : ℝ) : Prop where
  once : v.net.events.Nodup
  timed : v.net.Timed
  gates : v.net.events.length = p.size
  ticks : v.net.ticks = p.ticks
  cost : C.Holds u v.net s ε
  start : ∀ z : LevelReduction.Wire A T, ∃ t : LevelReduction.Wire X T,
    L.applies (T := T) M.read (query u k) (rawWord z) (symbols h.first t)
  finish : ∃ f : LevelReduction.Wire Y T → LevelReduction.Wire B T, ∀ b,
    R.applies (T := T) M.read (query u k) (symbols h.last b) (rawWord (f b))
  accurate : ∀ (z : LevelReduction.Wire A T) (t : LevelReduction.Wire X T),
    L.applies (T := T) M.read (query u k) (rawWord z) (symbols h.first t) →
    ∀ f : LevelReduction.Wire Y T → LevelReduction.Wire B T,
    (∀ b, R.applies (T := T) M.read (query u k) (symbols h.last b) (rawWord (f b))) →
    ∀ (O : Type) [Fintype O] [DecidableEq O] (j : LevelReduction.Wire B T → O),
      physicalAccuracy v t (j ∘ f) (Entrance.expected u z j) μ ε

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
