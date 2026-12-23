/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Billing
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Run

/-!
# Correctness for externally assigned pins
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

theorem physicalAccuracy_transport {Q A B X Y : Ports} {W : Alphabet Q}
    [DecidableEq J] [DecidableEq I] {u : Rows W J A B} {v : Rows W I X Y}
    {i : A ≃ X} {o : B ≃ Y} {f : J → ℕ} {g : I → ℕ} {n : ℕ} {q ε : ℝ}
    {O : Type} [Fintype O] [DecidableEq O] {ideal : O → ℝ}
    {x : LevelReduction.Wire A Q} {a : LevelReduction.Wire B Q → O}
    {b : LevelReduction.Wire Y Q → O}
    (h : Exchange u v i o f g n) (he : ∀ y, a y = b (move Q o y))
    (hp : physicalAccuracy u x a ideal q ε) :
    physicalAccuracy v (move Q i x) b ideal q ε := by
  constructor
  · intro Ω _ P hr d
    obtain ⟨R, c, hc, eq⟩ := h.stochastic x a b he P hr d
    rw [← eq]
    exact hp.1 Ω R hc c
  intro η h₀ h₁ d hd
  obtain ⟨c, hc, eq⟩ := h.coherent x a b he d hd
  rw [← eq]
  exact hp.2 η h₀ h₁ c hc

/-- Every requested input and every measured word has an actual result.
The accuracy clause ranges over all results of those computations. -/
structure Installed {K W : Alphabet bit} (M : Printer K W) (L R : Processor)
    (C : Entrance.Budget) {A B : Ports} (u : Net K J A B) (n k : ℕ) (p : Wiring W)
    [DecidableEq I] {X Y : Ports} (v : Rows W I X Y) {a : X → ℕ} {b : Y → ℕ}
    (l : FitsTable p.table v a b) (q ε : ℝ) : Prop where
  once : v.net.events.Nodup
  timed : v.net.Timed
  gates : v.net.events.length = p.size
  ticks : v.net.ticks = p.ticks
  cost : C.Holds u v.net n ε
  start : ∀ x : LevelReduction.Wire A bit, ∃ w : LevelReduction.Wire X bit,
    L.Runs M.read (query u k) (logicalWord x) (symbols l.first w)
  finish : ∃ g : LevelReduction.Wire Y bit → LevelReduction.Wire B bit,
    ∀ y, R.Runs M.read (query u k) (symbols l.last y) (logicalWord (g y))
  accurate : ∀ (x : LevelReduction.Wire A bit) (w : LevelReduction.Wire X bit),
    L.Runs M.read (query u k) (logicalWord x) (symbols l.first w) →
    ∀ g : LevelReduction.Wire Y bit → LevelReduction.Wire B bit,
    (∀ y, R.Runs M.read (query u k) (symbols l.last y) (logicalWord (g y))) →
    ∀ (O : Type) [Fintype O] [DecidableEq O] (f : LevelReduction.Wire B bit → O),
      physicalAccuracy v w (f ∘ g) (Entrance.expected u x f) q ε

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
