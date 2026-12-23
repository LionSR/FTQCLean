/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Raw.Deployment
import FTQCLean.FT.AharonovBenOr.Printer.Raw.Count
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Robust

/-!
# A single realized table for every raw symbol and every conforming hardware layout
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

open Turing CircuitCode PhysicalClock

local notation "Period" => Entrance.cycleTime sourceLoader sourceDecoder frame.machineTime
local notation "Storage" => Entrance.workspace sourceLoader sourceDecoder synchronized.capacity

variable {T : Ports} {K W : Alphabet T} {w d k : ℕ}
variable {M : Printer K W} {C : Entrance.Budget} {u : Net K J A B}
    {a : Adapter T (words T Q₁)} {g : Adapter Q₁ (words Q₁ T)}
    {s : ℕ} {l : List (Token W.Symbol)} {p : CircuitCode.Wiring W}

structure QuditFile (M : Printer K W) (C : Entrance.Budget)
    (u : Net K J A B) (s k r : ℕ)
    (g : Adapter Q₁ (words Q₁ T)) (a : Adapter T (words T Q₁))
    (l : List (Token W.Symbol)) (p : CircuitCode.Wiring W) (μ ε : ℝ) : Prop where
  printed : M.Halts (query u k) l
  parsed : l.foldl CircuitCode.Wiring.next [] = [p]
  volume : CircuitCode.count l = p.size
  inputs : p.inputs = Fintype.card A * Fintype.card T * 13 ^ r * 17
  outputs : p.outputs = Fintype.card B * Fintype.card T * 13 ^ r * 17
  realized : ∃ (I : Ports) (z : Rows W I (ports T r A) (ports T r B)),
    FitsTable p.table z (hardwareOrder T Sites Q₁ r A) (hardwareOrder T Sites Q₁ r B)
  every : ∀ (I : Type) [DecidableEq I] (X Y : Ports) (v : Rows W I X Y)
      (b : X → ℕ) (d : Y → ℕ), FitsTable p.table v b d →
    v.net.events.Nodup ∧ v.net.Timed ∧ v.net.events.length = p.size ∧ v.net.ticks = p.ticks ∧
    C.Holds u v.net s ε ∧
    ∃ (i : ports T r A ≃ X) (o : ports T r B ≃ Y),
      (∀ j, hardwareOrder T Sites Q₁ r A j = b (i j)) ∧
      (∀ j, hardwareOrder T Sites Q₁ r B j = d (o j)) ∧
      ∀ (x : LevelReduction.Wire A T) (O : Type) [Fintype O] [DecidableEq O]
        (f : LevelReduction.Wire B T → O),
        physicalAccuracy v (move T i (Entrance.copies Sites T Q₁ r x))
          (f ∘ readQudits g a r B ∘ (move T o).symm) (Entrance.expected u x f) μ ε

theorem QuditFile.unique (h : QuditFile M C u s k r g a l p μ ε)
    {l' : List (Token W.Symbol)} {p' : CircuitCode.Wiring W}
    (hl : M.Halts (query u k) l') (hp : l'.foldl CircuitCode.Wiring.next [] = [p']) :
    l' = l ∧ p' = p := by
  have he := hl.canonical h.printed
  rw [he, h.parsed] at hp
  exact ⟨he, (List.cons.inj hp).1.symm⟩

theorem QuditFile.bounds (h : QuditFile M C u s k r g a l p μ ε) :
    (CircuitCode.count l : ℝ) ≤ u.events.length * C.size.cost u.events.length ε ∧
    (p.ticks : ℝ) ≤ u.ticks * C.time.cost u.events.length ε := by
  obtain ⟨I, z, hz⟩ := h.realized
  obtain ⟨_, _, hs, ht, hc, _⟩ := h.every I _ _ z _ _ hz
  rw [h.volume, ← hs, ← ht]
  exact ⟨hc.size, hc.time⟩

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
