/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Terminals.Compilation

/-!
# Cost and distribution of the executed hardware with its actual terminal programs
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

theorem QuditIssued.resources (h : QuditIssued M L R C u s k r g a l p μ ε) :
    (p.inputs : ℝ) ≤ s * C.space.cost u.events.length ε ∧
    (p.outputs : ℝ) ≤ s * C.space.cost u.events.length ε ∧
    (CircuitCode.count l : ℝ) ≤ u.events.length * C.size.cost u.events.length ε ∧
    (p.ticks : ℝ) ≤ u.ticks * C.time.cost u.events.length ε := by
  obtain ⟨I, z, hz⟩ := h.file.realized
  have hc := (h.installed hz).cost.space
  refine ⟨?_, ?_, h.file.bounds⟩
  · have hi : p.inputs = Fintype.card (ports T r A) := hz.inputs
    rw [hi]
    exact (Nat.cast_le.mpr (Entrance.input_space z.net)).trans hc
  have ho : p.outputs = Fintype.card (ports T r B) := by
    simpa only [CircuitCode.Wiring.table, List.length_ofFn] using hz.outputs
  rw [ho]
  exact (Nat.cast_le.mpr z.net.output_space).trans hc

variable [DecidableEq I] {X Y : Ports} {x : X → ℕ} {y : Y → ℕ}
    {v : Rows W I X Y} {ht : FitsTable p.table v x y}

theorem QuditInstalled.run (h : QuditInstalled M L R C u s k p v ht μ ε) :
    ∃ (input : LevelReduction.Wire A T → LevelReduction.Wire X T)
      (read : LevelReduction.Wire Y T → LevelReduction.Wire B T),
      (∀ z, L.applies (T := T) M.read (query u k) (rawWord z) (symbols ht.first (input z))) ∧
      (∀ t, R.applies (T := T) M.read (query u k) (symbols ht.last t) (rawWord (read t))) ∧
      ∀ z, physicalAccuracy v (input z) read (Entrance.expected u z id) μ ε := by
  choose i hi using h.start
  obtain ⟨o, ho⟩ := h.finish
  exact ⟨i, o, hi, ho, fun z => h.accurate z _ (hi z) o ho _ id⟩

theorem QuditInstalled.pin_unique (h : QuditInstalled M L R C u s k p v ht μ ε)
    (z : LevelReduction.Wire A T) :
    ∃! q : LevelReduction.Wire X T,
      L.applies (T := T) M.read (query u k) (rawWord z) (symbols ht.first q) := by
  obtain ⟨q, hq⟩ := h.start z
  exact ⟨q, hq, fun _ hw => symbols_inj ht.first (Processor.deterministic hw hq)⟩

theorem QuditInstalled.word_unique (h : QuditInstalled M L R C u s k p v ht μ ε)
    (z : LevelReduction.Wire Y T) :
    ∃! q : LevelReduction.Wire B T,
      R.applies (T := T) M.read (query u k) (symbols ht.last z) (rawWord q) := by
  obtain ⟨o, ho⟩ := h.finish
  exact ⟨o z, ho z,
    fun _ hw => symbols_inj (natural_order B) (Processor.deterministic hw (ho z))⟩

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
