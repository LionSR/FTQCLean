/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Universal
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Measures

/-!
# Auditing the compiler output without a circuit tree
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

variable {K W : Alphabet bit} {A B : Ports} {u : Net K J A B}
    {M : Printer K W} {C : Entrance.Budget} {L R : Processor}
    {n k r : ℕ} {D : Ports} {z : Rows W D (bundle r A) (bundle r B)} {q ε : ℝ}
    {X Y : Ports} {v : Rows W I X Y} {a : X → ℕ} {b : Y → ℕ} {p : Wiring W}

theorem Issued.measures {l : List (Token W.Symbol)}
    (h : Issued M L R C u n k r l p q ε) :
    p.table.nodes.card = p.size ∧ p.table.duration = p.ticks ∧
    (p.table.workspace : ℝ) ≤ n * C.space.cost u.events.length ε ∧
    (p.table.duration : ℝ) ≤ u.ticks * C.time.cost u.events.length ε ∧
    (p.table.nodes.card : ℝ) ≤ u.events.length * C.size.cost u.events.length ε := by
  obtain ⟨D, z, hz⟩ := h.realized
  have s := h.every D _ _ z _ _ hz
  rw [hz.locations, hz.duration, hz.workspace]
  exact ⟨s.gates, s.ticks, s.cost.space, s.cost.time, s.cost.size⟩

theorem Issued.no_duplicates {l : List (Token W.Symbol)}
    (h : Issued M L R C u n k r l p q ε)
    (layout : FitsTable p.table v a b) :
    v.net.events.Nodup ∧ v.net.space = p.table.workspace ∧
      v.net.ticks = p.table.duration ∧ v.net.events.length = p.table.nodes.card := by
  classical
  exact ⟨(h.every I X Y v a b layout).once, layout.workspace.symm,
    layout.duration.symm, layout.locations.symm⟩

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
