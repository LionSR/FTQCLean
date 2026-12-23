/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Installation

/-!
# A total hardware program with universal realization semantics

The quantifier over realizations is accompanied by a witness for the
very same finite table. Neither the circuit syntax nor the labels of
that witness constrain another realization.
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

structure Issued {K W : Alphabet bit} (M : Printer K W) (L R : Processor)
    (C : Entrance.Budget) {A B : Ports} (u : Net K J A B) (n k r : ℕ)
    (l : List (Token W.Symbol)) (p : Wiring W) (q ε : ℝ) : Prop where
  printed : M.Halts (query u k) l
  parsed : l.foldl Wiring.next [] = [p]
  inputs : p.inputs = Fintype.card A * (13 ^ r * 5)
  outputs : p.outputs = Fintype.card B * (13 ^ r * 5)
  realized : ∃ (D : Ports) (z : Rows W D (bundle r A) (bundle r B)),
    FitsTable p.table z (orderBits r A) (orderBits r B)
  every : ∀ (I : Type) [DecidableEq I] (X Y : Ports) (v : Rows W I X Y)
    (a : X → ℕ) (b : Y → ℕ) (h : FitsTable p.table v a b),
    Installed M L R C u n k p v h q ε

variable {K W : Alphabet bit} {A B : Ports} {u : Net K J A B}
    {M : Printer K W} {C : Entrance.Budget} {L R : Processor}
    {n k r : ℕ} {D : Ports} {z : Rows W D (bundle r A) (bundle r B)} {q ε : ℝ}
    {X Y : Ports} {v : Rows W I X Y} {a : X → ℕ} {b : Y → ℕ} {p : Wiring W}

theorem Execution.issue (h : Execution M L R C u n k r z q ε) :
    ∃ l p, Issued M L R C u n k r l p q ε := by
  obtain ⟨l, p, hl, hp, _, _, ha, hb, hz⟩ := h.schedule
  refine ⟨l, p, hl, hp, ha, hb, ⟨D, z, ?_⟩, fun _ _ _ _ _ _ _ v => h.installed hz v⟩
  exact hz.layout (ordered_hardware r A) (ordered_hardware r B)

theorem Issued.deterministic {l l' : List (Token W.Symbol)} {p' : Wiring W}
    (h : Issued M L R C u n k r l p q ε) (hl : M.Halts (query u k) l')
    (hp : l'.foldl Wiring.next [] = [p']) :
    l' = l ∧ p' = p := by
  have he := hl.canonical h.printed
  rw [he, h.parsed] at hp
  exact ⟨he, (List.cons.inj hp).1.symm⟩

theorem Issued.bounds {l : List (Token W.Symbol)}
    (h : Issued M L R C u n k r l p q ε) :
    (p.size : ℝ) ≤ u.events.length * C.size.cost u.events.length ε ∧
    (p.ticks : ℝ) ≤ u.ticks * C.time.cost u.events.length ε := by
  obtain ⟨D, z, hz⟩ := h.realized
  have s := h.every D _ _ z _ _ hz
  rw [← s.gates, ← s.ticks]
  exact ⟨s.cost.size, s.cost.time⟩

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
