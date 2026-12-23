/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Execution
import FTQCLean.FT.AharonovBenOr.Printer.File.Universal

/-!
# From the final machine tape back to the exact clock and predecessor records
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

theorem Execution.schedule (h : Execution M L R C u n k r z q ε) :
    ∃ (l : List (Token W.Symbol)) (p : Wiring W),
      M.Halts (query u k) l ∧ l.foldl Wiring.next [] = [p] ∧
      p.size = z.net.events.length ∧ p.ticks = z.net.ticks ∧
      p.inputs = Fintype.card A * (13 ^ r * 5) ∧
      p.outputs = Fintype.card B * (13 ^ r * 5) ∧
      Indexed z.net (orderBits r A) (orderBits r B) p := by
  obtain ⟨l, hl, hs⟩ := h.printed
  obtain ⟨p, hp, hz⟩ := hs.parse h.once
  obtain ⟨f, hf, _⟩ := hz.realize
  have he := hf.length_eq
  rw [List.length_map, List.length_range] at he
  exact ⟨l, p, hl, hp [], he.symm, hz.ticks, hz.inputs.trans (bundle_card r A),
    hz.outputs.trans (bundle_card r B), hz⟩

theorem Execution.graph (h : Execution M L R C u n k r z q ε)
    {l : List (Token W.Symbol)} {p : Wiring W}
    (hl : M.Halts (query u k) l) (hp : l.foldl Wiring.next [] = [p]) :
    Indexed z.net (orderBits r A) (orderBits r B) p := by
  obtain ⟨t, v, ht, hv, _, _, _, _, he⟩ := h.schedule
  rw [hl.canonical ht, hv] at hp
  rwa [← (List.cons.inj hp).1]

theorem Execution.same (h : Execution M L R C u n k r z q ε)
    {A' B' : Ports} {v : Rows W I A' B'} {x : A' → ℕ} {y : B' → ℕ}
    (g : M.Fabricates u k v x y) (hv : v.net.events.Nodup) :
    SameGraph z.net (orderBits r A) (orderBits r B) v.net x y z.net.events.length :=
  h.printed.same g h.once hv

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
