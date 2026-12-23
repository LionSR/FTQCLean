/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Selection.Trial

/-!
# Evaluating the full replacement tests at a closed input
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

open PhysicalClock SupportedChannel

variable {W : Target.SetUp Q} {c : Code Q S} {v : Script H S S}
    {P : Book G S m} {R : Reader G S m}

open SignedClock

variable [DecidableEq J] [Fintype J] [DecidableEq (sites m r J)] [Finite O] [DecidableEq O]
    [Nonempty S] [Nonempty B] {o : B ↪ J} {u : Net G J start B}
    {a : Net G (sites m r J) (region S r B) (region S r B)}

theorem StrongTests.trial (h : StrongTests c v P R u o w r)
    (ha : ((Terminal.root G o).compile P R r).body = some a)
    (y : Wire (region S r start) Q) (f : Wire B Q → O) :
    ∃ (t : Chain m w r (univ : Finset J)) (U : Finset J) (s : Chain m w r U),
      Trial (P.compile r u) a (repeatedRead c v r B) y f (f ∘ R.ballot r B)
        (u.expected f) (fun E => t.coarse (slotsWire m r J) E = ∅)
        (fun E => s.coarse (slotsWire m r J) E = ∅) := by
  obtain ⟨t, U, s, ht, hs⟩ := h
  refine ⟨t, U, s, ?_, ?_⟩
  · intro E he X hx
    rw [← slot_record E] at hx
    have hp := ht _ he X.adjoint.map hx.mem (pull_one _ hx.tp)
    funext z
    rw [Net.expected, empty_density y, ← repeated_closed c r, born, born,
      Terminal.Records.mass_at, Terminal.Records.mass_at, X.trace_map_mul,
      (repeatedEncode c r start).trace_map_mul, hp]
  intro E he X Y hx hy
  rw [← slot_record E] at hx hy
  have hh := hs _ he O f
  have hY : Y.adjoint.map ∈ LevelReduction.cross
      (((Terminal.root G o).compile P R r).directions
        (flatten m r (marks (pull (slotsWire m r J) E)))) := by
    rw [Terminal.directions, ha]
    exact a.full_le _ hy.mem
  funext z
  rw [born, born, Terminal.Records.mass_at, Terminal.Records.mass_at, X.trace_map_mul,
    X.trace_map_mul, hh.pull_complete hY (pull_one _ hy.tp) (Net.full_le _ _ hx.mem)]

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
