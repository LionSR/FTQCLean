/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.File.Graph
import FTQCLean.FT.AharonovBenOr.Printer.File.Count
import FTQCLean.FT.AharonovBenOr.Network.Channel.Timeline

/-!
# A checked scheduled file

The physical locations, their input edges, output terminals and
tick numbers must be exactly those of the schedule that is run.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

theorem source_timed {u v : Net G J A B} (h : Reorders u v) (ht : v.Timed) :
    u.Timed := by
  induction h with
  | refl => exact ht
  | trans _ _ a b => exact a (b ht)
  | seq _ _ a b => exact ⟨a ht.1, b ht.2⟩
  | par h k a b => exact ⟨a ht.1, b ht.2.1, h.ticks.trans (ht.2.2.trans k.ticks.symm)⟩
  | ports _ _ _ e => exact e ht
  | assoc => exact ⟨⟨ht.1, ht.2.1⟩, ht.2.2⟩
  | swap u v w z h k =>
    exact ⟨⟨ht.1.1, ht.2.1⟩, ⟨ht.1.2.1, ht.2.2.1⟩, congrArg₂ Nat.add h k⟩
  | spread => exact ht

def Scheduled (z : Rows G J A B) (x : A → ℕ) (y : B → ℕ) (l : List (Token G.Symbol)) :=
  ∃ u : Net G J A B, Spells u x y l ∧ Reorders u z.net

variable {z : Rows G J A B} {x : A → ℕ} {y : B → ℕ} {l : List (Token G.Symbol)}

theorem Scheduled.graph (h : Scheduled z x y l) (ht : z.net.Timed)
    (hn : z.net.events.Nodup) :
    ∃ u : Net G J A B, Spells u x y l ∧ u.Timed ∧ u.events.Nodup ∧
      CircuitCode.graph u = CircuitCode.graph z.net := by
  obtain ⟨u, hu, e⟩ := h
  refine ⟨u, hu, ?_, e.events.nodup_iff.mpr hn, graph_preserved e⟩
  exact source_timed e ht

theorem Scheduled.occurrences (h : Scheduled z x y l) : count l = z.net.events.length := by
  obtain ⟨_, hu, e⟩ := h
  exact hu.occurrences.trans e.events.length_eq

theorem Scheduled.numbered (h : Scheduled z x y l) :
    Numbering (A := A) x ∧ Numbering (A := B) y := by
  obtain ⟨_, hu, _⟩ := h
  exact hu.numbered

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
