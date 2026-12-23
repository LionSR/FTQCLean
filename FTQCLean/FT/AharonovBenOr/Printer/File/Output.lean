/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.File.Machine

/-!
# What a machine fabrication certificate guarantees on its unique output file
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

def Printer.Fabricates (M : Printer G K) (u : Net G J A B) (k : ℕ)
    (z : Rows K I C D) (x : C → ℕ) (y : D → ℕ) :=
  ∃ l, M.Halts (query u k) l ∧ Scheduled z x y l

variable {M : Printer G K} {u : Net G J A B} {k : ℕ} {z : Rows K I C D}
    {x : C → ℕ} {y : D → ℕ} {l : List (Token K.Symbol)}

theorem Printer.Fabricates.output (h : M.Fabricates u k z x y) (ht : z.net.Timed)
    (hn : z.net.events.Nodup) (hl : M.Halts (query u k) l) :
    count l = z.net.events.length ∧
      ∃ v : Net K I C D, Spells v x y l ∧ v.Timed ∧ v.events.Nodup ∧
        CircuitCode.graph v = CircuitCode.graph z.net := by
  obtain ⟨_, hl', hs⟩ := h
  rw [hl.canonical hl']
  exact ⟨hs.occurrences, hs.graph ht hn⟩

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
