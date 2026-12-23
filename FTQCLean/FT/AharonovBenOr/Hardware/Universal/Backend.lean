/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.Approximation
import FTQCLean.FT.AharonovBenOr.Compiler.Circuit.CompilerSimulation
import FTQCLean.FT.AharonovBenOr.Network.Implementation.Transfer

/-!
# The noisy target translation at fixed accuracy

Each synthesized block is contracted to a single CPTP replacement of
the intended gate. This includes blank, trace and idle locations. It
requires no inverse channel or factorization of a leakage operation.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}

namespace Backend

variable (L : Backend G H q)

def threshold : ℝ := reducedRate q (min (q / 2) 1) L.slots

theorem positive (hq : 0 < q) : 0 < L.threshold :=
  reducedRate_pos _ (lt_of_le_of_lt (min_le_left _ _) (by linarith))

variable [DecidableEq J]

def execute (z : Net G J A B) := L.compiler.compile z

theorem costs (z : Net G J A B) (hn : z.events.Nodup) (ht : z.Timed) :
    (L.execute z).Numbered ∧ (L.execute z).Timed ∧
    (L.execute z).ticks = z.ticks * L.ticks ∧ (L.execute z).space ≤ z.space * L.width ∧
    (L.execute z).events.length ≤ z.events.length * L.slots :=
  L.schedule.compile z hn ht

theorem transfer [Fintype O] [DecidableEq O] (hq : 0 < q)
    {z : Net G J A B} {x : Wire A Q} {f : Wire B Q → O} {p : O → ℝ}
    (h : z.LocalOutput x f p q ε) :
    (L.execute z).LocalOutput x f p L.threshold ε := by
  intro η hη hr d hd
  have hh := L.schedule.contract_close L.close hη (hd.via (L.compiler.expand z).enumerate)
  have hx := h _ (by positivity : 0 ≤ (L.slots : ℝ) * η + min (q / 2) 1)
    (effective_rate hη hr) _ hh
  rw [execute, Implementation.compile, Net.noisy, Net.packed_run, L.compiler.run_expand]
  exact hx

end Backend

end

end FTQCLean.AharonovBenOr.LevelReduction
