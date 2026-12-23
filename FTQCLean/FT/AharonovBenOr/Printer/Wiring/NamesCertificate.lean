/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Names.ProgramOutput
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.NamesFileSemantics
import FTQCLean.FT.AharonovBenOr.Printer.Names.Coin

/-!
# A single-event probability identifiable from a finite description
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.GateNames

noncomputable section

open Turing StateTransition FinitePrecision.BitTime

variable {α β L J : Type} {n m k : ℕ}

open LevelReduction CircuitCode

abbrev Report (H : Alphabet CSSGates.bit) :=
  ProgramCode × Bits × (H.Symbol → Bits)

/-- Only one scalar prediction at each accuracy. No bound on runtime, gate
count, space, ancillas or path length, and no requirement of fault tolerance. -/
def Predicts (H : Alphabet CSSGates.bit) (r : Report H) (x : ℝ) :=
  Function.Injective (file r.2.2) ∧ ∀ ε : ℝ, 0 < ε →
    ∃ (I : Ports) (v : Net H I wires wires),
      r.1.Output (pair (unary (Program.request ε)) r.2.1) (file r.2.2 (encode v)) ∧
        |Entrance.expected v high id low - bias x| ≤ ε

theorem Predicts.unique {H : Alphabet CSSGates.bit} {r : Report H} {x y : ℝ}
    (h : Predicts H r x) (g : Predicts H r y) : x = y := by
  apply bias_injective
  by_contra hne
  let δ := |bias x - bias y| / 3
  have hp : 0 < δ := div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by norm_num)
  obtain ⟨I, u, hu, hx⟩ := h.2 δ hp
  obtain ⟨J, v, hv, hy⟩ := g.2 δ hp
  have he := same_ideal h.1 (hu.unique hv)
  unfold Entrance.expected at hx hy
  rw [he] at hx
  have hl : |bias x - bias y| ≤ δ + δ := by
    apply abs_le.mpr
    obtain ⟨hx₁, hx₂⟩ := abs_le.mp hx
    obtain ⟨hy₁, hy₂⟩ := abs_le.mp hy
    constructor <;> linarith
  unfold δ at hp hl
  linarith

theorem predicts {H : Alphabet CSSGates.bit} {x : ℝ}
    (h : Efficient (Target.source (withCoin x)) H) : ∃ r, Predicts H r x := by
  obtain ⟨a, b, w, d, M, p, _, hb, _, hc⟩ := h
  refine ⟨⟨program M, file a (encode (toss x)), b⟩, hb, fun ε hp => ?_⟩
  obtain ⟨I, v, hv, hm⟩ := hc (toss x) (toss_timed x) ε hp
  refine ⟨I, v, program_outputs _ hm, ?_⟩
  rw [← toss_probability x]
  exact (Finset.single_le_sum (f := fun i =>
    |Entrance.expected v high id i - Entrance.expected (toss x) high id i|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ low)).trans (hv.output high id)

end

end FTQCLean.AharonovBenOr.GateNames
