/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Printer.Table
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Schedule

/-!
# The actual unique file, its parse and the resource bounds of the printed table
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

open PhysicalClock SupportedChannel SignedClock RecordChronology

open PhysicalClock Entrance CircuitCode

variable {P : Book G S m} {c : Coding Q S} {D : Companion G}
    {ε : ℝ} {a p : ℕ} {K' : Alphabet R} {u : Net K' J A B} {Z : Alphabet T}

open Turing

variable {M : Printer K' Z} {C : Budget} {E : Polylog}
    {f : Adapter R (words Y Q)} {g : Adapter Q (words X T)} {μ : ℝ}

structure OpenIssued (M : Printer K' Z) (C : Budget) (E : Polylog)
    (c : Coding Q S) (f : Adapter R (words Y Q)) (g : Adapter Q (words X T))
    (u : Net K' J A B) (k r : ℕ) (l : List (Token Z.Symbol))
    (p : CircuitCode.Wiring Z) (μ ε : ℝ) :
    Prop where
  printed : M.Halts (query u k) l
  parsed : l.foldl CircuitCode.Wiring.next [] = [p]
  volume : count l = p.size
  runs : OpenTable C E c f g u r p μ ε

theorem OpenOutput.issue [Nonempty T] {I : Ports} {z : Rows Z I
      (grid (region S r (grid A Y)) X) (grid (region S r (grid B Y)) X)}
    (h : OpenOutput M C E c f g u k r z μ ε) :
    ∃ l p, OpenIssued M C E c f g u k r l p μ ε := by
  obtain ⟨l, hl, hs⟩ := h.file
  obtain ⟨p, hp, hz⟩ := hs.parse h.accurate.once
  obtain ⟨j, hj, _⟩ := hz.realize
  have he := hj.length_eq
  rw [List.length_map, List.length_range] at he
  exact ⟨l, p, hl, hp [], hs.occurrences.trans he, h.table hz⟩

variable {l : List (Token Z.Symbol)} {p : CircuitCode.Wiring Z}

theorem OpenIssued.unique (h : OpenIssued M C E c f g u k r l p μ ε)
    {l' : List (Token Z.Symbol)} {p' : CircuitCode.Wiring Z} (hl : M.Halts (query u k) l')
    (hp : l'.foldl CircuitCode.Wiring.next [] = [p']) : l' = l ∧ p' = p := by
  have he := hl.canonical h.printed
  rw [he, h.parsed] at hp
  exact ⟨he, (List.cons.inj hp).1.symm⟩

theorem OpenIssued.bounds (h : OpenIssued M C E c f g u k r l p μ ε) :
    (count l : ℝ) ≤ u.events.length * C.size.cost u.events.length ε ∧
    (p.ticks : ℝ) ≤ u.ticks * C.time.cost u.events.length ε := by
  obtain ⟨J, z, hz⟩ := h.runs.realized
  obtain ⟨hv, ht, hc, _⟩ := h.runs.every J _ _ z _ _ hz
  rw [h.volume, ← hv, ← ht]
  exact ⟨hc.size, hc.time⟩

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
