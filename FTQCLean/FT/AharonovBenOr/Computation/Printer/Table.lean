/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Printer.Exchange
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Tableau

/-!
# Every physical layout satisfying a printed table inherits the channel estimate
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

structure OpenTable (C : Budget) (E : Polylog)
    (c : Coding Q S) (f : Adapter R (words Y Q)) (g : Adapter Q (words X T))
    (u : Net K' J A B) (r : ℕ)
    (p : CircuitCode.Wiring Z) (μ ε : ℝ) : Prop where
  inputs : p.inputs = Fintype.card (grid (region S r (grid A Y)) X)
  outputs : p.outputs = Fintype.card (grid (region S r (grid B Y)) X)
  registers : ∀ U : Ports, (Fintype.card (grid (region S r (grid U Y)) X) : ℝ) ≤
    Fintype.card U * E.cost u.events.length ε
  realized : ∃ (I : Ports) (z : Rows Z I
      (grid (region S r (grid A Y)) X) (grid (region S r (grid B Y)) X)),
    FitsTable p.table z (hardwareOrder Y S X r A) (hardwareOrder Y S X r B)
  every : ∀ (I : Type) [DecidableEq I] (U V : Ports) (v : Rows Z I U V)
      (a : U → ℕ) (b : V → ℕ), FitsTable p.table v a b →
    v.net.events.length = p.size ∧ v.net.ticks = p.ticks ∧ C.Holds u v.net u.space ε ∧
    ∃ (i : grid (region S r (grid A Y)) X ≃ U) (o : grid (region S r (grid B Y)) X ≃ V),
      (∀ j, hardwareOrder Y S X r A j = a (i j)) ∧ (∀ j, hardwareOrder Y S X r B j = b (o j)) ∧
      Implemented (inputPins (encodedPort c f g r A) i) (outputPins (decodedPort c f g r B) o)
        v u μ ε

theorem OpenOutput.table [Nonempty T] {I : Ports} {z : Rows Z I
      (grid (region S r (grid A Y)) X) (grid (region S r (grid B Y)) X)}
    (h : OpenOutput M C E c f g u k r z μ ε) {p : CircuitCode.Wiring Z}
    (hp : Indexed z.net (hardwareOrder Y S X r A) (hardwareOrder Y S X r B) p) :
    OpenTable C E c f g u r p μ ε := by
  have ha := hardware_order Y S X r A
  have hb := hardware_order Y S X r B
  refine ⟨hp.inputs, hp.outputs, h.registers, ⟨I, z, hp.layout ha hb⟩, ?_⟩
  intro L _ U V v a b hl
  obtain ⟨i, o, j, l, hi, ho, he⟩ := hp.exchange ha hb hl
  exact ⟨he.size.2, he.clock.symm.trans hp.ticks.symm, (he.billing h.resource).2.2,
    i, o, hi, ho, h.accurate.rewire he⟩

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
