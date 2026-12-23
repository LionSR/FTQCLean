/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Press.Transport
import FTQCLean.FT.AharonovBenOr.Printer.Request.Preserve

/-!
# Every realization of a printed table meets the physical threshold
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Press

open Stored CircuitCode FinitePrecision.BitTime

variable {x : Q} {ε μ : ℝ} {W : Target.SetUp Q}

open Seam CircuitCode.Concise
open TwoBlockSumBoundary.PolynomialFrame.Thirteen (physicalAccuracy physicalAccuracy_transport)

variable {M : Printer G H} {L R : Processor} {j : ℕ} {C : Launch.Cost}
    {z : Seam.Panel H A B} {u : Net G J A B} {l : List (Token H.Symbol)}
    {p : CircuitCode.Wiring H} {a : z.pins → ℕ} {b : z.outputs → ℕ}

variable [Nonempty Q] [DecidableEq I] {f : X → ℕ} {g : Y → ℕ} {v : Rows H I X Y}

/-- The two processors have a unique result for each possible input
word and each physical measurement. Every pair of such computed maps
works on the supplied hardware table. -/
theorem Delivery.install (h : Delivery M L R C u j n l p z μ ε)
    (ht : FitsTable p.table v f g) :
    let q := query (compact u) j
    v.net.events.Nodup ∧ v.net.Timed ∧ C.program.Holds u v.net u.space ε ∧
    v.net.ticks = p.ticks ∧ v.net.events.length = p.size ∧
    (∀ x : Wire A Q, ∃! y : Wire X Q,
      RunsIn (T := Q) L M.read q (letters x) (symbols ht.first y) n) ∧
    (∀ y : Wire Y Q, ∃! b : Wire B Q,
      RunsIn (T := Q) R M.read q (symbols ht.last y) (letters b) n) ∧
    ∀ (x : Wire A Q) (y : Wire X Q),
    RunsIn (T := Q) L M.read q (letters x) (symbols ht.first y) n →
    ∀ b : Wire Y Q → Wire B Q,
    (∀ v, RunsIn (T := Q) R M.read q (symbols ht.last v) (letters (b v)) n) →
    ∀ (O : Type) [Fintype O] [DecidableEq O] (a : Wire B Q → O),
      physicalAccuracy v y (a ∘ b) (Entrance.expected u x a) μ ε := by
  intro q
  obtain ⟨_, _, hh⟩ := h.link
  obtain ⟨i, o, _, _, hi, ho, he⟩ := hh.graph.exchange hh.input hh.output ht
  obtain ⟨hn, hu, hc⟩ := he.billing h.cost.work
  have hb : C.program.Holds u v.net u.space ε := by
    refine ⟨?_, ?_, ?_⟩
    · simpa only [(compact_cost u).1, (compact_cost u).2.2.1] using hc.space
    · simpa only [(compact_cost u).1, (compact_cost u).2.1] using hc.time
    simpa only [(compact_cost u).1] using hc.size
  obtain ⟨hl, hr⟩ := hh.transfer ht i o hi ho
  have hs := h.total
  dsimp only [spent] at hs
  have hL : L.cost.eval (input M.read (query (compact u) j)).length ≤ n := by omega
  have hR : R.cost.eval (input M.read (query (compact u) j)).length ≤ n := by omega
  have li (x) := enlarge (hl x) hL
  have ro (b) := enlarge (hr b) hR
  refine ⟨hn, hu, hb, he.clock.symm.trans hh.graph.ticks.symm, he.size.2, ?_, ?_, ?_⟩
  · exact fun x => ⟨_, li x, fun _ hw => symbols_inj ht.first (runs_unique hw (li x))⟩
  · exact fun b =>
      ⟨_, ro b, fun _ hw => symbols_inj (natural_order B) (runs_unique hw (ro b))⟩
  intro x y hy b h' O _ _ a
  have ei : y = move Q i (x ∘ z.source) := symbols_inj ht.first (runs_unique hy (li x))
  have eo : b = z.read ∘ (move Q o).symm := funext fun v =>
    symbols_inj (natural_order B) (runs_unique (h' v) (ro v))
  rw [ei, eo]
  simpa only [Entrance.expected, compact_ideal] using transported he h.noise x a

end Press

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
