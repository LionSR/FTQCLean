/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Press.Parsing
import FTQCLean.FT.AharonovBenOr.Printer.Request.Runtime
import FTQCLean.FT.AharonovBenOr.Printer.Raw.Count
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Robust

/-!
# A parsed file, three machines, and the original source's complete cost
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

/-- The chosen layout is a witness for existence. Any physical layout
satisfying the same table can be used, by `Delivery.install` below. -/
structure Delivery (M : Printer G H) (L R : Processor) (C : Launch.Cost)
    (u : Net G J A B) (j n : ℕ) (l : List (Token H.Symbol))
    (p : CircuitCode.Wiring H) (z : Seam.Panel H A B) (μ ε : ℝ) : Prop where
  machine : M.Halts (query (compact u) j) l
  total : spent M L R (query (compact u) j) l ≤ n
  table : p.Parses l
  link : ∃ a b, Linked M L R (compact u) j z p a b
  cost : C.Holds (compact u) z ε
  noise : Launch.Physical z (compact u) μ ε

theorem Delivery.printed (h : Delivery M L R C u j n l p z μ ε) :
    let q := query (compact u) j
    (input M.read q).length + (file M.write l).length ≤ n ∧
    Nonempty (Turing.TM2OutputsInTime M.program.bundle (input M.read q)
      (some (file M.write l)) n) ∧
    OnMenu M.menu l ∧ l.foldl CircuitCode.Wiring.next [] = [p] ∧
    CircuitCode.count l = p.size ∧
    ∃ a b, FitsTable p.table z.rows a b := by
  obtain ⟨_, _, hh⟩ := h.link
  have hc := h.total
  dsimp only [spent] at hc
  refine ⟨?_, Concise.raise (M := M.program) ?_ h.machine.2, h.machine.1,
    h.table [], h.table.count_eq, _, _, hh.graph.layout hh.input hh.output⟩ <;> omega

theorem Delivery.resources (h : Delivery M L R C u j n l p z μ ε) :
    (p.inputs : ℝ) ≤ Fintype.card A * C.input.cost u.events.length ε ∧
    (p.outputs : ℝ) ≤ Fintype.card B * C.output.cost u.events.length ε ∧
    (z.rows.net.space : ℝ) ≤ u.space * C.program.space.cost u.events.length ε ∧
    (p.size : ℝ) ≤ u.events.length * C.program.size.cost u.events.length ε ∧
    (p.ticks : ℝ) ≤ u.ticks * C.program.time.cost u.events.length ε := by
  obtain ⟨_, _, hh⟩ := h.link
  have he := hh.graph.realize
  obtain ⟨f, hf, _⟩ := he
  have hv : z.rows.net.events.length = p.size := by
    simpa only [List.length_map, List.length_range] using hf.length_eq
  rw [hh.graph.inputs, hh.graph.outputs, ← hv, hh.graph.ticks]
  obtain ⟨_, _, ⟨hS, hT, hV⟩, hi, ho⟩ := h.cost
  simp only [(compact_cost u).1, (compact_cost u).2.1, (compact_cost u).2.2.1] at hS hT hV hi ho
  exact ⟨hi, ho, hS, hV, hT⟩

end Press

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
