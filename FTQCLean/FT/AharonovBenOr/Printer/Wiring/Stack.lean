/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.File.Schedule

/-!
# Read physical pins, times and gate addresses from the postfix file
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

abbrev Leads (G : Alphabet Q) := ℕ → Tip G ℕ ℕ

abbrev Drawing (G : Alphabet Q) := Leads G × Multiset (Node G ℕ ℕ)

/-- The first two arguments of `run` are the next unused gate number
and the starting tick. Only entries below `outputs` are visible. -/
structure Wiring (G : Alphabet Q) where
  inputs : ℕ
  outputs : ℕ
  ticks : ℕ
  size : ℕ
  run : ℕ → ℕ → Leads G → Drawing G

namespace Wiring

def gate (g : G.Symbol) : Wiring G where
  inputs := Fintype.card (G.input g)
  outputs := Fintype.card (G.output g)
  ticks := 1
  size := 1
  run b t a :=
    (fun j =>
      if h : j < Fintype.card (G.output g) then
        .inr (b, ⟨g, (Fintype.equivFin (G.output g)).symm ⟨j, h⟩⟩)
      else .inl 0,
      {(t, b, ⟨g, a ∘ position (G.input g)⟩)})

def seq (p q : Wiring G) : Wiring G where
  inputs := p.inputs
  outputs := q.outputs
  ticks := p.ticks + q.ticks
  size := p.size + q.size
  run b t a :=
    let x := p.run b t a
    let y := q.run (b + p.size) (t + p.ticks) x.1
    (y.1, x.2 + y.2)

def shift (n : ℕ) (a : Leads G) : Leads G := fun j => a (n + j)

def par (p q : Wiring G) : Wiring G where
  inputs := p.inputs + q.inputs
  outputs := p.outputs + q.outputs
  ticks := max p.ticks q.ticks
  size := p.size + q.size
  run b t a :=
    let x := p.run b t a
    let y := q.run (b + p.size) t (shift p.inputs a)
    (fun i => if i < p.outputs then x.1 i else y.1 (i - p.outputs), x.2 + y.2)

def route (p : Wiring G) (i o : List ℕ) : Wiring G :=
  { p with run := fun b t a =>
    let x := p.run b t (fun j => a (i.idxOf j))
    (fun j => x.1 (o[j]?.getD 0), x.2) }

def next : List (Wiring G) → Token G.Symbol → List (Wiring G)
  | s, .inl g => gate g :: s
  | q :: p :: s, .inr (0, _, _) => p.seq q :: s
  | q :: p :: s, .inr (1, _, _) => p.par q :: s
  | p :: s, .inr (2, i, o) => p.route i o :: s
  | _, _ => []

def Parses (l : List (Token G.Symbol)) (p : Wiring G) :=
  ∀ s, l.foldl next s = p :: s

theorem Parses.unique {l : List (Token G.Symbol)} {p q : Wiring G}
    (h : Parses l p) (g : Parses l q) : p = q :=
  (List.cons.inj ((h []).symm.trans (g []))).1

end Wiring

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
