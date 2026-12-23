/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.File.Widen
import FTQCLean.FT.AharonovBenOr.Hardware.Dimension.Digits

/-!
# Printing digit adapters on the two circuit boundaries
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

theorem index_unroll {N : Alphabet (words S T)} (u : Net N I A B) (f : I → J) :
    (u.index f).unroll = u.unroll.index f := by
  induction u with
  | gate => rfl
  | thenDo u v hu hv =>
    rw [Net.index, Net.unroll, Net.unroll, Net.index, hu, hv]
  | both u v hu hv =>
    rw [Net.index, Net.unroll, Net.unroll, Net.index, Net.index, hu, hv]
  | wires u i o hu =>
    rw [Net.index, Net.unroll, Net.unroll, Net.index, hu]

variable (a : Adapter Q (words S T))

def digits (G : Alphabet Q) : Widen G (a.gates G) S id where
  net := a.expand
  label f := f
  index u f := by
    rw [Adapter.expand, Adapter.expand, Net.guard_index, index_unroll]
    rfl
  serial _ _ := rfl
  parallel _ _ := rfl
  wires _ _ _ := rfl

def digitGate (G : Alphabet Q) (g : G.Symbol) :=
  specify (Net.gate (G := a.gates G) () g) ((natural_order (G.input g)).blocks S)
    ((natural_order (G.output g)).blocks S)

def digitFile (G : Alphabet Q) := replace (digitGate a G) (Fintype.card S)

theorem digit_file {u : Net G J A B} {x y l} (h : Spells u x y l) :
    Spells (a.expand u) (blocksOf S x) (blocksOf S y) (digitFile a G l) := by
  apply (digits a G).spells (digitGate a G) _ h
  intro J j g
  exact specified (Net.gate (G := a.gates G) j g) ((natural_order (G.input g)).blocks S)
    ((natural_order (G.output g)).blocks S)

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
