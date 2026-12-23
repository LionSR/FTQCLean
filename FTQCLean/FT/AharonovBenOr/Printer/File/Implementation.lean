/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.File.Widen
import FTQCLean.FT.AharonovBenOr.Network.Implementation.Cost

/-!
# Preserving the ordered file under substitution of timed hardware
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

variable (Y : Implementation G H m)

theorem index_expand (u : Net G I A B) (f : I → J) :
    Y.expand (u.index f) = (Y.expand u).index (Prod.map f id) := by
  induction u with
  | gate j g =>
    rw [Net.index, Implementation.expand, Implementation.expand, indexed]
    rfl
  | thenDo u v hu hv | both u v hu hv =>
    rw [Net.index, Implementation.expand, Implementation.expand, Net.index, hu, hv]
  | wires u i o hu =>
    rw [Net.index, Implementation.expand, Implementation.expand, Net.index, hu]

theorem Tiling.expand {u : Net G I A B} {v : Net G J C D} {s : Finset X}
    {a : C → X × A} {b : D → X × B} (h : Tiling u X s v a b) :
    Tiling (Y.expand u) X s (Y.expand v) a b := by
  induction h with
  | leaf i t => rw [index_expand]; exact .leaf _ _
  | side _ _ e h k => exact h.side k e
  | wires _ i o h => exact h.wires i o

def bodyFile (g : G.Symbol) := normalize (encode (Y.body g))

def expandFile := replace (bodyFile Y) 1

theorem expand_file {u : Net G J A B} {x y l} (h : Spells u x y l) :
    Spells (Y.expand u) x y (expandFile Y l) := by
  unfold expandFile
  induction h with
  | gate j g =>
    rw [replace_gate]
    exact (ordered_file (Y.body g)).index (Prod.mk j)
  | seq _ _ h k =>
    rw [replace_serial]
    exact h.seq k
  | par _ _ h k =>
    rw [replace_adjacent]
    exact h.par k
  | wires _ i o h => exact h.wires i o
  | numbers _ i o h =>
    rw [replace_route, stretch_one, stretch_one]
    exact h.numbers i o
  | tiles _ p z i o h =>
    rw [replace_tiles]
    exact h.tiles (p.expand Y) z i o

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
