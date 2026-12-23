/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Raw.Rows
import FTQCLean.FT.AharonovBenOr.Printer.File.Digits

/-!
# Preserving all later locations without any additional input conversion
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

open InputMap

def ordinaryGate (G : Alphabet Q) (g : G.Symbol) :
    List (Token (alphabet G).Symbol) := [.inl ⟨g, none⟩]

def ordinaryFile (G : Alphabet Q) := replace (ordinaryGate G) 1

theorem Tiling.ordinary {u : Net G I A B} {v : Net G J C D} {s : Finset X}
    {i : C → X × A} {o : D → X × B} (h : Tiling u X s v i o) :
    Tiling (u.primeInputs none) X s (v.primeInputs none) i o := by
  induction h with
  | leaf i t => rw [index_prime]; exact .leaf _ _
  | side _ _ hd l r => exact l.side r hd
  | wires _ i o h => exact h.wires i o

theorem Spells.ordinary {u : Net G I A B} {x y l} (h : Spells u x y l) :
    Spells (u.primeInputs none) x y (ordinaryFile G l) := by
  unfold ordinaryFile
  induction h with
  | gate j g =>
    rw [replace_gate]
    exact .gate _ _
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
    exact h.tiles p.ordinary z i o

theorem Describes.renamed {u : Net G I A B} {x y p} (h : Describes u x y p) (e : I → J) :
    Describes (u.index e) x y p := by
  refine ⟨h.inputs, h.outputs, by rw [Net.ticks_index, h.ticks], fun b => ?_⟩
  obtain ⟨a, ha, hi, hu⟩ := h.names b
  refine ⟨a.map (Prod.map e id), ?_, ?_, ?_⟩
  · rw [Multiset.map_map, Net.events_index, ← Multiset.map_coe, ← ha, Multiset.map_map]
    rfl
  · rw [Multiset.map_map]
    exact hi
  intro f hf t a
  rw [CircuitCode.indexed]
  exact hu (f ∘ e) (hf.rename _ _) t a

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
