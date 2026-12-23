/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.File.Grid
import FTQCLean.FT.AharonovBenOr.Printer.File.Replace

/-!
# Correctness of bit-file expansion at a grid boundary
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

variable {Z : Type → Type}

theorem Widen.spells (W : Widen G K S Z) (c : G.Symbol → List (Token K.Symbol))
    (hc : ∀ (J : Type) (j : J) (g : G.Symbol),
      Spells (W.net (Net.gate (G := G) j g))
        (blocksOf S (position (G.input g))) (blocksOf S (position (G.output g))) (c g))
    {u : Net G J A B} {x y l} (h : Spells u x y l) :
    Spells (W.net u) (blocksOf S x) (blocksOf S y) (replace c (Fintype.card S) l) := by
  induction h with
  | gate j g => rw [replace_gate]; exact hc _ j g
  | seq _ _ h k =>
    rw [W.serial, replace_serial]
    exact h.seq k
  | par _ _ h k =>
    rw [W.parallel, replace_adjacent]
    have hr := (h.par k).wires (splitGrid _ _ S) (splitGrid _ _ S)
    rw [← concatenate_blocks, ← concatenate_blocks]
    exact hr
  | wires _ i o h =>
    rw [W.wires]
    exact h.wires (gridMove S i) (gridMove S o)
  | numbers _ i o h =>
    rw [replace_route]
    exact h.numbers (i.stretch _) (o.stretch _)
  | tiles _ p z i o h =>
    rw [replace_tiles]
    have h₁ := i.blocks S
    have h₂ := o.blocks S
    rw [← product_blocks] at h₁ h₂
    have hr := h.tiles (W.tiles p) z h₁ h₂
    rw [product_blocks, product_blocks] at hr
    exact hr

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
