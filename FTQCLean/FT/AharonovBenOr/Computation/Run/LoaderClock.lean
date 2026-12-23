/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Run.LoaderTransfer
import FTQCLean.FT.AharonovBenOr.Computation.Procedure.BlankColumn
import FTQCLean.FT.AharonovBenOr.Computation.Procedure.DiscardColumn

/-!
# Timed preparation, transversal control, and removal of the repeated input
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open Target

variable {W : SetUp Q} {c : Code Q S}

namespace Definition20

variable (h : Definition20 (alphabet W) W S q ℓ)
    (D : Control (alphabet W).clocked) [Nonempty S]

def eraseControls (W : SetUp Q) (S : Ports) [Nonempty S] :
    Script (alphabet W).clocked S start :=
  (discardLine W S).wires (Panel.oneRow S).symm (emptyInput S).symm

def loader : Script (alphabet W).clocked S S :=
  let idle := delayBlock (alphabet W) S
  let first := ((passes idle (h.prepare.ticks - 1)).both h.prepare).wires
    (Control.entry S) (Equiv.refl _)
  let last := ((eraseControls W S).both idle).wires (Equiv.refl _) (Control.exit S)
  (first.thenDo (D.row S)).thenDo last

theorem loader_time : (h.loader D).Timed := by
  have ht := delayBlock_timed (alphabet W) S
  have hl := delayBlock_ticks (alphabet W) S
  have he : (eraseControls W S).ticks = 1 := by
    change (discardLine W S).ticks = _
    exact (Net.forget_ticks _).trans (line_tick (G := (alphabet W).clocked)
      (some Instruction.discard) (Fintype.equivFin S).toEmbedding).ticks
  refine ⟨⟨⟨passes_timed ht _, h.prepareSpread.choose, ?_⟩, D.row_timed S⟩,
    discard_timed W S, ht, he.trans hl.symm⟩
  rw [passes_time, hl, mul_one, Nat.sub_add_cancel h.prepare.ticks_pos]

end Definition20

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
