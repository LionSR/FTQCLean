/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Symbols

/-!
# A fixed local rule on the consecutive rows of a classical word
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

def groups (S : Ports) (f : (S → E) → F) (zero : E) (l : List E) :=
  (List.range (l.length / Fintype.card S)).map fun i =>
    f fun j => l[i * Fintype.card S + position S j]?.getD zero

theorem groups_length (S : Ports) (f : (S → E) → F) (zero : E) (l : List E) :
    (groups S f zero l).length = l.length / Fintype.card S := by
  rw [groups, List.length_map, List.length_range]

theorem groups_word (S : Ports) [Nonempty S] (f : (S → E) → F) (zero : E)
    {x : A → ℕ} (hx : Numbering (A := A) x) (a : grid A S → E) :
    groups S f zero (symbols (hx.blocks S) a) =
      symbols hx (fun i => f (fun j => a (i, j))) := by
  have hl : (symbols (hx.blocks S) a).length / Fintype.card S = Fintype.card A := by
    rw [symbols_length, grid_card, Nat.mul_div_cancel _ Fintype.card_pos]
  apply symbols_eq hx
  · exact (groups_length _ _ _ _).trans hl
  intro i
  rw [groups, hl, List.getElem?_map, List.getElem?_range (hx.lt i), Option.map_some]
  apply congrArg some
  apply congrArg f
  funext j
  have h := symbols_at (hx.blocks S) a (i, j)
  change (symbols (hx.blocks S) a)[x i * Fintype.card S + position S j]? = _ at h
  rw [h]
  rfl

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
