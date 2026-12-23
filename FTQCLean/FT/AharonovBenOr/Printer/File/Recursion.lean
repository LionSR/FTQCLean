/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.File.Ends
import FTQCLean.FT.AharonovBenOr.Network.Basis.Masked

/-!
# The protected computation as a finite recursion on files

Maintain the input and output widths, the whole front including
all input panels, and the decoder suffix. One pass updates both
halves and pays for a complete copy of each new panel.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

abbrev Buffer (E : Type) := (ℕ × ℕ) × List (Token E) × List (Token E)

def regionOrder (S : Ports) : (r : ℕ) → {A : Ports} → (A → ℕ) → (region S r A → ℕ)
  | 0, _, x => x
  | r + 1, _, x => regionOrder S r (blocksOf S x)

theorem Numbering.region {x : A → ℕ} (h : Numbering (A := A) x) (S : Ports) (r : ℕ) :
    Numbering (A := LevelReduction.region S r A) (regionOrder S r x) := by
  induction r generalizing A with
  | zero => exact h
  | succ r ih => exact ih (h.blocks S)

variable (P : Book G S m) (F R : Reader G S m)

def pass (b : Buffer G.Symbol) : Buffer G.Symbol :=
  ((b.1.1 * Fintype.card S, b.1.2 * Fintype.card S),
    panelFile F b.1.1 ++ growFile P b.2.1 ++ [serial], endFile P R b.1.2 b.2.2)

def completeBuffer (b : Buffer E) := finishFile b.2.1 b.2.2

def protect (r n k : ℕ) (l : List (Token G.Symbol)) :=
  completeBuffer ((pass P F R)^[r] ((n, k), l, []))

variable [Nonempty S] [Nonempty A] [Nonempty B]

theorem execute_file {u : Net G J A B} {v : Terminal G J B} {x y l k}
    (e : A ↪ J) (h : Spells u x y l) (g : tailFile v y k) (r : ℕ) :
    Spells ((v.compile P R r).finish (Entrance.compile P F r e u))
      (regionOrder S r x) (regionOrder S r y)
      (completeBuffer ((pass P F R)^[r] ((Fintype.card A, Fintype.card B), l, k))) := by
  induction r generalizing J A B l k with
  | zero => exact g.close h
  | succ r ih =>
    have ht := (panel_file F e h.numbered.1).seq (grow_file P h)
    have hu := ih (F.below e) ht (g.more P R h.numbered.2)
    rw [grid_card, grid_card] at hu
    rw [Function.iterate_succ_apply]
    exact hu

theorem protect_file {u : Net G J A B} {x y l} [DecidableEq J]
    (h : Spells u x y l) (r : ℕ) :
    Spells (Entrance.physical P F R r u)
      (regionOrder S r x) (regionOrder S r y)
      (protect P F R r (Fintype.card A) (Fintype.card B) l) := by
  have hu : Spells (Entrance.front u) x y l := h.index _
  have ht : tailFile (Terminal.root G (Entrance.final J A B)) y [] := rfl
  have he := execute_file P F R (Entrance.initial J A B) hu ht r
  have he' := he.index (address m r ((J ⊕ A) ⊕ B))
  exact he'.index (Entrance.addressed P F R r u).enumerate

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
