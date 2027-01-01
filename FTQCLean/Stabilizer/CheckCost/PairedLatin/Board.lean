/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.Latin.Prescribed

/-!
# Off-diagonal cells for a sparse check construction

New construction. Each side of the board has three equally large
parts. The first retains its diagonal, and the two other parts
trade their diagonal cells for checks of degree two.
-/

open Finset BipartiteEdgeColoring

namespace Symp.Checks.PairedLatin

/-- The three parts index contacts with leaves, centers and
the extra pairs needed to make the generators commute. -/
abbrev Track (P W : Type*) := P ⊕ P ⊕ W

variable {P W : Type*}

def outer : P ↪ Track P W := .inl

def inner : P ↪ Track P W := Function.Embedding.inl.trans .inr

def patch : W ↪ Track P W := Function.Embedding.inr.trans .inr

def free : Track P W → Bool
  | .inl _ => true
  | .inr _ => false

variable [Fintype P] [Fintype W] [DecidableEq P] [DecidableEq W]

def board (P W : Type*) [Fintype P] [Fintype W] [DecidableEq P] [DecidableEq W] :=
  univ.filter fun e : Track P W × Track P W => e.1 ≠ e.2 ∨ free e.1 = true

@[simp] theorem mem_board {a b : Track P W} :
    (a, b) ∈ board P W ↔ a ≠ b ∨ free a = true := by simp [board]

theorem board_row (x : Track P W) :
    degL (board P W) x + (if free x then 0 else 1) = Fintype.card (Track P W) := by
  rw [degL_count]
  cases hh : free x
  · have h : univ.filter (fun y => (x, y) ∈ board P W) = univ.erase x := by
      ext y
      simp [hh, ne_comm]
    rw [h, ite_eq_right (by decide : false ≠ true), card_erase_add_one (mem_univ _), card_univ]
  simp [hh]

theorem board_col (x : Track P W) :
    degR (board P W) x + (if free x then 0 else 1) = Fintype.card (Track P W) := by
  have he : degR (board P W) x = degL (board P W) x := by
    rw [degL_count, degR_count]
    congr 1
    apply filter_congr
    intro y _
    by_cases h : y = x
    · rw [h]
    simp [h, Ne.symm h]
  rw [he, board_row]

theorem size {u : ℕ} (hp : Fintype.card P = u) (hw : Fintype.card W = u) :
    #(board P W) + 2 * u = 9 * u ^ 2 := by
  have hh := sum_congr (s₁ := univ) rfl (fun x _ => board_row (P := P) (W := W) x)
  rw [sum_add_distrib, sum_degL, Fintype.sum_sum_type, Fintype.sum_sum_type] at hh
  simp only [Track, free, Bool.false_eq_true, ↓reduceIte, sum_const, card_univ,
    nsmul_eq_mul, Nat.cast_id, Fintype.card_sum, hp, hw] at hh
  nlinarith

end Symp.Checks.PairedLatin
