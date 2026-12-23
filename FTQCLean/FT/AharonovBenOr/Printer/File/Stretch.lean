/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.File.Format

/-!
# The exact block permutation computed by expanding a port list
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

def digitRow (s i : ℕ) := (List.range s).map fun j => i * s + j

def stretch (s : ℕ) (l : List ℕ) := l.flatMap (digitRow s)

theorem digit_length (s i : ℕ) : (digitRow s i).length = s := by
  simp only [digitRow, List.length_map, List.length_range]

theorem stretch_length (s : ℕ) (l : List ℕ) : (stretch s l).length = l.length * s := by
  induction l with
  | nil => simp [stretch]
  | cons a l h =>
    rw [stretch, List.flatMap_cons, List.length_append, digit_length,
      ← stretch, h, List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem stretch_at {l : List ℕ} {i j k s : ℕ} (h : l[i]? = some k) (hj : j < s) :
    (stretch s l)[i * s + j]? = some (k * s + j) := by
  induction l generalizing i with
  | nil => simp at h
  | cons a l ih =>
    rw [stretch, List.flatMap_cons]
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst k
      rw [zero_mul, zero_add, List.getElem?_append_left (by rwa [digit_length]),
        digitRow, List.getElem?_eq_getElem (by simpa using hj), List.getElem_map,
        List.getElem_range]
    | succ i =>
      rw [List.getElem?_cons_succ] at h
      rw [Nat.succ_mul, List.getElem?_append_right
        (by rw [digit_length]; omega), digit_length,
        show i * s + s + j - s = i * s + j by omega]
      exact ih h

theorem RouteFor.stretch {x y : A → ℕ} {p : List ℕ}
    (h : RouteFor (A := A) x y p) (S : Ports) :
    RouteFor (A := grid A S) (blocksOf S x) (blocksOf S y)
      (CircuitCode.stretch (Fintype.card S) p) := by
  refine ⟨h.order.blocks _, ?_, fun i => stretch_at (h.atPort i.1) ((natural_order S).lt i.2)⟩
  rw [stretch_length, h.size, grid_card]

theorem concatenate_blocks (S : Ports) (x : A → ℕ) (y : B → ℕ) :
    concatenate (blocksOf S x) (blocksOf S y) ∘ splitGrid A B S =
      blocksOf S (concatenate x y) := by
  funext i
  rcases i with ⟨j | j, k⟩
  · rfl
  change Fintype.card (grid A S) + (y j * Fintype.card S + position S k) =
    (Fintype.card A + y j) * Fintype.card S + position S k
  rw [grid_card, Nat.add_mul, Nat.add_assoc]

def raiseTile (S : Ports) (a : C → X × A) (i : grid C S) : X × grid A S :=
  ((a i.1).1, (a i.1).2, i.2)

theorem product_blocks (S : Ports) (z : X → ℕ) (x : A → ℕ) (a : C → X × A) :
    productOrder z (blocksOf S x) ∘ raiseTile (C := C) (X := X) (A := A) S a =
    blocksOf (A := C) S (productOrder (A := X) (B := A) z x ∘ a) := by
  funext i
  change z (a i.1).1 * Fintype.card (grid A S) +
      (x (a i.1).2 * Fintype.card S + position S i.2) =
    (z (a i.1).1 * Fintype.card A + x (a i.1).2) * Fintype.card S + position S i.2
  rw [grid_card, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
