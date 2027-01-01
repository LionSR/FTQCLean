/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Decoder.Band

/-!
# A one-slice interface for banded detector problems

A column has a prescribed time. Its only detector endpoints are in
that slice and possibly the next. Its other contribution is an
additive spatial signal, such as a final data frame or a seam word.
A local solve ranges over columns at the current time only. The
embedding into the full set of columns describes its static wiring.
No future or previous detector *values* enter the wiring.
-/

open Finset Matrix

namespace SurfaceComputation.Frontier

abbrev Word (U : Type) := U → F2

variable {N : ℕ} {Q O V : Type} [Fintype Q] [Fintype O] [Fintype V]

structure Port (D : DistProblem (Fin N × Q) O V) (L : Type) where
  time : V → ℕ
  limit : ∀ v, time v < N
  span : ∀ j v, D.H j v ≠ 0 → time v ≤ j.1.val ∧ j.1.val ≤ time v + 1
  signal : Word V →+ Word L

variable {L : Type} {D : DistProblem (Fin N × Q) O V} (B : Port D L)

def atTime (y : Word (Fin N × Q)) (i : ℕ) : Word Q :=
  fun q => if h : i < N then y (⟨i, h⟩, q) else 0

omit [Fintype Q] in
theorem atTime_add (y z : Word (Fin N × Q)) (i : ℕ) :
    atTime (y + z) i = atTime y i + atTime z i := by
  funext q
  simp only [atTime, Pi.add_apply]
  split <;> simp

omit [Fintype Q] in
theorem atTime_zero (i : ℕ) : atTime (0 : Word (Fin N × Q)) i = 0 := by
  ext q
  simp [atTime]

def row (D : DistProblem (Fin N × Q) O V) (i : ℕ) (a : Word V) : Word Q :=
  atTime (D.H *ᵥ a) i

theorem row_add (i : ℕ) (a b : Word V) : row D i (a + b) = row D i a + row D i b := by
  rw [row, Matrix.mulVec_add, atTime_add]
  rfl

theorem row_zero (i : ℕ) : row D i 0 = 0 := by rw [row, Matrix.mulVec_zero, atTime_zero]

theorem row_end (a : Word V) : row D N a = 0 := by
  funext q
  simp [row, atTime]

def Port.Before (i : ℕ) (a : Word V) : Prop := ∀ v, i ≤ B.time v → a v = 0

theorem Port.silent {a : Word V} {i j : ℕ} (h : B.Before i a) (lt : i < j) :
    row D j a = 0 := by
  funext q
  rw [row, atTime, Pi.zero_apply]
  split
  · rename_i hj
    apply Finset.sum_eq_zero
    intro v _
    by_cases e : D.H (⟨j, hj⟩, q) v = 0
    · exact mul_eq_zero.mpr (.inl e)
    have s : j ≤ B.time v + 1 := (B.span _ v e).2
    exact mul_eq_zero.mpr (.inr (h v (by omega)))
  rfl

abbrev Port.Piece (i : ℕ) := Word {v // B.time v = i}

def Port.wire {i : ℕ} (x : B.Piece i) : Word V :=
  fun v => if h : B.time v = i then x ⟨v, h⟩ else 0

theorem Port.unseen {i j : ℕ} (x : B.Piece i) (lt : j < i) :
    row D j (B.wire x) = 0 := by
  funext q
  rw [row, atTime, Pi.zero_apply]
  split
  · rename_i hj
    apply Finset.sum_eq_zero
    intro v _
    by_cases e : D.H (⟨j, hj⟩, q) v = 0
    · exact mul_eq_zero.mpr (.inl e)
    have s : B.time v ≤ j := (B.span _ v e).1
    exact mul_eq_zero.mpr (.inr (dite_eq_right (by omega)))
  rfl

theorem Port.before_wire {i : ℕ} (x : B.Piece i) : B.Before (i + 1) (B.wire x) :=
  fun _ h => dite_eq_right (by omega)

end SurfaceComputation.Frontier
