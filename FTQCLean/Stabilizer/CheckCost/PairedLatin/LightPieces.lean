/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.PairedLatin.Pieces
import FTQCLean.Stabilizer.CheckCost.PairedLatin.Singletons

/-!
# Signs and error labels of doubles, triangles and stars

The pair labels of doubles and triangles are precisely the edges
that they contribute to the commutator. A star instead contributes
two edges incident to its center and uses a pair label joining the
two leaves.
-/

open Finset

namespace Symp.Checks.PairedLatin.Piece

variable {V : Type*} [DecidableEq V]

def singleEdge (e : V × V) : Piece V := ⟨{e.1}, {e.2}, ∅⟩

def triangle (t : Trio V) : Piece V := ⟨{t.1}, {t.2.1}, {t.2.2}⟩

def star (t : Trio V) : Piece V := ⟨{t.1}, leaves t, ∅⟩

def edgeSign (j k : V) (e : V × V) := wedge {e.1} {e.2} j k

theorem valid_edge (e : V × V) (h : #(ends e) = 2) : (singleEdge e).Valid := by
  have hne : e.1 ≠ e.2 := by intro he; simp [ends, he] at h
  simp [Valid, singleEdge, hne]

theorem valid_triangle (t : Trio V) (h : ∀ i, #(ends (sides t i)) = 2) : (triangle t).Valid := by
  obtain ⟨h₁, h₂, h₃⟩ := distinct_sides h
  simp [Valid, triangle, h₁, h₂, h₃]

theorem valid_star (t : Trio V) (h : t.1 ∉ leaves t) : (star t).Valid := by
  simp [Valid, star, h]

omit [DecidableEq V] in
@[simp] theorem price_edge (e : V × V) : (singleEdge e).price = 2 := by
  simp [price, singleEdge]

omit [DecidableEq V] in
@[simp] theorem price_triangle (t : Trio V) : (triangle t).price = 3 := by
  simp [price, triangle]

theorem price_star (t : Trio V) (h : #(leaves t) = 2) : (star t).price = 3 := by
  simp [price, star, h]

theorem cuts_edge (e : V × V) : (singleEdge e).cuts = ![{e.1}, {e.2}, ends e] := by
  funext i
  fin_cases i <;> simp [singleEdge, cuts, ends]

theorem cuts_triangle (t : Trio V) (i : Fin 3) :
    (triangle t).cuts i = ends (sides t i) := by
  fin_cases i <;> simp [triangle, cuts, sides, ends]

theorem cuts_star (t : Trio V) : (star t).cuts = ![{t.1}, leaves t, whole t] := by
  funext i
  fin_cases i <;> simp [star, cuts, whole]

@[simp] theorem wedge_empty (s : Finset V) (j k : V) : wedge s ∅ j k = 0 := by
    simp [wedge, F2.indicator]

theorem edge_sign (e : V × V) (j k : V) : (singleEdge e).sign j k = edgeSign j k e := by
  simp [singleEdge, sign, edgeSign]

theorem triangle_sign (t : Trio V) (j k : V) :
    (triangle t).sign j k = ∑ i, edgeSign j k (sides t i) := by
  rw [Fin.sum_univ_three]
  simp only [triangle, sign, edgeSign, sides, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

theorem star_sign (t : Trio V) (h : #(leaves t) = 2) (j k : V) :
    (star t).sign j k = ∑ i, edgeSign j k (ray t i) := by
  have hh : t.2.1 ≠ t.2.2 := by intro he; simp [leaves, ends, he] at h
  have he : F2.indicator (leaves t) = F2.indicator {t.2.1} + F2.indicator {t.2.2} := by
    rw [F2.indicator_add_of_disjoint (by simp [hh])]
    simp [leaves, ends]
  rw [Fintype.sum_bool]
  simp only [sign, star, wedge_empty, add_zero, edgeSign, ray, Bool.false_eq_true, ↓reduceIte]
  simp only [wedge, he, Pi.add_apply]
  ring

end Symp.Checks.PairedLatin.Piece
