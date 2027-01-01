/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Decoder.Minimum

/-!
# Restricting the optimization to a window

Only coordinates and detector rows from i through i+b are
present in the submatrix. The right side has an extra XOR at
the left end. All older variables are frozen.
-/

open Finset Matrix

namespace SurfaceComputation.Window

variable {J O V : Type} [Fintype J] [Fintype O] [Fintype V]
  {P : DistProblem J O V}

namespace Band

variable (B : Band P)

abbrev Sites (i b : ℕ) := {v // i ≤ B.time v ∧ B.time v < i + b + 1}

abbrev Rows (i b : ℕ) := {j // i ≤ B.row j ∧ B.row j < i + b + 1}

abbrev Edge (i : ℕ) := {j // B.row j = i}

abbrev Layer (i : ℕ) := {v // B.time v = i}

def mat (i b : ℕ) : Matrix (B.Rows i b) (B.Sites i b) F2 :=
  fun j v => P.H j.val v.val

def past (i : ℕ) (a : V → F2) (v : V) := if B.time v < i then a v else 0

/-- The future endpoints of corrections committed strictly before i. -/
def carry (i : ℕ) (a : V → F2) (j : B.Edge i) : F2 := (P.H *ᵥ B.past i a) j.val

def residual (i b : ℕ) (c : B.Edge i → F2) (y : B.Rows i b → F2) (j : B.Rows i b) :=
  y j + if h : B.row j.val = i then c ⟨j.val, h⟩ else 0

/-- The only optimization in a decoder step. -/
noncomputable def fit (i b : ℕ) (c : B.Edge i → F2) (y : B.Rows i b → F2) :=
  Search.solve (B.mat i b) (Fintype.equivFin _) (B.residual i b c y)

variable {i b : ℕ}

/-- A proof-level completion with the new window and the immutable past.
It is zero past the window. -/
def fill (i b : ℕ) (a : V → F2) (z : B.Sites i b → F2) (v : V) : F2 :=
  if h : i ≤ B.time v ∧ B.time v < i + b + 1 then z ⟨v, h⟩ else B.past i a v

theorem fill_past (a : V → F2) (z : B.Sites i b → F2) :
    B.Agrees i a (B.fill i b a z) := by
  intro v hv
  simp [fill, past, hv, not_le.mpr hv]

theorem row_fill (a : V → F2) (z : B.Sites i b → F2) (j : B.Rows i b) :
    (P.H *ᵥ B.fill i b a z) j.val = (B.mat i b *ᵥ z) j +
      if h : B.row j.val = i then B.carry i a ⟨j.val, h⟩ else 0 := by
  have atEdge : (P.H *ᵥ B.past i a) j.val =
      if h : B.row j.val = i then B.carry i a ⟨j.val, h⟩ else 0 := by
    split
    · rfl
    rename_i h
    have hj := j.property.1
    have e : (P.H *ᵥ B.past i a) j.val = (P.H *ᵥ 0) j.val := by
      apply check_congr
      intro v hv
      have := (B.span j.val v hv).2
      simp [past, show ¬ B.time v < i by omega]
    rw [e, Matrix.mulVec_zero, Pi.zero_apply]
  rw [← atEdge]
  simp only [Matrix.mulVec, dotProduct]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun v => i ≤ B.time v ∧ B.time v < i + b + 1),
    ← Fintype.sum_subtype_add_sum_subtype (fun v => i ≤ B.time v ∧ B.time v < i + b + 1)
      (fun v => P.H j.val v * B.past i a v)]
  have zero : ∑ v : B.Sites i b, P.H j.val v.val * B.past i a v.val = 0 :=
    sum_eq_zero fun v _ => by simp [past, not_lt.mpr v.property.1]
  rw [zero, zero_add]
  congr 1
  · exact sum_congr rfl fun v _ => by simp [mat, fill, v.property.1, v.property.2]
  exact sum_congr rfl fun v _ => by simp only [fill, dite_eq_right v.property]

theorem weight_fill (a g : V → F2) (h : B.Agrees i a g)
    (z : B.Sites i b → F2) (le : hammingNorm z ≤
      hammingNorm (fun v : B.Sites i b => g v.val)) :
    hammingNorm (B.fill i b a z) ≤ hammingNorm g := by
  simp only [hammingNorm, card_filter] at le ⊢
  rw [← Fintype.sum_subtype_add_sum_subtype (fun v => i ≤ B.time v ∧ B.time v < i + b + 1),
    ← Fintype.sum_subtype_add_sum_subtype (fun v => i ≤ B.time v ∧ B.time v < i + b + 1)
      (fun v => if g v ≠ 0 then 1 else (0 : ℕ))]
  refine Nat.add_le_add (le_trans (le_of_eq ?_) le) (sum_le_sum fun v _ => ?_)
  · exact sum_congr rfl fun v _ => by simp [fill, v.property.1, v.property.2]
  simp only [fill, dite_eq_right v.property, past]
  split
  · rename_i hv
    rw [h v.val hv]
  simp

end Band

end SurfaceComputation.Window
