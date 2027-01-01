/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Decoder.Slice

/-!
# Correctness of the restricted solve

On an extendible past the small system is feasible. Every solution
of the larger constrained problem projects to a candidate in the
small one, so a fit of minimum weight also minimizes the full
prefix problem.
-/

open Finset Matrix

namespace SurfaceComputation.Window

variable {J O V : Type} [Fintype J] [Fintype O] [Fintype V]
  {P : DistProblem J O V}

namespace Band

variable (B : Band P) {i b : ℕ}

def rhs (i b : ℕ) (a : V → F2) (y : J → F2) :=
  B.residual i b (B.carry i a) (fun j => y j.val)

theorem project {a g : V → F2} {y : J → F2} (h : B.Agrees i a g)
    (fit : B.Fits (i + b + 1) y g) :
    B.mat i b *ᵥ (fun v => g v.val) = B.rhs i b a y := by
  funext j
  have eq : (P.H *ᵥ B.fill i b a (fun v => g v.val)) j.val = (P.H *ᵥ g) j.val := by
    apply check_congr
    intro v hv
    have lt := (B.span j.val v hv).1.trans_lt j.property.2
    by_cases e : i ≤ B.time v
    · simp [fill, e, lt]
    have he := lt_of_not_ge e
    simp [fill, e, past, he, h v he]
  rw [row_fill, fit j.val j.property.2] at eq
  rw [rhs, residual, ← eq, add_assoc (_ : F2), CharTwo.add_self_eq_zero, add_zero]

/-- This completion is a mathematical witness, including the uncommitted
part of the fit. It is only used to prove extendibility of the next state. -/
noncomputable def candidate (i b : ℕ) (a : V → F2) (y : J → F2) :=
  B.fill i b a (B.fit i b (B.carry i a) (fun j => y j.val))

theorem advance {a : V → F2} {y : J → F2}
    (ext : B.Extendible i y a) (b : ℕ) :
    B.Best i (i + b + 1) y (B.candidate i b a y) := by
  obtain ⟨g, opt, eq⟩ := ext
  have proj := B.project (b := b) (y := y) eq (fun j _ => congrFun opt.1 j)
  have old : B.Agrees i a (B.candidate i b a y) := B.fill_past _ _
  constructor
  · intro j hj
    by_cases prev : B.row j < i
    · refine Eq.trans (check_congr ?_) (congrFun opt.1 j)
      intro v hv
      have lt := (B.span j v hv).1.trans_lt prev
      exact (old v lt).symm.trans (eq v lt)
    let j' : B.Rows i b := ⟨j, le_of_not_gt prev, hj⟩
    have h : B.mat i b *ᵥ B.fit i b (B.carry i a) (fun k => y k.val) = B.rhs i b a y :=
      (Search.optimal _ (Fintype.equivFin _) _ proj).1
    exact (B.row_fill a _ j').trans (by
      rw [h, rhs, residual, add_assoc, CharTwo.add_self_eq_zero, add_zero])
  intro w hw hy
  have ap : B.Agrees i a w := fun v hv => (old v hv).trans (hw v hv)
  exact B.weight_fill a w ap _ (Search.optimal _ (Fintype.equivFin _) _ (B.project ap hy)).2

variable [DecidableEq V] {B} {f a : V → F2}

theorem advance_extends (sparse : ¬ Dense P b f) (h : B.Extendible i (P.H *ᵥ f) a) :
    B.Extendible (i + 1) (P.H *ᵥ f) (B.candidate i b a (P.H *ᵥ f)) := by
  refine commit sparse (B.advance h b) ?_
  obtain ⟨g, o, e⟩ := h
  exact ⟨g, o, fun v hv => (B.fill_past a _ v hv).symm.trans (e v hv)⟩

end Band

end SurfaceComputation.Window
