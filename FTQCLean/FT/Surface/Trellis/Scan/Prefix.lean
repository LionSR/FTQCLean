/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.Scan.Port

/-!
# Cutting off exactly one spatial word

A valid prefix has no support in the future and matches all detector
rows strictly before the cut. Appending a local piece leaves the old
rows unchanged and adds its full cost without cancellation. The
outgoing boundary is determined by that piece alone.
-/

open Finset Matrix

namespace SurfaceComputation.Frontier

variable {N : ℕ} {Q L O V : Type} [Fintype Q] [Fintype O] [Fintype V]
    {D : DistProblem (Fin N × Q) O V} (B : Port D L)

def Port.Ready (y : Word (Fin N × Q)) (i : ℕ) (f : Word V) : Prop :=
  B.Before i f ∧ ∀ j < i, row D j f = atTime y j

variable {i : ℕ} {y : Word (Fin N × Q)} {f : Word V}

theorem Port.cost (h : B.Before i f) (x : B.Piece i) :
    hammingNorm (f + B.wire x) = hammingNorm f + hammingNorm (B.wire x) := by
  simp only [hammingNorm, card_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  by_cases e : B.time v = i
  · simp [h v e.ge]
  simp [Port.wire, e]

theorem Port.append (h : B.Ready y i f) (x : B.Piece i)
    (eq : row D i f = atTime y i + row D i (B.wire x)) :
    B.Ready y (i + 1) (f + B.wire x) := by
  constructor
  · intro v hv
    rw [Pi.add_apply, h.1 v (by omega), B.before_wire x v hv, zero_add]
  intro j hj
  rw [row_add]
  rcases Nat.lt_succ_iff.mp hj |>.eq_or_lt with rfl|lt
  · rw [eq, add_assoc, F2.vec_add_self, add_zero]
  rw [h.2 j lt, B.unseen x lt, add_zero]

theorem Port.split (h : B.Ready y (i + 1) f) :
    ∃ (a : Word V) (x : B.Piece i), B.Ready y i a ∧
      row D i a = atTime y i + row D i (B.wire x) ∧ f = a + B.wire x := by
  let a := fun v => if B.time v < i then f v else 0
  let x : B.Piece i := fun v => f v.val
  have e : f = a + B.wire x := by
    funext v
    rcases lt_trichotomy (B.time v) i with lt|eq|gt
    · simp [a, Port.wire, lt, lt.ne]
    · simp [a, Port.wire, eq, x]
    simp [a, Port.wire, gt.not_gt, gt.ne', h.1 v gt]
  refine ⟨a, x, ⟨fun v hv => ite_eq_right hv.not_gt, ?_⟩, ?_, e⟩
  · intro j hj
    have u := h.2 j (by omega)
    rwa [e, row_add, B.unseen x hj, add_zero] at u
  have u := h.2 i (by omega)
  rw [e, row_add] at u
  rw [← u, add_assoc, F2.vec_add_self, add_zero]

theorem Port.complete : B.Ready y N f ↔ D.H *ᵥ f = y := by
  constructor
  · intro h
    funext ⟨i, q⟩
    simpa only [row, atTime, i.isLt, ↓reduceDIte] using congrFun (h.2 i i.isLt) q
  intro h
  exact ⟨fun v hv => ((B.limit v).not_ge hv).elim, fun j _ => by rw [row, h]⟩

end SurfaceComputation.Frontier
