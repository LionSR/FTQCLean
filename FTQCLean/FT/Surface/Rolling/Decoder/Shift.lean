/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Rolling.Decoder.Depth

/-!
# A single observed neighboring flip forces a data jump

Moving the frame to the neighboring syndrome costs one data
unit and exactly the ordinary rows. Leaving the frame in place
costs two report units at each flipped row. Away from the spatial
boundaries, every optimum must move by the first flipped row.
The solve may move earlier if the flip is already visible.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling

open SurfaceComputation.Window FrameDem

variable {P Q : Type} [Fintype P] [Fintype Q] [DecidableEq Q]
  {T : ℕ} (H : Matrix Q P F2) (r : Fin (T + 1) → Q → F2)
    (b : ℕ) (i : Fin (T + 2))
    (u v : Q → F2)

structure Neighbor : Prop where
  start : hammingNorm u = 1
  finish : hammingNorm v = 1
  pair : hammingNorm (u + v) = 2
  edge : ∃ x, hammingNorm x = 1 ∧ H *ᵥ x = u + v

theorem still (deep : Deep H b u) (one : hammingNorm u = 1)
    (quiet : ∀ j ∈ visible T i.val b, adjusted H r b i j = u ∨ adjusted H r b i j = 0) :
    data (emitted H r b) i = 0 := by
  have e := unit_bill H r b i u one quiet
  have w := (card_le_card (normal_sub H r b i u)).trans (window_card b i)
  have z := lower H r b i u deep (by omega)
  rw [frozen H i.val.succ (cut H r b i.val) i (by omega)]
  exact hammingNorm_eq_zero.mp (Nat.eq_zero_of_le_zero
    ((now_le _ _).trans (by omega)))

variable (edge : Neighbor H u v)
    (shape : ∀ j ∈ visible T i.val b, adjusted H r b i j = u ∨ adjusted H r b i j = u + v)

include edge shape

theorem jump_bill : work i.val (look H r b i.val) + readCost i.val (look H r b i.val) ≤
    1 + (normal H r b i u).card := by
  obtain ⟨x,hx,e⟩ := edge.edge
  have d := estimate H r b i x
  rw [hx, e] at d
  refine d.trans_eq (congrArg (1 + ·) ?_)
  rw [normal, card_filter]
  refine sum_congr rfl fun j hj => ?_
  by_cases h : adjusted H r b i j = u
  · rw [ite_eq_left h, h, ← add_assoc, F2.vec_add_self, zero_add, edge.finish]
  rw [ite_eq_right h, (shape j hj).resolve_left h, F2.vec_add_self, hammingNorm_zero]

theorem forced (deep : Deep H b u)
    (j : Fin (T + 1)) (seen : j ∈ visible T i.val b) (hit : adjusted H r b i j = u + v) :
    let g := look H r b i.val
    work i.val g = 1 ∧ H *ᵥ movement i.val g j.castSucc = u + v := by
  intro g
  have e : adjusted H r b i j ≠ u := by
    intro t
    have k := congrArg hammingNorm (hit.symm.trans t)
    rw [edge.pair, edge.start] at k
    contradiction
  have sub := normal_sub H r b i u
  have lt := card_lt_card (show normal H r b i u ⊂ visible T i.val b from
    ⟨sub, fun h => e (mem_filter.mp (h seen)).2⟩)
  have a := jump_bill H r b i u v edge shape
  have z := lower_at H r b i u deep (by have := window_card b i; omega) j seen e
  have c : work i.val g + hammingNorm (flip g j) ≤ 1 := by unfold g; omega
  have h : flip g j = u + v + H *ᵥ movement i.val g j.castSucc :=
    (forecast H r b i j seen).trans (by rw [hit])
  have pos : work i.val g ≠ 0 := by
    intro no
    rw [h, stationary _ _ no, Matrix.mulVec_zero, add_zero, edge.pair] at c
    omega
  refine ⟨by omega, ?_⟩
  have f : flip g j = 0 := hammingNorm_eq_zero.mp (by omega)
  exact add_left_cancel (h.symm.trans (f.trans (F2.vec_add_self _).symm))

end LatticeSurgery.Seam.Parallel.Initialization.Rolling
