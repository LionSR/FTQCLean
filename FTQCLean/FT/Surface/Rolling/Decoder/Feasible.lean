/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Decoder.Stream

/-!
# Conditional optimality of one band solve

A feasible comparison with the same committed past suffices.
There is no sparseness hypothesis and the earlier path need
not admit a globally minimum completion.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling

open SurfaceComputation.Window FrameDem

variable {J O V : Type} [Fintype J] [Fintype O] [Fintype V]
    {P : DistProblem J O V} (B : Band P) {i b : ℕ}

theorem compete {a g : V → F2} {y : J → F2}
    (same : B.Agrees i a g) (fit : B.Fits (i + b + 1) y g) :
    B.Fits (i + b + 1) y (B.candidate i b a y) ∧
      hammingNorm (B.candidate i b a y) ≤ hammingNorm g := by
  have best := Search.optimal _ (Fintype.equivFin _) _ (B.project same fit)
  refine ⟨?_, B.weight_fill a g same _ best.2⟩
  intro j hj
  by_cases prev : B.row j < i
  · refine Eq.trans (check_congr ?_) (fit j hj)
    intro v hv
    have lt := (B.span j v hv).1.trans_lt prev
    exact ((B.fill_past a _ v lt).symm.trans (same v lt))
  let j' : B.Rows i b := ⟨j, le_of_not_gt prev, hj⟩
  have h : B.mat i b *ᵥ B.fit i b (B.carry i a) (fun k => y k.val) = B.rhs i b a y :=
    best.1
  exact (B.row_fill a _ j').trans (by
    rw [h, Band.rhs, Band.residual, add_assoc, CharTwo.add_self_eq_zero, add_zero])

end LatticeSurgery.Seam.Parallel.Initialization.Rolling
