/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Rolling.Decoder.Shift

/-!
# The allowed updates at one cut

A visible neighboring pulse can be anticipated. If the current
report contains it, however, the solve cannot postpone its
correction. Both conclusions hold for every minimum, including
ties with different choices of data site.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling

open SurfaceComputation.Window FrameDem

variable {P Q : Type} [Fintype P] [Fintype Q] [DecidableEq Q]
  {T : ℕ} (H : Matrix Q P F2) (r : Fin (T + 1) → Q → F2)
    (b : ℕ) (i : Fin (T + 2))
    (u v : Q → F2)

noncomputable def jump := data (emitted H r b) i

def Lands (x : P → F2) : Prop := hammingNorm x = 1 ∧ H *ᵥ x = u + v

theorem jump_eq : jump H r b i = data (look H r b i.val) i :=
  frozen H i.val.succ (cut H r b i.val) i (Nat.lt_succ_self _)

variable (deep : Deep H b u) (edge : Neighbor H u v)
    (shape : ∀ j ∈ visible T i.val b, adjusted H r b i j = u ∨ adjusted H r b i j = u + v)

include deep edge shape

theorem alternatives :
    jump H r b i = 0 ∨ Lands H u v (jump H r b i) := by
  by_cases some : ∃ j ∈ visible T i.val b, adjusted H r b i j = u + v
  · obtain ⟨j,hj,e⟩ := some
    obtain ⟨w,k⟩ := forced H r b i u v edge shape deep j hj e
    rw [jump_eq]
    by_cases z : data (look H r b i.val) i = 0
    · exact Or.inl z
    refine Or.inr ⟨le_antisymm ((now_le _ _).trans_eq w) (weight_one z), ?_⟩
    rw [← unique_jump _ i w.le z j.castSucc (mem_filter.mp hj).2.1]
    exact k
  push Not at some
  exact Or.inl (still H r b i u deep edge.start fun j hj =>
    Or.inl ((shape j hj).resolve_right (some j hj)))

theorem immediate (j : Fin (T + 1)) (time : j.val = i.val)
    (hit : adjusted H r b i j = u + v) :
    Lands H u v (jump H r b i) := by
  have seen : j ∈ visible T i.val b := mem_filter.mpr ⟨mem_univ _, by omega⟩
  obtain ⟨_,h⟩ := forced H r b i u v edge shape deep j seen hit
  rcases alternatives H r b i u v deep edge shape with z|z
  · rw [show j.castSucc = i from Fin.ext time, impulse, ← jump_eq, z,
      Matrix.mulVec_zero] at h
    have e := edge.pair
    rw [← h, hammingNorm_zero] at e
    contradiction
  exact z

end LatticeSurgery.Seam.Parallel.Initialization.Rolling
