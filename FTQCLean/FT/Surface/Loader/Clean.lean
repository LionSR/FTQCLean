/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Rolling.Decoder.Step

/-!
# The empty report sequence emits no corrections at every cut

This includes lookahead zero and distances smaller than the
width of the proposed pair of endpoint strings.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling

open SurfaceComputation.Window FrameDem

variable {P Q : Type} [Fintype P] [Fintype Q] [DecidableEq Q]
    (A : Checks P Q) (b : ℕ)

theorem zero_record : A.buffered true b 0 = 0 := by
  let r : Checks.Reports P Q := 0
  have run (t : ℕ) (ht : t ≤ Fintype.card P + 2) : site A r b 0 t = 0 := by
    induction t with
    | zero => simp [site, prior_zero]
    | succ t ih =>
      let i : Fin (Fintype.card P + 2) := ⟨t,ht⟩
      have eq : site A r b 0 i.val = 0 := ih (by omega)
      have here : At A r b 0 0 i.val := congrArg (A.state true) eq
      have quiet (j : Fin (Fintype.card P + 1)) : adjusted A.H r b i j = 0 := by
        rw [adjusted_eq _ _ _ _ _ here, Matrix.mulVec_zero, add_zero, add_zero]
        rfl
      have bill := estimate A.H r b i 0
      simp only [quiet, Matrix.mulVec_zero, add_zero, hammingNorm_zero, sum_const_zero] at bill
      have e : jump A.H r b i = 0 := by
        rw [jump_eq]
        exact hammingNorm_eq_zero.mp (Nat.eq_zero_of_le_zero
          ((now_le _ _).trans (Nat.le_of_add_right_le bill)))
      rw [show t + 1 = i.val + 1 from rfl, next_site, eq, e, zero_add]
  have h := run _ le_rfl
  rw [site, prior_last, zero_add] at h
  rw [Checks.buffered_eq]
  simp only [Checks.gauge, ↓reduceIte, add_zero]
  exact h

end LatticeSurgery.Seam.Parallel.Initialization.Rolling
