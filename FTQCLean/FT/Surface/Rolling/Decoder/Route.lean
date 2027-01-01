/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Rolling.Decoder.Signal
import FTQCLean.FT.Surface.Rolling.Decoder.Carry

/-!
# Transport across every scheduled stage

This argument works with the actual committed decoder. It
uses only the observations in each solve's horizon and never
restarts the incoming frame. Once all stages have been crossed,
the last quiet part, including finalization, is still decoded.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling

open SurfaceComputation.Window FrameDem

variable {P Q : Type} [Fintype P] [Fintype Q] [DecidableEq Q] {T : ℕ}
    (A : Checks P Q) (b d n : ℕ) (x : ℕ → P → F2)
    (f : Fin (T + 1) → Q → Prop)

def aim (k : ℕ) := A.H *ᵥ x (k + 1)

noncomputable def recordAt (j : Fin (T + 1)) :=
  A.H *ᵥ x 0 + pulse b d n (aim A x) f j

theorem traverse (fitsIn : tick b d n ≤ T + 1)
    (links : ∀ k < n, Link A b (x k) (x (k + 1)))
    (single : ∀ k < n, ∃ c, aim A x k = Pi.single c 1)
    (hits : Covers b d n (aim A x) f)
    (deep : Deep A.H b (A.H *ᵥ x n)) (one : hammingNorm (A.H *ᵥ x n) = 1) :
    A.state true (x 0 + final (emitted A.H (recordAt A b d n x f) b)) =
      A.state true (x n) := by
  let r := recordAt A b d n x f
  have go (k : ℕ) (hk : k ≤ n) : At A r b (x 0) (x k) (tick b d k) := by
    induction k with
    | zero => simpa only [tick, zero_mul] using at_zero A r b (x 0)
    | succ k ih =>
      obtain ⟨j,hj,c,hc,hf⟩ := hits k hk
      obtain ⟨lo,hi⟩ := (mem_filter.mp hj).2
      refine across A r b (x 0) (x k) (x (k + 1)) (links k hk)
        (((tick_mono hk).trans fitsIn).trans (Nat.le_succ _))
        (ih (Nat.le_of_succ_le hk)) ?_ j (by omega) hi ?_
      · intro i s t l view
        rcases signal b d n (aim A x) f (i := i) (j := l) hk
            (single k hk) s t view with e|e
        · left
          dsimp only [r, recordAt]
          rw [e, add_zero]
        exact Or.inr (congrArg (A.H *ᵥ x 0 + ·) e)
      exact congrArg (A.H *ᵥ x 0 + ·)
        (hit_signal b d n (aim A x) f (j := j) hk (single k hk) hj hc hf)
  refine rest A r b (x 0) (x n) (fitsIn.trans (Nat.le_succ _))
    (go n le_rfl) deep one ?_
  intro j hj
  dsimp only [r, recordAt]
  rw [off b d n (aim A x) f j hj, add_zero]

end LatticeSurgery.Seam.Parallel.Initialization.Rolling
