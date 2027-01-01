/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Register.Port

/-!
# Loading without a peek at the transcript

Before solving there are b+1 input cycles, including any needed
padding. The unsampled predecessor is a zero already in the queue.
One internal transition then launches the first local solve.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization

open SurfaceComputation.Window

namespace Checks

variable {P Q : Type} [Fintype P] [Fintype Q] [DecidableEq Q]
    (A : Checks P Q) (known : Bool) (b : ℕ)

open Detector (Queue slice slide stream rows changes band)

private def warming (r : Reports P Q) (k : ℕ) : Queue Q b :=
  fun j => stream r (k + j.val - (b + 1))

omit [Fintype Q] [DecidableEq Q] in
private theorem shift (r : Reports P Q) (k : ℕ) :
    slide (warming b r k) (stream r (k + 1)) = warming b r (k + 1) := by
  funext j
  simp only [slide, warming]
  split <;> exact congrArg (stream r) (by omega)

theorem priming (r : Reports P Q) (k : ℕ) (hk : k ≤ b + 1) :
    (A.step known b r)^[k] (A.idle known b) =
      .inl (⟨k, by omega⟩, warming b r k) := by
  induction k with
  | zero =>
    have e : warming b r 0 = 0 := by
      funext j
      rw [warming, show 0 + j.val - (b + 1) = 0 by omega, stream]
      rfl
    rw [e]
    rfl
  | succ k ih =>
    have h : k < b + 1 := hk
    rw [Function.iterate_succ_apply', ih h.le, offered _ _ _ _ (by simp [wants, h])]
    simp only [pulse, cursor, dite_eq_left h, shift]

theorem primed (r : Reports P Q) :
    (A.step known b r)^[b + 2] (A.idle known b) =
      A.launch known b 0 (A.drive known b r 0) := by
  rw [Function.iterate_succ_apply', priming _ _ _ _ _ le_rfl]
  have e : warming b r (b + 1) = slice r b 0 := by
    funext j
    exact congrArg (stream r) (by omega : b + 1 + j.val - (b + 1) = 0 + j.val)
  simp only [step, pulse, lt_self_iff_false, ↓reduceDIte, e, drive]

end Checks

end LatticeSurgery.Seam.Parallel.Initialization
