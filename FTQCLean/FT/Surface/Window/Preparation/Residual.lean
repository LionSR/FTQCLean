/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Preparation.Positive

/-!
# The next local fit after a preparation readout fault

This is the actual right-hand side of the local solve at the cut.
The carry is applied at the first row, with no access to the fault.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization

open SurfaceComputation.Window

open FrameDem
open Detector (band changes rows slice)

namespace Patch.Spike

def second {N : ℕ} (size : 2 ≤ N) : Fin (N + 1) := ⟨1, by omega⟩

variable {P X Z : Type} [Fintype P] [DecidableEq P] [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] (B : Patch P X Z)
    (h : 2 ≤ Fintype.card P) (c : Z) (b : ℕ)

def nextRow (w : Detector.Queue Z b)
    (a : (band B.x.H true (Fintype.card P)).Edge 2 → F2) :=
  (band B.x.H true (Fintype.card P)).residual 2 b a (rows B.x.H true _ 2 w)
    ⟨(⟨2, by have := h; omega⟩, c), by change 2 ≤ 2 ∧ 2 < 2 + b + 1; omega⟩

omit [DecidableEq X] in
theorem next_eq (r : Checks.Reports P Z)
    (a : (band B.x.H true (Fintype.card P)).Edge 2 → F2) :
    nextRow B h c b (slice r b 2) a =
      changes true r (⟨2, by omega⟩, c) + a ⟨(⟨2, by omega⟩, c), rfl⟩ := by
  rw [nextRow, Detector.rows_eq, Band.residual]
  exact congrArg (_ + ·) (dite_eq_left rfl)

theorem endpoints (r : Tape P X Z)
    (pos : 0 < mass (B.vector false b (fault B (second h) c) r)) :
    let z := fun i => (r i).1
    let y := changes true z
    (z 0 c, z (second h) c, z ⟨2, by omega⟩ c) = (0, 1, 0) ∧
      (y (⟨1, by omega⟩, c), y (⟨2, by omega⟩, c)) = (1, 1) := by
  have e := recorded B (second h) c r pos
  dsimp only
  simp [changes, Detector.use, Detector.pad, detect, e, delta, second, Fin.ext_iff,
    show 1 ≤ Fintype.card P by omega, show 1 < Fintype.card P + 1 by omega,
    show 2 < Fintype.card P + 1 by omega, h]

end Patch.Spike

end LatticeSurgery.Seam.Parallel.Initialization
