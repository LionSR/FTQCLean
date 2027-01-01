/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.Scan.Select
import FTQCLean.FT.Surface.Window.Decoder.Frame
import FTQCLean.FT.Gadget.CodeSurgery.RotationTransitions

/-!
# Data frames for repeated checks and changing initial checks

The same spatial register works for memory, the split and both strip
expansions. The final column includes the last data increment. A
growth detector may suppress any specified set of initial rows.
-/

open Finset Matrix

namespace SurfaceComputation.Frontier

open LatticeSurgery

variable {P Q O : Type} [Fintype P] [Fintype Q] [Fintype O] [DecidableEq Q]
    {T : ℕ}

omit [Fintype P] [Fintype Q] [DecidableEq Q] in
theorem frame_limit (v : FrameDem.Fault P Q T) : Window.time v < T + 2 := by
  rcases v with ⟨i, _⟩|⟨i, _⟩
  · exact i.isLt
  exact i.isLt.trans (Nat.lt_succ_self _)

def frame (H : Matrix Q P F2) (L : Matrix O P F2) (T : ℕ) :
    Port (FrameDem.problem H L T) P where
  time := Window.time
  limit := frame_limit
  span := Window.span H
  signal := Window.accumulate

def deform (A H : Matrix Q P F2) (old : Q → Prop) [DecidablePred old]
    (L : Matrix O P F2) (T : ℕ) :
    Port (DeformDem.problem A H old L T) P where
  time := Window.time
  limit := frame_limit
  span := by
    intro j v h
    change DeformDem.detMat A H old T j v ≠ 0 at h
    rw [DeformDem.detMat] at h
    split at h
    · split at h
      · exact Window.span A j v h
      exact (h rfl).elim
    exact Window.span H j v h
  signal := Window.accumulate

theorem frame_eq (H : Matrix Q P F2) (L : Matrix O P F2) (y : Word (Fin (T + 2) × Q)) :
    FrameDem.final ((frame H L T).decoder.decode y) = (frame H L T).read y :=
  (frame H L T).projection y

theorem deform_eq (A H : Matrix Q P F2) (old : Q → Prop) [DecidablePred old]
    (L : Matrix O P F2) (y : Word (Fin (T + 2) × Q)) :
    FrameDem.final ((deform A H old L T).decoder.decode y) = (deform A H old L T).read y :=
  (deform A H old L T).projection y

end SurfaceComputation.Frontier
