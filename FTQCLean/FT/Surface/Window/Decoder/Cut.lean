/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Decoder.Pulse

/-!
# Regression for a real sliding cut

Run the decoder with lookahead four, stop after its second commit,
and inspect the first detector in the next restricted problem. A
control run clears exactly the boundary state, holding the raw
reports, window placement and check matrix fixed.
-/

open Finset Matrix

namespace SurfaceComputation.Window

open FrameDem

namespace Control

variable {P Q O : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q] [Fintype O]
  (A : Matrix Q P F2) (L : Matrix O P F2) (c : Q)

def readNext (s : (frame A L 5).Edge 2 → F2) :=
  (frame A L 5).residual 2 4 s (fun j => y A c j.val)
    ⟨(2, c), by change 2 ≤ 2 ∧ 2 < 2 + 4 + 1; omega⟩

noncomputable def saved := (frame A L 5).state 4 (y A c) 2

theorem carried : saved A L c ⟨(2, c), rfl⟩ = 1 := by
  let u := (frame A L 5).decode 4 (y A c)
  rw [saved, Band.state_eq]
  change (frame A L 5).carry (2 : Fin 7).val u ⟨(2, c), rfl⟩ = _
  rw [frame_carry]
  exact commits_read A L c

/-- Both detectors of the pulse are present. The committed readout
accounts for the second one precisely when its endpoint is retained. -/
theorem handoff :
    (raw A c 0 c, raw A c 1 c, raw A c 2 c) = (0, 1, 0) ∧
    (y A c (1, c), y A c (2, c)) = (1, 1) ∧
    readNext A L c (saved A L c) = 0 ∧ readNext A L c 0 = 1 := by
  have e (s : (frame A L 5).Edge 2 → F2) : readNext A L c s =
      y A c (2, c) + s ⟨(2, c), rfl⟩ := by
    rw [readNext, Band.residual, dite_eq_left (show (frame A L 5).row (2, c) = 2 from rfl)]
  refine ⟨by simp [reports], Prod.ext (endpoints A c).1 (endpoints A c).2, ?_, ?_⟩
  · rw [e, carried, (endpoints A c).2, CharTwo.add_self_eq_zero]
  rw [e, (endpoints A c).2, Pi.zero_apply, add_zero]

end Control

end SurfaceComputation.Window
