/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Decoder.Input
import FTQCLean.FT.Surface.Window.Decoder.Measured
import FTQCLean.FT.Surface.Live.Bell.Memory

/-!
# The readout pulse at the input of the physical decoder

The final data syndrome can be that of any destructive Bell sheet.
Only the actually measured noisy record occurs before the cut.
-/

open Finset Matrix ZFrame SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Memory.Extraction.Cut

open SurfaceComputation.Window
open LatticeSurgery.Seam.Time
open MemoryDraw

open Control

variable (a : ℕ)

def actual (r : Bell.Sheet (a + 1)) :=
  memRecord (fun i => (tape a i).1) (Bell.sz r)

theorem check (r : Bell.Sheet (a + 1)) :
    let A := capH (a + 1)
    let L := capL (a + 1)
    let c := checkCorner a
    let y := FrameDem.detect 5 (actual a r)
    let s := ((frame A L 5).sweep accumulate 4 y 2).1
    (actual a r 0 c, actual a r 1 c, actual a r 2 c) = (0, 1, 0) ∧
    (y (1, c), y (2, c)) = (1, 1) ∧ s ⟨(2, c), rfl⟩ = 1 ∧
    nextRow A L c (actual a r) s = 0 ∧ nextRow A L c (actual a r) 0 = 1 := by
  apply independent
  intro i h
  rw [actual, memRecord, dite_eq_left h, raw_all]
  simp [tape, bit, wrong, Fin.ext_iff]

end LatticeSurgery.Seam.Parallel.Memory.Extraction.Cut
