/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.Preparation.Control
import FTQCLean.FT.Surface.Trellis.Preparation.Prepare
import FTQCLean.FT.Surface.Window.Preparation.Residual

/-!
# The one-gate handoff test inside the preparation instrument

The exceptional gate is the second Z-ancilla readout. This is an
all-positive-tapes statement under the physical draw. There is no
assumption on the X reports. The run commits no X data error, even
at the corner where there can be an equally cheap spatial explanation.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization

open Trellis

namespace Patch

variable {P X Z : Type} [Fintype P] [DecidableEq P] [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] (B : Patch P X Z) (plus : Bool)

namespace Spike

variable (h : 2 ≤ Fintype.card P) (c : Z)

theorem port (r : Tape P X Z)
    (pos : 0 < mass (B.onlineVector false (fault B (second h) c) r)) :
    let z := fun i => (r i).1
    let s := Trellis.run B.x true z (second h)
    let y := z ⟨2, by omega⟩
    (z 0 c, z (second h) c, y c) = (0, 1, 0) ∧
    s.frame = 0 ∧ s.carry c = 1 ∧ (y + s.prior) c = 1 ∧
    corrected s y = 0 ∧ (y + B.x.H *ᵥ (save s).1) = 0 ∧ (B.online false r).1 = 0 := by
  have p : 0 < mass (B.vector false 0 (fault B (second h) c) r) := by
    rwa [B.vector_weight, ← B.onlineWeight]
  intro z s y
  have eq : ∀ i, z i = delta (second h) c i := recorded B _ c r p
  have t : z 0 = 0 := by simp [eq, delta, second, Fin.ext_iff]
  have t' : z (second h) = Pi.single c 1 := by simp [eq, delta]
  have small (i) : hammingNorm (z i) ≤ 1 := by
    rw [eq, delta]
    split
    · rw [hammingNorm_single c one_ne_zero]
    simp
  have rest (i : Fin (Fintype.card P + 1)) (a : 2 ≤ i.val) : z i = 0 := by
    have e : i ≠ second h := by rintro rfl; simp [second] at a
    simp [eq, delta, e]
  have y0 : y = 0 := rest _ (by exact le_rfl)
  have all := Trellis.single B.x z t small rest
  have sx : s.frame = 0 := by
    have u := all (second h)
    rw [executes] at u
    exact u
  have a : s.prior = z (second h) := (Trellis.fits B.x true z _).1
  have b : B.x.H *ᵥ s.frame + s.carry = s.prior := (Trellis.fits B.x true z _).2
  have sc := b
  rw [sx, Matrix.mulVec_zero, zero_add] at sc
  refine ⟨?_, sx, ?_, ?_, ?_, ?_, all (Fin.last _)⟩
  · simp [t, t', y0]
  · simp [sc, a, t']
  · simp [a, t', y0]
  · rw [corrected, sc, add_assoc, F2.vec_add_self, add_zero, y0]
  · rw [handoff B.x.H b, sc, add_assoc, F2.vec_add_self, add_zero, y0]

end Spike

end Patch

end LatticeSurgery.Seam.Parallel.Initialization
