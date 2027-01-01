/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.Scan.Stencil
import FTQCLean.FT.Surface.LatticeSurgery.GrowthMerge

/-!
# Frame selection in both half-stages of magic-patch growth

The first detector row uses just the old checks of the actual
growth interface. The state of the last call, including the Bell
syndrome, suffices for the data frame and the gauge correction.
-/

open Finset Matrix

namespace SurfaceComputation.Frontier

open CodeGrowth SurfaceGrowth

variable {P X Z : Type} [Fintype P] [DecidableEq P] [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z]

def growX (G : Growth P X Z) (T : ℕ) : Port (prob G.HZ G.oldZ G.zL T) P :=
  deform G.HZ G.HZ (fun q => G.oldZ q = true) (rowMat G.zL) T

def growZ (G : Growth P X Z) (T : ℕ) : Port (prob G.HX G.oldX G.xL T) P :=
  deform G.HX G.HX (fun q => G.oldX q = true) (rowMat G.xL) T

variable {T : ℕ} (G : Growth P X Z)

omit [DecidableEq X] in
theorem growX_port (o : Fin (T + 1) → Word Z) (w : Word Z) :
    corr G.HZ G.oldZ G.zL G.gZ (growX G T).decoder o w =
      let f := (growX G T).emit (mask G.oldZ) (CodeGrowth.rec o w)
      f + G.gZ (w + G.HZ *ᵥ f) := by
  rw [Port.raw _ _ _ (changed G.HZ G.oldZ _)]
  rfl

omit [DecidableEq Z] in
theorem growZ_port (o : Fin (T + 1) → Word X) (w : Word X) :
    corr G.HX G.oldX G.xL G.gX (growZ G T).decoder o w =
      let f := (growZ G T).emit (mask G.oldX) (CodeGrowth.rec o w)
      f + G.gX (w + G.HX *ᵥ f) := by
  rw [Port.raw _ _ _ (changed G.HX G.oldX _)]
  rfl

noncomputable abbrev leftX (k : ℕ) := growX (G₁ (Nat.le_succ (k + 1))) (k + 1)
noncomputable abbrev leftZ (k : ℕ) := growZ (G₁ (Nat.le_succ (k + 1))) (k + 1)
noncomputable abbrev rightX (k : ℕ) := growX (G₂ (Nat.le_succ (k + 1))) (k + 1)
noncomputable abbrev rightZ (k : ℕ) := growZ (G₂ (Nat.le_succ (k + 1))) (k + 1)

end SurfaceComputation.Frontier
