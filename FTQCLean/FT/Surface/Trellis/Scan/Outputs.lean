/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.Scan.Stencil

/-!
# Emission of the memory and merge corrections

Each side consumes the Z or X reports as they arrive followed
by one terminal Bell syndrome. The merge keeps only the old Z
checks for the outgoing X correction. Its separate incoming
parity port stops one call earlier.
-/

open Finset Matrix

namespace SurfaceComputation.Frontier

open LatticeSurgery LatticeSurgery.Seam LatticeSurgery.Seam.Noise
open LatticeSurgery.Seam.Time LatticeSurgery.Seam.Time.Detector

variable {m T : ℕ}


theorem memX_port (o : Fin (T + 1) → Early.OldWord m) (w : Early.OldWord m) :
    FrameDem.final ((memX m T).decoder.decode (FrameDem.detect T (memRecord o w))) =
      (memX m T).emit id (memRecord o w) :=
  ((memX m T).raw _ _ (standard _)).symm

theorem memZ_port (o : Fin (T + 1) → Word (SurfaceMergeXCheck m))
    (w : Word (SurfaceMergeXCheck m)) :
    FrameDem.final ((memZ m T).decoder.decode (zDetect o w)) =
      (memZ m T).emit id (zRecord o w) :=
  ((memZ m T).raw _ _ (standard _)).symm

theorem inherited_port (o : Tape m T) (w : Early.OldWord m) :
    frameCorrection (inherited m T).decoder o w = (inherited m T).emit id (frameRecord o w) :=
  ((inherited m T).raw _ _ (standard _)).symm

theorem split_port (o : Fin (T + 1) → Word (SurfaceMergeXCheck m))
    (w : Word (SurfaceMergeXCheck m)) :
    zCorrection (split m T).decoder o w = splitResidual ((split m T).emit id (zRecord o w)) :=
  congrArg splitResidual ((split m T).raw _ _ (standard _)).symm

def storage (q l k : ℕ) := q + (k + 1) * (2 ^ q * 2 ^ l)

theorem fits {Q L : Type} [Fintype Q] [DecidableEq Q] [Fintype L] [DecidableEq L] {k : ℕ} :
    Fintype.card (Register Q L k) ≤ 2 ^ storage (Fintype.card Q) (Fintype.card L) k := by
  rw [size, storage, pow_add, pow_mul (2 : ℕ) (k + 1)]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.lt_two_pow_self) _)

end SurfaceComputation.Frontier
