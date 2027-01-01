/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.Scan.Clean
import FTQCLean.FT.Surface.Trellis.Scan.Live
import FTQCLean.FT.Surface.Trellis.Scan.Rect

/-!
# Terminal closures on both rectangular growth stages

The sheet read by a strip is always in the image of the checks.
Consistency gives the old rows, and the two gauge maps supply
the remaining rows. These statements include every bad draw.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical

namespace Streaming

open CodeGrowth Relay

variable {P X Z : Type} [Fintype P] [DecidableEq P] [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] {T : ℕ}

theorem growth_check (G : CodeGrowth.Growth P X Z) (o : Expansion.Reports X Z T) (r : Bell.Mask P) :
    Strip.words G.toCode (Strip.gauges G (Strip.read G o) r) = Strip.words G.toCode r :=
  Prod.ext
    (Frontier.changed_close (fun i => (o i).1) r.1 G.HZ G.oldZ G.zL G.gZ G.gZ_syn)
    (Frontier.changed_close (fun i => (o i).2) r.2 G.HX G.oldX G.xL G.gX G.gX_syn)

open Bell (sz sx Sheet)

theorem memory_return {m : ℕ} (o : Memory.Reports m T) (r : Sheet m) :
    sz (Bell.memDecode o r + r) = 0 ∧ sx (Bell.memDecode o r + r) = 0 := by
  obtain ⟨z, x⟩ := DecoderPort.memory_check o r
  rw [DecoderPort.mem]
  unfold sz sx at *
  simp only [Prod.fst_add, Prod.snd_add, Matrix.mulVec_add, z, x, F2.vec_add_self, and_self]

theorem joint_return {m : ℕ} (o : Bell.SplitTape m T) (r : Sheet m) :
    sz (Bell.mergeDecode o r + r) = 0 ∧ sx (Bell.mergeDecode o r + r) = 0 := by
  obtain ⟨z, x⟩ := DecoderPort.joint_check o.1 r
  rw [DecoderPort.joint]
  unfold sz sx at *
  simp only [Prod.fst_add, Prod.snd_add, Matrix.mulVec_add, z, x, F2.vec_add_self, and_self]

end Streaming

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
