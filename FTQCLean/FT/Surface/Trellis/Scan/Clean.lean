/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.Scan.Closure
import FTQCLean.FT.Surface.Trellis.Scan.Devices
import FTQCLean.FT.Surface.Trellis.Scan.Strips

/-!
# Destructive terminal consistency, with arbitrary measured sheets

A physical correction is the decoder frame plus the measured
Bell sheet. Its two measured syndromes vanish even for a bad draw.
This is a statement about a classical correction word and does
not remove any physical residual after the noisy feedback.
-/

open Finset Matrix ZFrame SurfaceComputation

namespace LatticeSurgery.Seam.Parallel

open Time Time.Detector
open Bell (Sheet MemTape MergeTape SplitTape sz sx)

namespace DecoderPort

open Frontier (witness finish_witness recorded memX memZ inherited standard_close)

variable {m T : ℕ}

theorem pulled (o : Fin (T + 1) → Early.OldWord m) (x : Early.Word m) :
    capH m *ᵥ (inherited m T).finish id ((inherited m T).ready id o) (capH m *ᵥ x) =
      capH m *ᵥ x := by
  classical
  let g := witness o x
  let f := Function.extend (frameEmb m T) g 0
  have e : f ∘ frameEmb m T = g :=
    funext fun i => (frameEmb m T).injective.extend_apply _ _ _
  have eq : ∀ a : Time.Detector.Slot m T → F2,
      (outProblem m T).H *ᵥ a = FrameDem.detMat (capH m) T *ᵥ (a ∘ frameEmb m T) :=
    DistProblem.pull_H_mulVec (FrameDem.problem (capH m) (capL m) T) (frameEmb m T)
  have h := (inherited m T).minimum.1 f
  rw [eq, eq, e] at h
  rw [← Frontier.Port.last, Frontier.Port.raw _ _ _ (Frontier.standard _),
    ← recorded, FrameDem.detect_record]
  change capH m *ᵥ outgoing (history ((inherited m T).decoder.decode
    (FrameDem.detMat (capH m) T *ᵥ g))) = _
  rw [← final_comp_frameEmb]
  funext c
  rw [FrameDem.syndrome_final]
  have z := FrameDem.syndrome_final (A := capH m) g c
  rw [show FrameDem.final g = x from finish_witness o x] at z
  simp_rw [h]
  exact z.symm

theorem memory_check (o : Memory.Reports m T) (r : Sheet m) :
    sz (applyHold (memory o) r) = sz r ∧ sx (applyHold (memory o) r) = sx r :=
  ⟨standard_close (fun i => (o i).1) r.1 (capH m) (capL m),
    standard_close (fun i => (o i).2) r.2 (mergePatchHX m) (capLZ m)⟩

theorem joint_check (o : Reports m T) (r : Sheet m) :
    sz (applyJoint (merge o) r) = sz r ∧ sx (applyJoint (merge o) r) = sx r := by
  refine ⟨pulled (fun i => (o i).1 ∘ Sum.inl) r.1, ?_⟩
  let g := Bell.pad r.2
  have e : surfaceMergeHX m *ᵥ g = sx r := by
    rw [mergeHX_mulVec]
    change sx r + mergeBridgeHX m *ᵥ 0 = _
    rw [Matrix.mulVec_zero, add_zero]
  have z := standard_close (fun i => (o i).2) g (surfaceMergeHX m) (xMergedMat m)
  rw [e] at z
  unfold sx applyJoint merge
  rw [mergePatchHX_splitResidual]
  exact z

end DecoderPort

end LatticeSurgery.Seam.Parallel
