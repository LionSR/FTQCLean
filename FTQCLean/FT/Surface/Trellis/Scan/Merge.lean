/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.Scan.Frame
import FTQCLean.FT.Surface.LatticeSurgery.SplitStep

/-!
# Inherited rows and the terminal increment of a merge

Use the complete charged slot type, including the bridge columns
that have zero effect on this signal. In the inherited frame
problem the post-split increment belongs to the terminal slice.
-/

open Finset Matrix

namespace SurfaceComputation.Frontier

open LatticeSurgery LatticeSurgery.Seam LatticeSurgery.Seam.Noise
open LatticeSurgery.Seam.Time LatticeSurgery.Seam.Time.Detector

variable {m T : ℕ}

def clock (last : ℕ) : Slot m T → ℕ
  | .inl (.inl (t, _)) => t.val
  | .inl (.inr (t, _)) => t.val
  | .inr _ => last

theorem emb_time (v : FrameDem.Fault (Patches m) (OldZ m) T) :
    clock (T + 1) (frameEmb m T v) = Window.time v := by
  rcases v with ⟨i, q⟩|⟨i, r⟩
  · by_cases h : i.val ≤ T
    · simp [frameEmb, h, Window.time, clock]
    simp [frameEmb, h, Window.time, clock]
    omega
  rfl

theorem inherited_span (j : Fin (T + 2) × OldZ m) (v : Slot m T)
    (h : (outProblem m T).H j v ≠ 0) :
    clock (T + 1) v ≤ j.1.val ∧ j.1.val ≤ clock (T + 1) v + 1 := by
  classical
  rw [outProblem] at h
  by_cases w : ∃ u, frameEmb m T u = v
  · obtain ⟨u, rfl⟩ := w
    rw [DistProblem.pull_H_apply_emb] at h
    rw [emb_time]
    exact Window.span (capH m) j u h
  exact (h (DistProblem.pull_H_apply_of_not_mem _ _ _ (not_exists.mp w))).elim

noncomputable def inherited (m T : ℕ) : Port (outProblem m T) (Patches m) where
  time := clock (T + 1)
  limit := by
    rintro ((⟨i, q⟩|⟨i, r⟩)|p)
    · exact i.isLt.trans (Nat.lt_succ_self _)
    · exact i.isLt.trans (Nat.lt_succ_self _)
    exact Nat.lt_succ_self _
  span := inherited_span
  signal := {
    toFun := fun f => outgoing (history f)
    map_zero' := by rw [← final_comp_frameEmb]; simp [FrameDem.final, FrameDem.data, funext_iff]
    map_add' := outgoing_history_add }

noncomputable def split (m T : ℕ) : Port (splitProblem m T) (Data m) :=
  frame (surfaceMergeHX m) (xMergedMat m) T

noncomputable def memX (m T : ℕ) : Port (memProblem m T) (Patches m) :=
  frame (capH m) (capL m) T

noncomputable def memZ (m T : ℕ) : Port (memZProblem m T) (Patches m) :=
  frame (mergePatchHX m) (capLZ m) T

theorem inherited_eq (o : Tape m T) (w : Early.OldWord m) :
    frameCorrection (inherited m T).decoder o w = (inherited m T).read (frameDetect o w) :=
  (inherited m T).projection _

theorem split_eq (o : Fin (T + 1) → Word (SurfaceMergeXCheck m)) (w : Word (SurfaceMergeXCheck m)) :
    zCorrection (split m T).decoder o w = splitResidual ((split m T).read (zDetect o w)) :=
  congrArg splitResidual ((split m T).projection _)

end SurfaceComputation.Frontier
