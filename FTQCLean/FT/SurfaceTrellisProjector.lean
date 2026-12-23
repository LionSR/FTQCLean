/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceTrellisParity

/-!
# The merge law with the online parity tie rule

Follow the split proof for arbitrary consistent phase decoding.
The projection on every compatible branch uses the actual sign
selected by the frontier. The mismatch event depends only on
the charged history. There is no conditioning on a private bit.
-/

open Finset Matrix

namespace SurfaceComputation.Frontier

open LatticeSurgery LatticeSurgery.Seam LatticeSurgery.Seam.Noise
open LatticeSurgery.Seam.Time LatticeSurgery.Seam.Time.Detector

variable {m T : ℕ}

open Toric.Extraction (bitSign)
open ZFrame

theorem projector (dec : Decoder (outProblem m T))
    {decZ : Decoder (splitProblem m T)} (hZ : decZ.IsConsistent) {f : Slot m T → F2}
    {z : SplitSlot m T → F2} (hgood : ¬ Wrong (history f)) (hframe : ¬ FrameFails dec f)
    (hsplit : ¬ SplitFails decZ z) (o : Tape m T) (xo : Fin (T + 1) → SurfaceMergeXCheck m → F2)
    (t : Fin m → F2) (w : Early.OldWord m) (wx : SurfaceMergeXCheck m → F2) :
    ∃ κ : ℂ, ∀ ψ ∈ (incoming m).codeSpace,
      (zFrameKraus decZ xo wx * (frameKraus dec o w * finishedZ (history f) z o xo t)) *ᵥ ψ =
        κ • (Split.parityProj m (label o) *ᵥ ψ) := by
  obtain ⟨c, hc, hψc⟩ := finishedZ_apply (history f) z o xo t
  by_cases hc0 : c = 0
  · refine ⟨0, fun ψ hψ => ?_⟩
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hψc ψ hψ, hc0]
    simp
  have hx := hc hc0
  by_cases hfit : o = tape (history f) (seed (history f) o)
  swap
  · refine ⟨0, fun ψ hψ => ?_⟩
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hψc ψ hψ,
      finished_apply _ o _ hψ, ite_eq_right hfit]
    simp
  have bit_eq : label o = bit (seed (history f) o) := by
    exact (congrArg label hfit).trans (correct hgood _)
  obtain ⟨κz, hκz⟩ := zFrameKraus_apply hZ hsplit hx wx (label o)
  refine ⟨c * Split.scalar (seed (history f) o + syndrome (lastData (history f)))
      (t + FrameDem.final z ∘ Sum.inr) *
      bitSign (splitResidual (FrameDem.final z) ⬝ᵥ frameCorrection dec o w) *
      (if Early.oldWord (outgoing (history f)) = w then 1 else 0) * κz, fun ψ hψ => ?_⟩
  have key := frameKraus_shift dec hframe (seed (history f) o) w
    (Split.projected_mem (label o) hψ)
  rw [← hfit] at key
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hψc ψ hψ,
    finished_apply _ o _ hψ, ite_eq_left hfit, ← bit_eq]
  simp only [Matrix.mulVec_smul]
  rw [frameKraus_zph, key]
  simp only [Matrix.mulVec_smul]
  rw [hκz ψ hψ]
  simp only [smul_smul]
  congr 1
  ring

end SurfaceComputation.Frontier
