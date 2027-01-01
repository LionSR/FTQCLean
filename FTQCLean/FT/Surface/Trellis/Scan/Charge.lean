/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.Scan.AllMin

/-!
# Single-draw witnesses for the two signals of the Z record

The wrong incoming parity and the wrong outgoing frame share one
set of physical charges. The sum of their two volume bounds is
the original 24 d³. The phase frame is handled separately.
-/

open Finset Matrix

namespace SurfaceComputation.Frontier

open LatticeSurgery LatticeSurgery.Seam LatticeSurgery.Seam.Noise
open LatticeSurgery.Seam.Time LatticeSurgery.Seam.Time.Detector

variable {Ω : Type*} {d : ℕ}

theorem charged (hd : 1 ≤ d) {p : ℝ} (hp : 0 ≤ p)
    (hr : 2 * Real.exp 1 * (↑(10 : ℕ) : ℝ) * Real.sqrt p < 1)
    (path : Ω → Finset (Slot (d - 1) (d - 1))) :
    Witnessed path (fun _ => p) (univ.map (Function.Embedding.refl _))
      (fun ω => AtRisk (history (F2.indicator (path ω))) ∨
        FrameFails (inherited (d - 1) (d - 1)).decoder (F2.indicator (path ω)))
      (uniformBound 24 10 p d) := by
  classical
  obtain ⟨hdist, hcard⟩ := mergeZZ_card_le d hd
  have a := any_min hp hr path
  have b := witnessed_frame (path := path) _ (inherited (d - 1) (d - 1)).minimum.isClusterHalving
    (Function.Embedding.refl _) hp hr path (fun _ => by rw [map_refl])
  rw [hdist] at a
  refine (a.or (fun _ => hp) b).mono (by rw [union_self]) ?_ ?_
  · exact fun _ h => h
  have hV : (0 : ℝ) ≤ Fintype.card (Slot (d - 1) (d - 1)) := by positivity
  have h := clusterBound_le_uniform hV hcard (by norm_num) (le_refl 10) hd le_rfl hp hr
  have k : ComposableFT.clusterBound (Fintype.card (Slot (d - 1) (d - 1))) 10 (d - 1 + 1) p ≤
      uniformBound 12 10 p d :=
    clusterBound_le_uniform hV hcard (by norm_num) le_rfl hd (by omega) hp hr
  refine (add_le_add h k).trans_eq ?_
  rw [uniformBound_add]
  norm_num

end SurfaceComputation.Frontier
