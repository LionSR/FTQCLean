/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.Scan.Parity

/-!
# Uniformity over parity ties

Charge the existence of any minimum leaving a wrong parity.
The very same connected sets cover them all. This retains the
earlier detector reference law without requiring the two tie rules
to agree on unsupported records or on failed histories.
-/

open Finset Matrix
open ComposableFT (clusterBound)

namespace SurfaceComputation.Frontier

open LatticeSurgery LatticeSurgery.Seam LatticeSurgery.Seam.Noise
open LatticeSurgery.Seam.Time LatticeSurgery.Seam.Time.Detector

variable {m T : ℕ}

def AtRisk (h : History m T) : Prop :=
  ∃ dec : Decoder (problem m T), dec.IsMinWeight ∧
    L m T *ᵥ (pack h + dec.decode (H m T *ᵥ pack h)) ≠ 0

variable {h : History m T}

theorem safe (ok : ¬ AtRisk h) : ¬ Wrong h :=
  fun e => ok ⟨_, (seam _ _).minimum, e⟩

theorem legacy (ok : ¬ AtRisk h) : ¬ Bad .detector h := by
  rintro ⟨s, bad⟩
  let o := tape h s
  have a : L m T *ᵥ (pack h + pack (correction o)) = 0 := by
    rw [correction, pack_history, show differences o = _ from differences_tape h s]
    exact not_not.mp fun ne => ok ⟨_, (problem _ _).isMinWeight_minWeightDecoder, ne⟩
  have b := congrFun a ()
  rw [Matrix.mulVec_add, Pi.add_apply, Pi.zero_apply] at b
  have e := first_parity (correction o) (seed (correction o) o)
  rw [(correction_spec o).1] at e
  have u : bit (o 0 ∘ Sum.inr) = bit s + (L m T *ᵥ pack h) () := first_parity h s
  rw [u] at e
  have same : (L m T *ᵥ pack h) () = (L m T *ᵥ pack (correction o)) () := by
    exact add_right_cancel (b.trans (CharTwo.add_self_eq_zero _).symm)
  rw [same] at e
  exact bad (add_right_cancel e.symm)

theorem any_min {Ω : Type*} {p : ℝ} (hp : 0 ≤ p)
    (hr : 2 * Real.exp 1 * (↑(10 : ℕ) : ℝ) * Real.sqrt p < 1)
    (path : Ω → Finset (Slot m T)) :
    Witnessed path (fun _ => p) (univ.map (Function.Embedding.refl _))
      (fun ω => AtRisk (history (F2.indicator (path ω))))
      (clusterBound (Fintype.card (Slot m T)) 10 (distance m T) p) := by
  classical
  refine Witnessed.ofCluster (Function.Embedding.refl _) (problem m T).adjGraph degree_le
    (by norm_num) (by simp [distance]) hp hr path (fun _ => by rw [map_refl]) ?_
  rintro ω ⟨dec, good, wrong⟩
  rw [pack_history] at wrong
  obtain ⟨C, a, b, c⟩ := good.isClusterHalving.exists_halfFaulty_cluster_of_fail
    (distance_ge m T) wrong
  exact ⟨C, a, b, by rwa [F2.support_indicator] at c⟩

end SurfaceComputation.Frontier
