/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Rolling.Lookahead.Joint
import FTQCLean.FT.Surface.Trellis.Preparation.Prepare

/-!
# The online preparation at the same physical interface

The residual X and final readout error are added before
minimum-weight recovery. No clean syndrome or clean data
are assumed at their junction. The conclusion compares
the real classical output laws.
-/

open Finset Matrix SurfaceComputation
open HGP.OpenPatch (Qubit)
open SurfaceGrowth

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Joint

open SurfaceComputation.Window FrameDem

open SurfaceUniversal ToggleLaw

variable {m : ℕ} (f : Pulse (Qubit m m) (RX m m) (RZ m m)) (e : PatchWord m)

noncomputable def live (a : F2) := ∑ r, Read.measure e ((square m).onlineVector false f r) a

noncomputable def combined := ((square m).onlineError false f).1 + e

theorem distribution : IsProbDist (live f e) := by
  constructor
  · exact fun _ => sum_nonneg fun _ _ => Read.nonneg _ _ _
  unfold live
  rw [sum_comm]
  simp_rw [Read.total, Patch.onlineWeight]
  exact Patch.total _ false _

theorem decoded (v : Bell.Mask (SurfaceQubit m)) (ψ : PatchWord m → ℂ)
    (h : ∃ c : ℂ, ψ = c • (Bell.pa v *ᵥ (square m).goal false))
    (good : ¬ Readout.Fails (v.1 + e)) : Read.measure e ψ 1 = 0 := by
  obtain ⟨c,h⟩ := h
  rw [h]
  apply sum_eq_zero
  intro y _
  by_cases z : (square m).goal false (y + v.1) = 0
  · simp [Register.Factory.Prepared.Input.one, z]
  obtain ⟨mem,raw⟩ := Read.goal_zero (m := m) _ z
  have a : Readout.decoded (y + e) = 0 := by
    have t := (Readout.decoded_eq good mem).trans raw
    rwa [← add_assoc, add_assoc y, F2.vec_add_self, add_zero] at t
  exact ite_eq_right (by rw [a]; exact zero_ne_one)

theorem correct (good : ¬ Readout.Fails (combined f e)) : live f e 1 = 0 :=
  sum_eq_zero fun r _ => decoded e _ _ ((square m).onlinePure false f r) good

theorem agrees (good : ¬ Readout.Fails (combined f e)) : live f e = Read.ideal m := by
  funext a
  rw [Read.ideal_eq]
  rcases F2.eq_zero_or_eq_one a with rfl|rfl
  · have t : live f e 0 + live f e 1 = 1 :=
      (Fin.sum_univ_two _).symm.trans (distribution f e).sum_eq_one
    rw [ite_eq_left rfl]
    rwa [correct f e good, add_zero] at t
  rw [correct f e good, ite_eq_right zero_ne_one]

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Joint
