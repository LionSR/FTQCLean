/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.Controller.Jobs
import FTQCLean.FT.Surface.Prepared.BasisInput.Pulse

/-!
# Preparing the input bit with one fused physical pulse

The data-loading pulse includes the known logical bit and both
frames produced by the one-report ports. Only the unchanged
preparation draw contributes to its probability.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Streaming

open Initialization (Block)

variable {m : ℕ} (f : Basis.Fault m) (b : F2)

noncomputable def prepare (t : Basis.Word m) :=
  let B := square m
  pa (Initialization.Patch.finalFault f) *ᵥ (pa (Basis.kick m b + B.online false t) *ᵥ
    (B.R.run f t (Fin.last _) *ᵥ Initialization.Patch.product false _))

theorem fused (t : Basis.Word m) :
    Scanned.Phase (prepare f b t) (pa (Basis.kick m b) *ᵥ (square m).onlineVector false f t) := by
  rw [Initialization.Patch.onlineVector, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  exact chain (displace _ (Initialization.reverse (phase_pair ..))) (Basis.commute ..)

theorem weight (t : Basis.Word m) :
    mass (prepare f b t) = mass ((square m).prepare false f t) :=
  (fused f b t).weight.trans ((Register.mass_isometry (Bell.pa_iso _) _).trans
    ((square m).onlineWeight false f t))

noncomputable def draw : Draw (Square m) where
  Tape := Basis.Word m
  weight t := mass (prepare f b t)
  value t := Block.pack (prepare f b t)
  nonneg _ := mass_nonneg _
  total := by simp_rw [weight]; exact (square m).total false f

theorem drawn (a : Bell.Single m)
    (phase : Scanned.Phase (pa ((square m).onlineError false f) *ᵥ (square m).goal false)
      (pa a *ᵥ (square m).goal false)) :
    (draw f b).Ensures (fun u => Scanned.Phase u.ket (pa a *ᵥ (surfaceLogicalBlock m).ket b)) := by
  intro t ht
  have nz : prepare f b t ≠ 0 := by
    intro h
    exact ht.ne (by change 0 = mass (prepare f b t); simp [h])
  refine Block.ray nz ?_ ?_
  · rw [Register.mass_isometry (Bell.pa_iso _), ← Basis.kick_zero,
      Register.mass_isometry (Bell.pa_iso _), Target.norm]
  obtain ⟨c, _, e⟩ := Initialization.reverse (fused f b t)
  obtain ⟨d, he⟩ := (square m).onlinePure false f t
  obtain ⟨s, _, eq⟩ := Initialization.reverse (chain (displace _ phase) (Basis.moved a b))
  refine ⟨c * d * s, ?_⟩
  rw [e, he, Matrix.mulVec_smul, eq, smul_smul, smul_smul]

end Streaming

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
