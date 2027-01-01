/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Controller.Budget
import FTQCLean.FT.Surface.Prepared.BasisInput.Pulse

/-!
# Loading a classical bit with sliding feedback

The known logical X is fused into the same noisy final pulse. On
every fault draw, summing over private measurements costs unit mass.
On a good draw the target can be expressed in the comparison frame.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Buffered

open Initialization (Block)

variable {m : ℕ} (f : Basis.Fault m) (b : F2)

noncomputable def prepare (t : Basis.Word m) :=
  let B := square m
  pa (Initialization.Patch.finalFault f) *ᵥ (pa (Basis.kick m b + B.decision false (m + 1) t) *ᵥ
    (B.R.run f t (Fin.last _) *ᵥ Initialization.Patch.product false _))

theorem fused (t : Basis.Word m) :
    Scanned.Phase (prepare f b t) (pa (Basis.kick m b) *ᵥ (square m).vector false (m + 1) f t) := by
  rw [Initialization.Patch.vector, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  exact chain (displace _ (Initialization.reverse (phase_pair ..))) (Basis.commute ..)

theorem weight (t : Basis.Word m) :
    mass (prepare f b t) = mass ((square m).prepare false f t) :=
  (fused f b t).weight.trans ((Register.mass_isometry (Bell.pa_iso _) _).trans
    ((square m).vector_weight false (m + 1) f t))

noncomputable def draw : Draw (Square m) where
  Tape := Basis.Word m
  weight t := mass (prepare f b t)
  value t := Block.pack (prepare f b t)
  nonneg _ := mass_nonneg _
  total := by simp_rw [weight]; exact (square m).total false f

theorem drawn (ok : ¬ (square m).overflow false (m + 1) f) (a : Bell.Single m)
    (phase : Scanned.Phase (pa ((square m).substitute false (m + 1) f) *ᵥ (square m).goal false)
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
  obtain ⟨d, he⟩ := (square m).vector_pure false (m + 1) f ok t
  obtain ⟨s, _, eq⟩ := Initialization.reverse (chain (displace _ phase) (Basis.moved a b))
  refine ⟨c * d * s, ?_⟩
  rw [e, he, Matrix.mulVec_smul, eq, smul_smul, smul_smul]

end Buffered

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
