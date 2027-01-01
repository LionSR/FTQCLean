/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Register.Thresholds.Prepared

/-!
# Physical preparation of an arbitrary computational basis bit

The known logical X string is included in the classical control for
the last feedback layer. The layer still has one noisy pulse on each
data qubit. No separate X gate is applied to the released patch.
The actual private weights are computed on the fused circuit.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Basis

open SurfaceGrowth
open Initialization (Block)

abbrev Fault (m : ℕ) := Initialization.Pulse (SurfaceQubit m) (RX m m) (RZ m m)
abbrev Word (m : ℕ) := Initialization.Tape (SurfaceQubit m) (RX m m) (RZ m m)

variable {m : ℕ}

noncomputable def kick (m : ℕ) (b : F2) : Bell.Single m :=
  if b = 0 then 0 else (surfaceXLog m, 0)

theorem kick_zero (m : ℕ) (b : F2) :
    pa (kick m b) *ᵥ Target.ket m .zero = (surfaceLogicalBlock m).ket b := by
  rcases F2.eq_zero_or_eq_one b with rfl | rfl
  · rw [kick, ite_eq_left rfl, Bell.pa_zero, Matrix.one_mulVec]
    rfl
  rw [kick, ite_eq_right one_ne_zero, pa, CodeGrowth.W, zph_zero, Matrix.mul_one]
  rfl

theorem commute {I : Type} [Fintype I] [DecidableEq I] (a b : Bell.Mask I)
    (x : (I → F2) → ℂ) :
    Scanned.Phase (pa a *ᵥ (pa b *ᵥ x)) (pa b *ᵥ (pa a *ᵥ x)) := by
  have h := phase_pair a b x
  rw [add_comm a b] at h
  exact chain h (Initialization.reverse (phase_pair b a x))

theorem moved (a : Bell.Single m) (b : F2) :
    Scanned.Phase (pa (kick m b) *ᵥ (pa a *ᵥ (square m).goal false))
      (pa a *ᵥ (surfaceLogicalBlock m).ket b) := by
  rw [← kick_zero]
  exact chain (commute ..) (displace _ (displace _ (zero_phase m)))

variable (f : Fault m) (b : F2)

/-- The physical circuit finishes with the same fault on the same
data pulse for either classical input. -/
noncomputable def prepare (t : Word m) :=
  let B := square m
  pa (Initialization.Patch.finalFault f) *ᵥ (pa (kick m b + B.feed false t) *ᵥ
    (B.R.run f t (Fin.last _) *ᵥ Initialization.Patch.product false _))

theorem fused (t : Word m) :
    Scanned.Phase (prepare f b t) (pa (kick m b) *ᵥ (square m).prepare false f t) := by
  rw [Initialization.Patch.prepare, Initialization.Patch.op, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec]
  exact chain (displace _ (Initialization.reverse (phase_pair ..))) (commute ..)

theorem weight (t : Word m) :
    mass (prepare f b t) = mass ((square m).prepare false f t) :=
  (fused f b t).weight.trans (Register.mass_isometry (Bell.pa_iso _) _)

noncomputable def draw : Draw (Square m) where
  Tape := Word m
  weight t := mass (prepare f b t)
  value t := Block.pack (prepare f b t)
  nonneg _ := mass_nonneg _
  total := by simp_rw [weight]; exact (square m).total false f

theorem drawn :
    (draw f b).Ensures (fun u => Scanned.Phase u.ket
      (pa ((square m).residual false f) *ᵥ (surfaceLogicalBlock m).ket b)) := by
  intro t ht
  have nz : prepare f b t ≠ 0 := by
    intro h
    exact ht.ne (by change 0 = mass (prepare f b t); simp [h])
  refine Block.ray nz ?_ ?_
  · rw [Register.mass_isometry (Bell.pa_iso _), ← kick_zero,
      Register.mass_isometry (Bell.pa_iso _), Target.norm]
  obtain ⟨c, _, e⟩ := Initialization.reverse (fused f b t)
  obtain ⟨d, he⟩ := (square m).pure false f t
  obtain ⟨a, _, eq⟩ := Initialization.reverse (moved ((square m).residual false f) b)
  refine ⟨c * d * a, ?_⟩
  rw [e, he, Matrix.mulVec_smul, Initialization.Patch.displaced, eq, smul_smul, smul_smul]

end Basis

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
