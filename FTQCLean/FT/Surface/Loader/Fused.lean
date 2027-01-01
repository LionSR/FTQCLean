/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Loader.Content
import FTQCLean.FT.Surface.Window.Controller.Bit

/-!
# Loading a private bit through the original feedback pulse

Only the lookahead parameter varies. At the scheduled distance
the vector and its entire draw are definitionally those used by
the buffered compiler. All measurement tapes are retained.
-/

open Finset Matrix SurfaceComputation
open SurfaceGrowth PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader

open SurfaceComputation.Window FrameDem

open Register.Factory
open Register.Factory.Prepared
open Bell (pa)

variable {m : ℕ} (b : ℕ) (f : Basis.Fault m) (x : F2)

noncomputable def prepare (r : Basis.Word m) :=
  let B := square m
  pa (Patch.finalFault f) *ᵥ (pa (Basis.kick m x + B.decision false b r) *ᵥ
    (B.R.run f r (Fin.last _) *ᵥ Patch.product false _))

theorem fused (r : Basis.Word m) :
    Scanned.Phase (prepare b f x r) (pa (Basis.kick m x) *ᵥ (square m).vector false b f r) := by
  rw [Patch.vector, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  exact chain (displace _ (Initialization.reverse (phase_pair ..))) (Basis.commute ..)

theorem weight_fused (r : Basis.Word m) :
    mass (prepare b f x r) = mass ((square m).prepare false f r) :=
  (fused b f x r).weight.trans ((Register.mass_isometry (Bell.pa_iso _) _).trans
    ((square m).vector_weight false b f r))

noncomputable def draw : Draw (Square m) where
  Tape := Basis.Word m
  weight r := mass (prepare b f x r)
  value r := Block.pack (prepare b f x r)
  nonneg _ := mass_nonneg _
  total := by simp_rw [weight_fused]; exact (square m).total false f

theorem original : draw (m + 1) f x = Buffered.draw f x := rfl

noncomputable def output (j : Bell.Single m) : Square m :=
  ⟨pa j *ᵥ (square m).goal false,
    (Register.mass_isometry (Bell.pa_iso _) _).trans ((square m).unit false)⟩

theorem landed {j : SurfaceQubit m → F2} (h : Content (square m) b f j) :
    (draw b f x).Ensures (fun u => Scanned.Phase u.ket
      (output (Basis.kick m x + (j,phaseMask (square m) b f))).ket) := by
  intro r hr
  have nz : prepare b f x r ≠ 0 := by
    intro e
    exact hr.ne (by change 0 = mass (prepare b f x r); simp [e])
  refine Block.ray nz (output _).unit ?_
  obtain ⟨c,_,eq⟩ := Initialization.reverse (fused b f x r)
  obtain ⟨a,t⟩ := fixed_ray _ _ _ h r
  let z := phaseMask (square m) b f
  obtain ⟨e,_,p⟩ := Initialization.reverse
    (phase_pair (Basis.kick m x) (j,z) ((square m).goal false))
  refine ⟨c * (a * e),?_⟩
  rw [eq, t, Matrix.mulVec_smul]
  dsimp only [output]
  rw [← smul_smul, ← smul_smul, ← p]

noncomputable def released (z : SurfaceQubit m → F2) : Square m :=
  output (Basis.kick m x + (0,z))

theorem drawn {j : SurfaceQubit m → F2} (h : Content (square m) b f j)
    {y : F2} (kick : Basis.kick m x + (j, 0) = Basis.kick m y) :
    (draw b f x).Ensures (fun u =>
      Scanned.Phase u.ket (released y (phaseMask (square m) b f)).ket) := by
  have eq (z : SurfaceQubit m → F2) : Basis.kick m x + (j,z) = Basis.kick m y + (0,z) := by
    rw [← kick, add_assoc]
    simp
  have a := landed b f x h
  simp_rw [eq] at a
  exact a

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader
