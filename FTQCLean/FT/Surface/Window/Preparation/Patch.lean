/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Preparation.Compare
import FTQCLean.FT.Surface.Window.Preparation.Paired

/-!
# A physical patch preparation with sliding feedback

The initial product, both noisy scans, the final feedback pulse
and its fault location are identical to the original schedule.
Only the classical rule computing that pulse changes. Every
fault draw gives a normalized private-tape law, including draws
with a dense cluster.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization

open SurfaceComputation.Window

open ZFrame CodeGrowth SurfaceGrowth
open LatticeSurgery.Seam.Persistent (shift)
open Register.Factory Memory.Extraction
open Bell (pa Mask)


namespace Patch

variable {P X Z : Type} [Fintype P] [DecidableEq P] [Fintype X] [DecidableEq X]
  [Fintype Z] [DecidableEq Z] (B : Patch P X Z) (plus : Bool) (b : ℕ)

variable (f : Pulse P X Z)

noncomputable def decision (r : Tape P X Z) : Mask P :=
  let s := B.runPort plus b r
  (B.x.result (!plus) b s.1, B.z.result plus b s.2)

theorem decision_eq (r : Tape P X Z) :
    B.decision plus b r =
      (B.x.buffered (!plus) b (fun i => (r i).1), B.z.buffered plus b (fun i => (r i).2)) := by
  unfold decision
  rw [delivered_words]
  rfl

noncomputable def vector (r : Tape P X Z) :=
  (pa (finalFault f) * (pa (B.decision plus b r) * B.R.run f r (Fin.last _))) *ᵥ product plus P

def overflow : Prop :=
  B.x.overflow (!plus) b (B.R.xHistory f) ∨ B.z.overflow plus b (B.R.zHistory f)

/-- A comparison mask, defined solely from the fault draw. -/
noncomputable def substitute : Mask P :=
  (B.x.proxy (!plus) b (B.R.xHistory f), B.z.proxy plus b (B.R.zHistory f))

theorem vector_weight (r : Tape P X Z) :
    mass (B.vector plus b f r) = mass (B.prepare plus f r) := by
  simp only [vector, prepare, op, ← Matrix.mulVec_mulVec, Register.mass_isometry (Bell.pa_iso _)]

theorem vector_pure (ok : ¬ B.overflow plus b f) (r : Tape P X Z) :
    ∃ c : ℂ, B.vector plus b f r = c • (pa (B.substitute plus b f) *ᵥ B.goal plus) := by
  rw [vector, decision_eq]
  exact B.pureWith plus f r _ (B.substitute plus b f)
    (fun _ h => B.x.agrees _ _ (not_or.mp ok).1 h)
    (fun _ h => B.z.agrees _ _ (not_or.mp ok).2 h)

noncomputable def buffered : Register.Factory.Draw (Block P) where
  Tape := Tape P X Z
  weight r := mass (B.vector plus b f r)
  value r := Block.pack (B.vector plus b f r)
  nonneg _ := mass_nonneg _
  total := by simp_rw [vector_weight]; exact B.total plus f

theorem delivered (ok : ¬ B.overflow plus b f) :
    (B.buffered plus b f).Ensures (fun u =>
      Scanned.Phase u.ket (pa (B.substitute plus b f) *ᵥ B.goal plus)) := by
  intro r hr
  exact Block.ray (fun e => hr.ne (by change 0 = mass (B.vector plus b f _); simp [e]))
    ((Register.mass_isometry (Bell.pa_iso _) _).trans (B.unit plus)) (B.vector_pure plus b f ok r)

end Patch

end LatticeSurgery.Seam.Parallel.Initialization
