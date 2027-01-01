/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.Preparation.Register
import FTQCLean.FT.Surface.Trellis.Preparation.Residual
import FTQCLean.FT.Surface.Window.Preparation.FinalSupport

/-!
# One-report recovery on both noisy check streams

The X and Z corrections use only the two finite spatial registers.
The joint sample uses the Kraus vector including the actual noisy
correction pulse. The comparison frame is a function of the physical
fault draw only. Its phase guarantee holds on all positive branches.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization

open Register.Factory
open Memory.Extraction (Stamp)
open Bell (pa Mask)
open Layout (frameX frameZ)

namespace Patch

variable {P X Z : Type} [Fintype P] [DecidableEq P] [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] (B : Patch P X Z) (plus : Bool)

variable (f : Pulse P X Z)

noncomputable def online (t : Tape P X Z) : Mask P :=
  (Trellis.answer B.x (!plus) (fun i => (t i).1),
   Trellis.answer B.z plus (fun i => (t i).2))

noncomputable def onlineVector (t : Tape P X Z) :=
  (pa (finalFault f) * (pa (B.online plus t) * B.R.run f t (Fin.last _))) *ᵥ product plus P

noncomputable def onlineError : Mask P :=
  (Trellis.residual B.x (!plus) (B.R.xHistory f), Trellis.residual B.z plus (B.R.zHistory f))

theorem onlineWeight (t : Tape P X Z) :
    mass (B.onlineVector plus f t) = mass (B.prepare plus f t) := by
  simp only [onlineVector, prepare, op, ← Matrix.mulVec_mulVec,
    Register.mass_isometry (Bell.pa_iso _)]

theorem onlinePure (t : Tape P X Z) :
    ∃ c : ℂ, B.onlineVector plus f t = c • (pa (B.onlineError plus f) *ᵥ B.goal plus) := by
  apply B.pureWith plus f t (B.online plus t) (B.onlineError plus f)
  · intro s h
    simp only [online, Trellis.answer_eq]
    exact Trellis.agrees _ _ h
  intro s h
  simp only [online, Trellis.answer_eq]
  exact Trellis.agrees _ _ h

noncomputable def onlineDraw : Draw (Block P) where
  Tape := Tape P X Z
  weight t := mass (B.onlineVector plus f t)
  value t := Block.pack (B.onlineVector plus f t)
  nonneg _ := mass_nonneg _
  total := by simp_rw [onlineWeight]; exact B.total plus f

theorem onlineDelivered :
    (B.onlineDraw plus f).Ensures (fun v =>
      Scanned.Phase v.ket (pa (B.onlineError plus f) *ᵥ B.goal plus)) := by
  intro t h
  exact Block.ray (fun e => h.ne (by change 0 = mass (B.onlineVector plus f _); simp [e]))
    ((Register.mass_isometry (Bell.pa_iso _) _).trans (B.unit plus)) (B.onlinePure plus f t)

variable {Ω : Type} (path : Ω → Finset B.Location) (M : Ω → B.Location → Stamp)

theorem onlineCharge {ρ : B.Location → ℝ} {r : ℝ}
    (pos : ∀ e, 0 ≤ ρ e) (bound : ∀ e, ρ e ≤ rate r) (hr : 0 ≤ r) (hu : r ≤ 1) :
    Charges path ρ univ (fun ω => support (B.onlineError plus (B.draw path M ω))) r := by
  have a : 0 ≤ Charges.sideRate r := sq_nonneg _
  have t := (Charges.side_le hr hu).trans hu
  have c : loss (Charges.sideRate r) ≤ 1 := by unfold loss; nlinarith
  refine Charges.either pos hr hu ?_ ?_
  · intro U
    exact B.transfer path M pos frameX (fun ω => B.R.xHistory (B.draw path M ω))
      (fun _ _ ne he => ne (congrArg Prod.fst he)) (sq_nonneg _) c bound
      (Trellis.charge B.x (!plus) _ a t U)
  intro U
  exact B.transfer path M pos frameZ (fun ω => B.R.zHistory (B.draw path M ω))
    (fun _ _ ne he => ne (congrArg Prod.snd he)) (sq_nonneg _) c bound
    (Trellis.charge B.z plus _ a t U)

end Patch

end LatticeSurgery.Seam.Parallel.Initialization
