/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Initialization.FinalFault

/-!
# The ray after a single physical feedback pulse

Every private preparation tape of positive weight gives the same
ray. To identify that ray one nonzero branch suffices. Such a branch
exists by trace preservation, with no postselection.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization

open Register.Factory
open Memory.Extraction (Stamp Plan Reservation atRound frameOrder finalMark single)
open Bell (pa Mask)

namespace Patch

variable {P X Z : Type} [Fintype P] [DecidableEq P] [Fintype X] [DecidableEq X]
  [Fintype Z] [DecidableEq Z] (B : Patch P X Z) (plus : Bool)

theorem identified (q : P) :
    Scanned.Phase (B.displaced plus (B.fired q)) (pa (Pi.single q 1, 0) *ᵥ B.goal plus) := by
  have hp := B.total plus (B.fired q)
  obtain ⟨r, _, hr⟩ := exists_ne_zero_of_sum_ne_zero (hp.trans_ne one_ne_zero)
  obtain ⟨c, hc⟩ := B.pure plus (B.fired q) r
  have nc : c ≠ 0 := by
    intro he
    exact hr ((mass_eq_zero_iff _).mpr (by rw [hc, he, zero_smul]))
  obtain ⟨d, hd⟩ := B.pure plus 0 r
  rw [displaced, B.no_residual, Bell.pa_zero, Matrix.one_mulVec] at hd
  rw [B.final_act, hd, Matrix.mulVec_smul] at hc
  refine unit_phase (B.displaced_mass _ _) ((Register.mass_isometry
    (Bell.pa_iso _) _).trans (B.unit plus)) ⟨c⁻¹ * d, ?_⟩
  rw [← smul_smul, hc, inv_smul_smul₀ nc]

end Patch

open SurfaceUniversal PatchRegister

theorem last_square (m : ℕ) (q : SurfaceQubit m) :
    let B := square m
    Scanned.Phase (pa (B.residual false (B.fired q)) *ᵥ Target.ket m .zero)
      (pa (Pi.single q 1, 0) *ᵥ Target.ket m .zero) := by
  intro B
  exact chain (displace _ (reverse (zero_phase m)))
    (chain (B.identified false q) (displace _ (zero_phase m)))

end LatticeSurgery.Seam.Parallel.Initialization
