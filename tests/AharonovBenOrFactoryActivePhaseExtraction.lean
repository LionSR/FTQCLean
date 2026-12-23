/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.ActivePhaseExtraction

/-! # Exact coordinate and Weyl phase regressions for a rotated active SUM -/

open FTQCLean.AharonovBenOr.FactoryActivePhaseExtraction
open FTQCLean.AharonovBenOr.JointPhaseExtractionFault
open Matrix
open scoped Matrix

private instance : Fact (Nat.Prime 11) := ⟨by decide⟩

private def weights : Fin 7 → (ZMod 11)ˣ := fun _ => Units.mk0 3 (by decide)

-- The inverse rotation turns a rotated Z kick into a dit shift at the
-- same physical coordinate, with the inverse weight.
example :
    inverseShift weights (Pi.single (6 : Fin 7) 6) =
      (Pi.single 6 2 : Fin 7 → ZMod 11) := by
  rw [inverseShift_single]
  congr 1
  change (6 : ZMod 11) / 3 = 2
  exact (div_eq_iff (by decide : (3 : ZMod 11) ≠ 0)).mpr (by decide)

-- The rotated X part becomes a phase at exactly that same coordinate,
-- with the minus sign from inverse Fourier.
example :
    inversePhase weights (Pi.single (6 : Fin 7) 4) =
      (Pi.single 6 10 : Fin 7 → ZMod 11) := by
  rw [inversePhase_single]
  decide

-- These do not replace the nontrivial cross term: both components
-- coexist in a single Kraus branch and contribute the Weyl phase.
example :
    -(Pi.single (6 : Fin 7) (6 : ZMod 11) ⬝ᵥ
      (Pi.single 6 4 : Fin 7 → ZMod 11)) = 9 := by
  decide

-- A spectator bank on either side does not change those amplitudes
-- by any conditional normalization.
example (R : Type) (v : R × (Fin 7 → ZMod 11) → ℂ)
    (η θ : FTQCLean.AharonovBenOr.JointPhaseExtractionFault.OtherPorts (Fin 7) 11 → ℂ)
    (u : FTQCLean.AharonovBenOr.JointPhaseExtractionFault.OtherPorts (Fin 7) 11 ×
      FTQCLean.AharonovBenOr.JointPhaseExtractionFault.OtherPorts (Fin 7) 11) :
    FTQCLean.AharonovBenOr.FactoryActiveExtraction.bankSlice u
      (FTQCLean.AharonovBenOr.RecoveryLaneFault.dataSpectator
        (FTQCLean.AharonovBenOr.RecoveryFaultSets.attachEarlier v η) θ) =
      (η u.1 * θ u.2) • v :=
  bankSlice_spectators v η θ u
