/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.CleanWeylPreservation

/-! Regressions for the rotated syndrome sign and reference coherences. -/

open FTQCLean FTQCLean.AharonovBenOr CleanWeylPreservation
open CleanLogicalPreservation CleanRawSyndromeInstrument CleanPhaseRange

private instance : Fact (Nat.Prime 3) := ⟨by decide⟩
private abbrev W := Fin 1 → ZMod 3
private def check : W →+ W := AddMonoidHom.id W
private def z : W := fun _ => 1
private noncomputable def ρ : Matrix (W × Bool) (W × Bool) ℂ :=
  fun a b => if a.1 = 0 ∧ b.1 = 0 then 1 else 0

private theorem ρ_supported : Supported {x | check x = 0} ρ := by
  intro u v h
  rcases h with hu | hv
  · have hn : u.1 ≠ 0 := by simpa [check] using hu
    simp [ρ, hn]
  · have hn : v.1 ≠ 0 := by simpa [check] using hv
    simp [ρ, hn]

-- +1 modulation at the unit-weight coordinate displaces the
-- Fourier-frame support to -1, not +1.
example : Supported {x | check x = check (-z)} (shiftBack z ρ) := by
  simpa only [neg_neg] using shifted_kernel_coset check (-z) ρ_supported

example : shiftBack z ρ (z, false) (z, true) = 0 := by
  simp [shiftBack, ρ, show z + z ≠ 0 by decide]

example : shiftBack z ρ (-z, false) (-z, true) = 1 := by
  simp [shiftBack, ρ]

-- Opposite nonzero syndromes cannot leave a cross-sector contribution
-- at a common raw report, even though the input operator has an
-- off-diagonal reference entry.
example (raw : Fin 1 → W) :
    branch check 1 raw
      (fun a b : W × Bool => if a.1 = z ∧ b.1 = -z then (1 : ℂ) else 0) = 0 := by
  apply branch_cross_cosets_zero check 1 raw (a := z) (b := -z) (by decide)
  intro u v h
  rcases h with hu | hv
  · have hn : u.1 ≠ z := by simpa [check] using hu
    simp [hn]
  · have hn : v.1 ≠ -z := by simpa [check] using hv
    simp [hn]
