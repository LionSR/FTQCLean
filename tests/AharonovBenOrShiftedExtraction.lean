/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.PhaseExtractionFaults

/-! Regressions for coherent shifted-bank extraction. -/

namespace FTQCLean.AharonovBenOr.ShiftedExtractionTest

open ShiftedExtraction
open scoped BigOperators

private def identityCheck : ℤ →+ ℤ := AddMonoidHom.id ℤ

/-- Distinct incoming syndromes can give the same nonzero report after
different bank shifts. A clean-syndrome dephasing rule would erase this. -/
example :
    amp identityCheck 1 (fun _ : Unit => 1) (fun _ => 1) 0 *
      star (amp identityCheck 1 (fun _ : Unit => 1) (fun _ => 0) 1) = 1 := by
  classical
  norm_num [amp, identityCheck, CleanRawSyndromeInstrument.target]

/-- With the same bank shifts, this cross contribution does vanish. -/
example :
    amp identityCheck 1 (fun _ : Unit => 1) (fun _ => 1) 0 *
      star (amp identityCheck 1 (fun _ : Unit => 1) (fun _ => 1) 1) = 0 := by
  apply shifted_cross_zero identityCheck 1 1 _ _ _ (j := ())
  norm_num [identityCheck]

private noncomputable def phase (x : ℤ) : ℂ := (-1 : ℂ) ^ x

private theorem phase_add (x y : ℤ) : phase (x + y) = phase x * phase y := by
  exact zpow_add₀ (by norm_num) x y

/-- A raw-word phase alone would give +1 here, while the actual ket
factor is -1. The check is constant, so the two data labels are in the
same syndrome. -/
example :
    (∏ _j : Unit, phase ((0 : ℤ) - 1) *
      CleanRawSyndromeInstrument.target (0 : ℤ →+ ℤ) 1 (0 - 1 - 0)) = -1 := by
  classical
  have h := factored_product (0 : ℤ →+ ℤ) 1 (fun _ : Unit => 0) (fun _ => 0)
    (fun _ => phase) (fun _ => phase_add) 1
  norm_num [amp, phase, CleanRawSyndromeInstrument.target] at h ⊢

/-- Two occurrences on the same physical coordinate need not consume
two coordinates from the decoder's shared budget. -/
example :
    hammingNorm ((Pi.single (0 : Fin 2) (1 : ZMod 3) : Fin 2 → ZMod 3) +
      (Pi.single (0 : Fin 2) (1 : ZMod 3) : Fin 2 → ZMod 3)) ≤ 1 := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h (i : Fin 2) (hi : i ∉ ({0} : Finset (Fin 2))) :
      (Pi.single (0 : Fin 2) (1 : ZMod 3) : Fin 2 → ZMod 3) i = 0 := by
    exact Pi.single_eq_of_ne (by simpa using hi) _
  simpa using shared_radius ({0} : Finset (Fin 2)) _ _ h h

end FTQCLean.AharonovBenOr.ShiftedExtractionTest
