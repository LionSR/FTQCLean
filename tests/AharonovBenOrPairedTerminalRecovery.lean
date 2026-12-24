/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Paired.RecoveryBoundary

/-!
# Regression tests for terminal records and two-block phase conventions
-/

open Matrix Finset
open scoped Matrix BigOperators

namespace FTQCLean.AharonovBenOr

open TwoBlockSumBoundary

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private def phaseExample : QuditPauli 5 (Wire (Fin 2)) :=
  ⟨wireWords ![1, 0] ![3, 0], wireWords ![2, 0] ![4, 0], 2⟩

example : phaseExample.phase = 2 ∧ phaseExample.x (some (), 0) = 3 ∧
    phaseExample.z (none, 0) = 2 := by decide +kernel

example : phaseExample.support ⊆ region ({0} : Finset (Fin 2)) := by decide +kernel

example (ψ : Unit × WordPair (Fin 2) 5 → ℂ) :
    onPair (QuditPauli.toMatrix phaseExample) ψ =
      QuditPauli.phaseChar 5 2 •
        onPair (QuditPauli.toMatrix (pairWeyl ![1, 0] ![2, 0] ![3, 0] ![4, 0])) ψ := by
  rw [splitPauli]
  congr 3

private def plusBank (ψ : Unit × WordPair (Fin 2) 5 → ℂ) :
    (Unit × Bool) × WordPair (Fin 2) 5 → ℂ :=
  fun y => ψ (y.1.1, y.2)

private def signedBank (ψ : Unit × WordPair (Fin 2) 5 → ℂ) :
    (Unit × Bool) × WordPair (Fin 2) 5 → ℂ :=
  fun y => ψ (y.1.1, y.2) * (if y.1.2 then -1 else 1)

-- Identical old-record probabilities, but the two retained bank
-- kets are orthogonal. Treating the signs as probabilities is invalid.
example (ψ φ : Unit × WordPair (Fin 2) 5 → ℂ) (u v : WordPair (Fin 2) 5) :
    (∑ s : Bool, plusBank ψ (((), s), u) * star (signedBank φ (((), s), v))) = 0 := by
  rw [retainedFactor_trace ψ φ _ _ (fun _ => 1) (fun s => if s then -1 else 1)
    (fun _ _ _ => (mul_one _).symm) (fun _ _ _ => rfl)]
  simp

end FTQCLean.AharonovBenOr
