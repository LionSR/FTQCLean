/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Recovery.CoherentRecordFiber

/-! Local record fibers and phase-sensitive suffix controls. -/

namespace FTQCLean.AharonovBenOr.CoherentRecordFiberTest

open RecoveryFaultSets

private abbrev cleanObserved : Fin 2 → Fin 2 → ZMod 3 := 0

/-- Only report bank zero is free. The untouched report is copied
from the actual observed tuple, even if the free report is nonzero. -/
example (u : ({0} : Finset (Fin 2)) → Fin 2 → ZMod 3) :
    plugRecord ({0} : Finset (Fin 2)) cleanObserved u 1 = 0 := by
  have hn : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
  simp [plugRecord, hn]

/-- Every word in the corrupted bank is enumerated without changing
other banks. -/
example (u : ({0} : Finset (Fin 2)) → Fin 2 → ZMod 3) :
    plugRecord ({0} : Finset (Fin 2)) cleanObserved u 0 = u ⟨0, by simp⟩ := by
  simp [plugRecord]

open Classical in
/-- A two-bank qutrit record with two entries per bank has nine,
not eighty-one, predecessor words when only one bank is marked. -/
example :
    Fintype.card {tag : Fin 2 → Fin 2 → ZMod 3 //
      RawAgreeOutside ({0} : Finset (Fin 2)) cleanObserved tag} = 9 := by
  classical
  simpa using rawFiber_card ({0} : Finset (Fin 2)) cleanObserved

private instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private noncomputable def fourierZero (t : ZMod 3) : ℂ :=
  QuditClifford.fourierMatrix (p := 3) (0 : Fin 2) 0 (Pi.single (0 : Fin 2) t)

private theorem fourierZero_eq (t : ZMod 3) :
    fourierZero t = ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ := by
  have hon (i : Fin 2) (hi : i ≠ 0) :
      (0 : Fin 2 → ZMod 3) i = (Pi.single (0 : Fin 2) t : Fin 2 → ZMod 3) i := by
    rw [Pi.single_eq_of_ne hi]
    rfl
  rw [fourierZero, QuditClifford.fourierMatrix_apply, ite_eq_left hon]
  simp

/-- The two equal non-raw kets with amplitudes +1 and -1 cancel
at the zero Fourier outcome. The common input normalization would
only multiply this amplitude by a nonzero constant. -/
example : fourierZero 0 - fourierZero 1 = 0 := by
  simp [fourierZero_eq]

/-- The artificially dephased input puts weight 1/3 at this same
outcome. The divisor two is the original ket's squared normalization. -/
example : (Complex.normSq (fourierZero 0) + Complex.normSq (fourierZero 1)) / 2 = 1 / 3 := by
  simp only [fourierZero_eq, Complex.normSq_inv, Complex.normSq_ofReal,
    Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

end FTQCLean.AharonovBenOr.CoherentRecordFiberTest
