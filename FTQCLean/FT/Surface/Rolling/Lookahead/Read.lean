/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Rolling.Lookahead.Support
import FTQCLean.FT.Surface.Live.Bell.LastPulse

/-!
# The compiler's destructive word measurement

Use its unnormalized replacement matrix, its physical bit flips
and its minimum-weight decoder. The isolated experiment traces
out the replacement, whose state can be any unit vector.
No word with positive Born mass is discarded.
-/

open Finset Matrix SurfaceComputation
open SurfaceGrowth PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Read

open SurfaceComputation.Window FrameDem

variable {m : ℕ} (e : PatchWord m) (ψ : PatchWord m → ℂ)

noncomputable def measure (a : F2) :=
  ∑ y : PatchWord m, if Readout.decoded (y + e) = a then Complex.normSq (ψ y) else 0

theorem instrument (out : PatchWord m → ℂ) (unit : mass out = 1) (a : F2) :
    (∑ z : PatchWord m, if Readout.decoded z = a then
      mass ((Readout.replace out z * Pauli.toMatrix (Pauli.ofX e)) *ᵥ ψ) else 0) =
      measure e ψ a := by
  rw [← Equiv.sum_comp (Equiv.addRight e)]
  refine sum_congr rfl fun y _ => ?_
  change (if Readout.decoded (y + e) = a then
    mass ((Readout.replace out (y + e) * Pauli.toMatrix (Pauli.ofX e)) *ᵥ ψ) else 0) = _
  rw [← Matrix.mulVec_mulVec, Readout.replace, vecMulVec_single_mulVec,
    Pauli.toMatrix_ofX_mulVec_apply, add_assoc, F2.vec_add_self, add_zero, mass_smul, unit, mul_one]

theorem nonneg (a : F2) : 0 ≤ measure e ψ a := by
  unfold measure
  refine sum_nonneg fun _ _ => ?_
  split
  · exact Complex.normSq_nonneg _
  exact le_rfl

theorem total : ∑ a, measure e ψ a = mass ψ := by
  unfold measure
  rw [sum_comm]
  simp [mass]

theorem sure {b : F2} (support : Class b ψ) (good : ¬ Readout.Fails e) (a : F2) :
    measure e ψ a = if b = a then mass ψ else 0 := by
  unfold measure mass
  rw [show (0 : ℝ) = ∑ _ : PatchWord m, (0 : ℝ) by simp, ← sum_ite_irrel]
  refine sum_congr rfl fun y _ => ?_
  by_cases h : ψ y = 0
  · simp [h]
  obtain ⟨hy,hb⟩ := support y h
  rw [Readout.decoded_eq good hy, hb, sum_const_zero]

noncomputable def ideal (m : ℕ) := measure 0 (Target.ket m .zero)

theorem ideal_eq (m : ℕ) (a : F2) : ideal m a = if 0 = a then 1 else 0 := by
  rw [ideal, sure _ _ target_zero (Bell.read_small 0 (by simp)), Target.norm]

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Read
