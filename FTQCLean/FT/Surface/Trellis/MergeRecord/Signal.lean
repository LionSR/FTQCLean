/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.MergeRecord.PhysicalTape

/-!
# What a positive-weight branch says about the hidden bit

The underlying measurement seed must have the true input parity.
This follows from the single-branch effect and the encoded input
identity. It holds on the physical circuit with both fault types,
before summing over any private outcomes.
-/

open Finset Matrix ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Merged.Deadline

open Memory.Extraction
open Noise (DataBits basis Rows)

variable {m T : ℕ}

namespace Short

open scoped ComplexOrder in
theorem forced (s : Rows m) (v : DataBits m) (b : F2) (h : b ≠ Time.bit s) :
    Time.state s v *ᵥ basis m b 0 = 0 := by
  have e : Noise.ideal s *ᵥ basis m b 0 = 0 := by
    rw [← Matrix.conjTranspose_mul_self_mulVec_eq_zero, Noise.ideal, branch_effect,
      Noise.ideal_record, Matrix.smul_mulVec]
    change _ • (Split.parityProj m (Time.bit s) *ᵥ basis m b 0) = 0
    rw [(encoded m b).2.2, ite_eq_right h, smul_zero]
  rw [Time.state, ← Time.shift_ideal, ← Matrix.mulVec_mulVec, e, Matrix.mulVec_zero]

theorem signal {f : Ledger m T} {b : F2} {o : Reports m T} (h : born f b o ≠ 0) :
    ∃ s : Rows m, stream o = Time.tape (errors f) s ∧ b = Time.bit s := by
  obtain ⟨a, e⟩ := every f o (Fin.last T)
  obtain ⟨c, _, r⟩ := Time.throughZ_apply (errors f) (phaseErrors f)
    (stream o) (second o) (Fin.last T)
  have hb := (encoded m b).1
  rw [born, channel, e, Matrix.smul_mulVec, r _ hb,
    Time.through_apply (errors f) (stream o) _ hb] at h
  split at h
  · rename_i ok
    refine ⟨Time.seed (errors f) (stream o), funext fun i => ok i (Fin.le_last _), ?_⟩
    by_contra ne
    rw [forced _ _ _ ne] at h
    simp [mass] at h
  simp [mass] at h

end Short

end LatticeSurgery.Seam.Parallel.Merged.Deadline
