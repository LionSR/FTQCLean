/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.MergeRecord.Flip

/-!
# Likelihood comparison on every raw measurement record

All gate marks belong to a single independent draw made before
the instrument runs. The comparison is on full physical output
records, before applying any classical decision rule.
-/

open Finset Matrix ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Merged.Deadline

open Memory.Extraction
open Noise (DataBits basis)

variable {m T : ℕ}

open ToggleLaw

theorem born_prob (f : Ledger m T) (b : F2) : IsProbDist (born f b) := by
  refine ⟨fun o => mass_nonneg _, ?_⟩
  have h := complete f
  unfold Kraus.IsTP at h
  apply Complex.ofReal_injective
  simp only [born, Complex.ofReal_sum, mass_complex, Matrix.star_mulVec,
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, ← dotProduct_sum, ← Matrix.sum_mulVec,
    h, Matrix.one_mulVec, Persistent.basis_mass, Complex.ofReal_one]

noncomputable def raw (p : ℝ) (b : F2) (o : Reports m T) :=
  ∑ S : Support m T, faultWeight (fun _ => p) S * born (ledger S) b o

variable {p : ℝ} {w : ℕ}

theorem raw_prob (hp : 0 < p) (hu : p ≤ 1 / 2) (b : F2) :
    IsProbDist (raw (m := m) (T := T) p b) := by
  constructor
  · intro o
    exact sum_nonneg fun S _ => mul_nonneg
      (faultWeight_nonneg (fun _ => hp.le) (fun _ => by linarith) S) (mass_nonneg _)
  unfold raw
  rw [sum_comm]
  simp_rw [← mul_sum, fun f => (born_prob f b).sum_eq_one, mul_one]
  exact sum_faultWeight _

variable (j₀ : Fin (m + 1))

theorem comparison (hp : 0 < p) (hu : p ≤ 1 / 2) (hw : w ≤ T + 1) (o : Reports m T) :
    probOdds p ^ w * raw p 0 o ≤ raw p 1 (twin j₀ T w o) := by
  unfold raw
  conv_rhs => rw [← (ToggleLaw.change (sites j₀ hw)).sum_comp]
  rw [mul_sum]
  refine sum_le_sum fun S _ => ?_
  rw [← mul_assoc, same j₀ (pair j₀ hw S)]
  have h := ratio (sites j₀ hw) S hp hu
  rw [count] at h
  exact mul_le_mul_of_nonneg_right h (mass_nonneg _)

theorem reverse (hp : 0 < p) (hu : p ≤ 1 / 2) (hw : w ≤ T + 1) (o : Reports m T) :
    probOdds p ^ w * raw p 1 (twin j₀ T w o) ≤ raw p 0 o := by
  unfold raw
  rw [← (ToggleLaw.change (sites j₀ hw)).sum_comp
    (fun S => faultWeight (fun _ => p) S * born (ledger S) 1 (twin j₀ T w o)), mul_sum]
  refine sum_le_sum fun S _ => ?_
  rw [← mul_assoc, same j₀ (pair j₀ hw S)]
  have h := ratio (sites j₀ hw) ((ToggleLaw.change (sites j₀ hw)) S) hp hu
  rw [count, show (ToggleLaw.change (sites j₀ hw)) ((ToggleLaw.change (sites j₀ hw)) S) = S from
    (ToggleLaw.change (sites j₀ hw)).symm_apply_apply _] at h
  exact mul_le_mul_of_nonneg_right h (mass_nonneg _)

end LatticeSurgery.Seam.Parallel.Merged.Deadline
