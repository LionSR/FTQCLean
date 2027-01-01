/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Rolling.Lookahead.Law
import FTQCLean.FT.Surface.Trellis.RowContrast.RateLimit

/-!
# Uniformity in the buffer size

The loss factor is independent of the lookahead. It tends to one
at every fixed sufficiently small positive physical rate.
The lower bound concerns the true output distribution.
-/

open Finset Matrix SurfaceComputation
open SurfaceGrowth

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Row

open SurfaceComputation.Window FrameDem

open Filter
open scoped Topology

variable {m b : ℕ} {p : ℝ}

noncomputable def fraction (m : ℕ) (p : ℝ) :=
  (1 - (1 - p) ^ (m + 1)) ^ (m + 1) * Read.reliability m p

theorem fraction_le (hp : 0 ≤ p) (hu : p ≤ 1) (m b : ℕ) :
    p ^ (2 * (b + 2)) * fraction m p ≤
      crossing p b (m + 1) (stages m b) * Read.reliability m p := by
  rw [fraction, crossing, ← mul_assoc, mul_comm (p ^ _)]
  apply mul_le_mul_of_nonneg_right _ (Read.reliable m hp hu)
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hp _)
  exact pow_le_pow_of_le_one
    (sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hu) (by linarith)))
    (sub_le_self _ (pow_nonneg (sub_nonneg.mpr hu) _)) (Nat.sub_le _ _)

theorem uniform (hp : 0 ≤ p) (hu : p ≤ 1) (wide : 2 * (b + 2) ≤ m + 1) :
    p ^ (2 * (b + 2)) * fraction m p ≤ statDist (law m b p) (Read.ideal m) :=
  (fraction_le hp hu m b).trans (lower hp hu wide)

theorem fraction_limit (hp : 0 < p) (hu : p ≤ 1)
    (hr : 2 * Real.exp 1 * 6 * Real.sqrt p < 1) :
    Tendsto (fun m => fraction m p) atTop (𝓝 1) := by
  have t := (tendsto_self_mul_const_pow_of_lt_one
    (sub_nonneg.mpr hu) (sub_lt_self 1 hp)).comp (tendsto_add_atTop_nat 1)
  have u := (tendsto_const_nhds (x := (1 : ℝ))).sub t
  rw [sub_zero] at u
  have q : Tendsto (fun m : ℕ => (1 - (1 - p) ^ (m + 1)) ^ (m + 1)) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le u tendsto_const_nhds ?_ ?_
    · intro m
      have z := pow_le_one₀ (sub_nonneg.mpr hu) (sub_lt_self 1 hp).le (n := m + 1)
      have h := ToggleLaw.defect (sub_nonneg.mpr z) (m + 1)
      rw [sub_sub_cancel] at h
      simp only [Function.comp_apply]
      linarith only [h]
    intro m
    exact pow_le_one₀ (sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hu) (sub_lt_self 1 hp).le))
      (sub_le_self _ (pow_nonneg (sub_nonneg.mpr hu) _))
  simpa only [fraction, one_mul] using q.mul (Read.reliability_limit hp.le hu hr)

theorem fixed_floor (hp : 0 < p) (hu : p ≤ 1)
    (hr : 2 * Real.exp 1 * 6 * Real.sqrt p < 1) (b : ℕ)
    {η : ℝ} (hη : η < p ^ (2 * (b + 2))) :
    ∀ᶠ m in atTop, η < statDist (law m b p) (Read.ideal m) := by
  have h := (fraction_limit hp hu hr).const_mul (p ^ (2 * (b + 2)))
  rw [mul_one] at h
  filter_upwards [eventually_ge_atTop (2 * (b + 2)), h.eventually (lt_mem_nhds hη)]
    with m hm h
  exact lt_of_lt_of_le h (uniform hp.le hu (by omega))

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Row
