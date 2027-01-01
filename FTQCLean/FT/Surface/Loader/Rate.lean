/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Loader.Odds
import FTQCLean.FT.Surface.Trellis.RowContrast.RateLimit

/-!
# A lower bound uniform in the entire schedule

For each fixed positive rate up to one half, a single positive
coefficient works for every width and distance. It does not
require reliability of any subsequent readout.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader

open SurfaceComputation.Window FrameDem

open ToggleLaw

variable {m b : ℕ} {p : ℝ}

open Filter
open scoped Topology

noncomputable def share (p : ℝ) (m : ℕ) := (1 - (1 - p) ^ (m + 1)) ^ (m + 1)

theorem share_pos (hp : 0 < p) (hu : p ≤ 1) (m : ℕ) : 0 < share p m := by
  exact pow_pos (sub_pos.mpr (pow_lt_one₀ (sub_nonneg.mpr hu)
    (sub_lt_self 1 hp) (Nat.succ_ne_zero _))) _

theorem limit (hp : 0 < p) (hu : p ≤ 1) :
    Tendsto (share p) atTop (𝓝 1) := by
  have t := (tendsto_self_mul_const_pow_of_lt_one
    (sub_nonneg.mpr hu) (sub_lt_self 1 hp)).comp (tendsto_add_atTop_nat 1)
  have u := (tendsto_const_nhds (x := (1 : ℝ))).sub t
  rw [sub_zero] at u
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le u tendsto_const_nhds ?_ ?_
  · intro m
    have z := pow_le_one₀ (sub_nonneg.mpr hu) (sub_lt_self 1 hp).le (n := m + 1)
    have h := ToggleLaw.defect (sub_nonneg.mpr z) (m + 1)
    rw [sub_sub_cancel] at h
    simp only [Function.comp_apply,share]
    linarith only [h]
  intro m
  exact pow_le_one₀ (sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hu) (sub_lt_self 1 hp).le))
    (sub_le_self _ (pow_nonneg (sub_nonneg.mpr hu) _))

theorem coefficient (hp : 0 < p) (hu : p ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ m b, c * p ^ (2 * (b + 2)) ≤ loss p m b := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((limit hp hu).eventually
    (lt_mem_nhds (show (1 : ℝ) / 2 < 1 by norm_num)))
  let c := min (1 / 2 : ℝ) (p ^ N)
  have a : c ≤ 1 / 2 := min_le_left _ _
  have one : c ≤ 1 := a.trans (by norm_num)
  refine ⟨c, by unfold c; positivity, one, fun m b => ?_⟩
  rcases le_or_gt (2 * (b + 2)) (m + 1) with wide|narrow
  · rw [large p wide,Row.crossing]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hp.le _)
    have small : c ≤ share p m := by
      by_cases h : N ≤ m
      · exact a.trans (hN m h).le
      have t : p ≤ 1 - (1 - p) ^ (m + 1) := by
        have v := pow_le_pow_of_le_one (sub_nonneg.mpr hu) (sub_lt_self 1 hp).le
          (show 1 ≤ m + 1 by omega)
        rw [pow_one] at v
        linarith
      refine (min_le_right _ _).trans ?_
      exact (pow_le_pow_of_le_one hp.le hu (show m + 1 ≤ N by omega)).trans
        (pow_le_pow_left₀ hp.le t _)
    exact small.trans (pow_le_pow_of_le_one (sub_nonneg.mpr
      (pow_le_one₀ (sub_nonneg.mpr hu) (sub_lt_self 1 hp).le))
      (sub_le_self _ (pow_nonneg (sub_nonneg.mpr hu) _)) (Nat.sub_le _ _))
  rw [small p narrow]
  exact (mul_le_of_le_one_left (pow_nonneg hp.le _) one).trans
    (pow_le_pow_of_le_one hp.le hu narrow.le)

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader
