/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Rolling.Lookahead.Tiny
import FTQCLean.FT.Surface.Rolling.Lookahead.Limit

/-!
# No distance evades the fixed-buffer lower bound

For every sufficiently small positive physical rate there is
a positive common coefficient. The quantified lower bound
covers every distance and every lookahead, including cases
where the selected interior is empty.
-/

open Finset Matrix SurfaceComputation
open SurfaceGrowth

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Row

open SurfaceComputation.Window FrameDem

open Filter
open scoped Topology

variable {m b : ℕ} {p : ℝ}

def Obstruction (p c : ℝ) : Prop :=
  0 < c ∧ c ≤ 1 ∧ ∀ m b, c * p ^ (2 * (b + 2)) ≤ statDist (law m b p) (Read.ideal m)

theorem all_distances (hp : 0 < p) (hu : p ≤ 1 / 2)
    (hr : 2 * Real.exp 1 * 6 * Real.sqrt p < 1) : ∃ c, Obstruction p c := by
  have u : p ≤ 1 := by linarith
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((fraction_limit hp u hr).eventually (lt_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1)))
  let c := min (1 / 2 : ℝ) (p ^ N)
  have a : c ≤ 1 / 2 := min_le_left _ _
  have h : c ≤ 1 := by linarith
  refine ⟨c,by unfold c; positivity,h,fun m b => ?_⟩
  have z := power_floor hp hu m b
  by_cases big : N ≤ m
  · by_cases wide : 2 * (b + 2) ≤ m + 1
    · have hc : c ≤ fraction m p := a.trans (le_of_lt (hN m big))
      rw [mul_comm c]
      exact (mul_le_mul_of_nonneg_left hc (pow_nonneg hp.le _)).trans (uniform hp.le u wide)
    exact (mul_le_of_le_one_left (pow_nonneg hp.le _) h).trans
      ((pow_le_pow_of_le_one hp.le u (by omega : m + 1 ≤ 2 * (b + 2))).trans z)
  have hd : c ≤ p ^ (m + 1) :=
    (min_le_right _ _).trans (pow_le_pow_of_le_one hp.le u (by omega : m + 1 ≤ N))
  exact (mul_le_of_le_one_right (by unfold c; positivity) (pow_le_one₀ hp.le u)).trans
    (hd.trans z)

noncomputable def rate : ℝ := (1 / (24 * Real.exp 1)) ^ 2

theorem rate_pos : 0 < rate := by unfold rate; positivity

theorem small (hp : 0 ≤ p) (h : p ≤ rate) :
    p ≤ 1 / 2 ∧ 2 * Real.exp 1 * 6 * Real.sqrt p < 1 := by
  have q : 1 ≤ Real.exp 1 := Real.one_le_exp_iff.mpr zero_le_one
  have e : Real.sqrt p ≤ 1 / (24 * Real.exp 1) :=
    (Real.sqrt_le_iff).mpr ⟨by positivity,h⟩
  have r := (le_div_iff₀ (by positivity : 0 < 24 * Real.exp 1)).mp e
  constructor
  · have t : Real.sqrt p ≤ 1 / 24 := by
      nlinarith [mul_nonneg (Real.sqrt_nonneg p) (sub_nonneg.mpr q)]
    nlinarith [Real.sq_sqrt hp, Real.sqrt_nonneg p]
  nlinarith

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Row
