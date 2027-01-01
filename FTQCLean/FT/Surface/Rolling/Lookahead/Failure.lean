/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Rolling.Lookahead.Repeat

/-!
# No uniform threshold for this fixed-width preparation policy

The result quantifies over distances even if chosen separately
for every call, and over any smaller per-call lookahead. The
marks are fixed by each schedule before the independent draw.
This is a statement about these preparations, with no restriction
on the time available to the classical minimizer.
-/

open Finset Matrix SurfaceComputation
open SurfaceGrowth

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Row

open SurfaceComputation.Window FrameDem

open Filter
open scoped Topology

variable {k B : ℕ} {p c : ℝ}

noncomputable def floorMass (p c : ℝ) (B : ℕ) := c * p ^ (2 * (B + 2))

theorem floor_range (hp : 0 < p) (hu : p ≤ 1) (hc : Obstruction p c) (B : ℕ) :
    0 < floorMass p c B ∧ floorMass p c B ≤ 1 :=
  ⟨mul_pos hc.1 (pow_pos hp _),
    (mul_le_of_le_one_left (pow_nonneg hp.le _) hc.2.1).trans (pow_le_one₀ hp.le hu)⟩

theorem multiple (hp : 0 < p) (hu : p ≤ 1) (hc : Obstruction p c)
    (m b : Fin k → ℕ) (h : ∀ i, b i ≤ B) :
    1 - (1 - floorMass p c B) ^ k ≤ statDist (trials m b p) (ideal m) := by
  rw [whole_word m b hp.le hu]
  refine sub_le_sub_left ?_ _
  rw [show (1 - floorMass p c B) ^ k = ∏ _ : Fin k, (1 - floorMass p c B) by simp]
  refine prod_le_prod₀ (fun i _ => (law_prob hp.le hu (m i) (b i)).nonneg 0) ?_
  intro i _
  have f := law_prob hp.le hu (m i) (b i)
  have e := hc.2.2 (m i) (b i)
  rw [bit_tv f] at e
  have t : law (m i) (b i) p 0 + law (m i) (b i) p 1 = 1 :=
    (Fin.sum_univ_two _).symm.trans f.sum_eq_one
  have le : floorMass p c B ≤ c * p ^ (2 * (b i + 2)) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp.le hu
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right (h i) _))) hc.1.le
  linarith only [le,e,t]

theorem fixed_failure (hp : 0 < p) (hu : p ≤ rate) (B : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ k₀, ∀ k ≥ k₀, ∀ m b : Fin k → ℕ, (∀ i, b i ≤ B) →
      IsProbDist (trials m b p) ∧ 1 - η < statDist (trials m b p) (ideal m) := by
  obtain ⟨a,h⟩ := small hp.le hu
  obtain ⟨c,hc⟩ := all_distances hp a h
  have u : p ≤ 1 := by linarith
  obtain ⟨l,r⟩ := floor_range hp u hc B
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr r) (sub_lt_self 1 l)
  obtain ⟨k₀,hk⟩ := eventually_atTop.1 (t.eventually (gt_mem_nhds hη))
  exact ⟨k₀, fun k ge m b hb => ⟨normalized m b hp.le u,
    (sub_lt_sub_left (hk k ge) 1).trans_le (multiple hp u hc m b hb)⟩⟩

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Row
