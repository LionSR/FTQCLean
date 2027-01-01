/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Rolling.Lookahead.Comparison

/-!
# Separation under a common fixed-rate physical noise model

Each measured raw word and private preparation tape is kept
at its actual probability. The streaming solver may revise the
frame using its persistent cost table. The rolling decoder
cannot revisit the emitted part of its correction.
-/

open Finset Matrix SurfaceComputation
open SurfaceGrowth

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Joint

open SurfaceComputation.Window FrameDem

open SurfaceUniversal ToggleLaw

open Filter
open scoped Topology

variable {p : ℝ}

theorem online_limit (hp : 0 ≤ p) (h : p ≤ threshold) (b : ℕ → ℕ) :
    Tendsto (fun m => statDist (law m (b m) p) (Read.ideal m)) atTop (𝓝 0) := by
  have r := (Row.small Row.rate_pos.le le_rfl).2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (Read.decay Row.rate_pos.le r)
    (fun _ => statDist_nonneg _ _) (fun m => upper hp h m (b m))

theorem separation (hp : 0 < p) (h : p ≤ threshold) (b : ℕ) {η : ℝ}
    (hη : η < p ^ (2 * (b + 2))) :
    ∀ᶠ m in atTop, η < Odds.chance p (Split (m := m) b) := by
  obtain ⟨a,r⟩ := Row.small hp.le (h.trans below)
  have u : p ≤ 1 := by linarith
  have d := Read.decay Row.rate_pos.le (Row.small Row.rate_pos.le le_rfl).2
  have z := ((Row.fraction_limit hp u r).const_mul (p ^ (2 * (b + 2)))).sub d
  rw [mul_one, sub_zero] at z
  filter_upwards [z.eventually (lt_mem_nhds hη), eventually_ge_atTop (2 * (b + 2))]
    with m hm hi
  have wide : 2 * (b + 2) ≤ m + 1 := by omega
  exact lt_of_lt_of_le hm ((sub_le_sub (Row.fraction_le hp.le u m b) le_rfl).trans
    (same_support hp.le h wide))

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Joint
