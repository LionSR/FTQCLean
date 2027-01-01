/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.BandDecoder.Risk

/-!
# Failure uniform in the distance and the number of spare rounds

Fix the number of report pairs available to each new sign.
Increasing the distance cannot prevent failure of a long enough
word. For a general strategy the word may depend on that strategy.
For the actual band decoder every word has the same risk.
-/

open Finset Matrix ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Merged.Deadline

open Memory.Extraction
open Noise (DataBits basis)

variable {m T : ℕ}

namespace Mixed
namespace Source

open ToggleLaw

variable {A : Type} [Fintype A] (M : Source A) {r k : ℕ}

theorem uniform_gap (w : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ k₀, ∀ k ≥ k₀, ∀ m, 1 - η < 1 - success M.rate m w ^ k := by
  have h := strict M.rate_pos M.below 0 w
  have bound := tendsto_pow_atTop_nhds_zero_of_lt_one (le_trans (by norm_num) h.1) h.2
  obtain ⟨k₀, hk⟩ := Filter.eventually_atTop.1 (bound.eventually (gt_mem_nhds hη))
  refine ⟨k₀, fun k le m => sub_lt_sub_left (lt_of_le_of_lt ?_ (hk k le)) _⟩
  have x := range_contrast M.rate (Fin w) M.rate_pos M.below
  apply pow_le_pow_left₀ (le_trans (by norm_num) (strict M.rate_pos M.below m w).1)
  unfold success
  exact div_le_div_of_nonneg_right (add_le_add_right
    (pow_le_pow_of_le_one x.1 x.2.le (show 0 + 1 ≤ m + 1 by omega)) _) (by norm_num)

theorem oracle_failure (w : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ k₀, ∀ k ≥ k₀, ∀ (m T : ℕ), w ≤ T + 1 →
      ∀ S : Trial.Tree (M.raw (m := m) (T := T)) w k,
        ∃ b, 1 - η < statDist (Trial.play S b) (ideal m b) := by
  obtain ⟨k₀, hk⟩ := M.uniform_gap w hη
  refine ⟨k₀, fun k le m T hw S => ?_⟩
  obtain ⟨b, hb⟩ := M.oracle_bound hw S
  have u := pow_le_pow_left₀ (M.nonnegative hw m) (M.envelope hw m).2 k
  exact ⟨b, ((hk k le m).trans_le (sub_le_sub_left u _)).trans_le hb⟩

theorem band_failure (r : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ k₀, ∀ k ≥ k₀, ∀ (m T : ℕ), r ≤ T → ∀ b : Bits k, 1 - η < M.bandRisk m T r b := by
  obtain ⟨k₀, hk⟩ := M.uniform_gap (r + 1) hη
  exact ⟨k₀, fun k le m _ hr b => (hk k le m).trans_le (M.band_floor hr m b)⟩

end Source
end Mixed

end LatticeSurgery.Seam.Parallel.Merged.Deadline
