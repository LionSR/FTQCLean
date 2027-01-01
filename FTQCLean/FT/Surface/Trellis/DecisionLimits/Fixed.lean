/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.DecisionLimits.Privileged
import FTQCLean.FT.Surface.Trellis.RowContrast.Necessary

/-!
# Fixed deadline, arbitrary horizon and arbitrary postdecision memory

The complete prefix gap contracts independently along each seam
row. Optimizing over all legal extensions still gives the fair
guessing limit. The estimate is uniform in the later duration.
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

variable {A : Type} [Fintype A] (M : Source A) {w : ℕ} (hw : w ≤ T + 1)

open Filter
open scoped Topology

theorem envelope (m : ℕ) : 1 / 2 ≤ M.chance hw m ∧ M.chance hw m ≤ success M.rate m w := by
  unfold chance advantage success
  constructor
  · linarith only [statDist_nonneg (M.observed (m := m) hw 0) (M.observed hw 1)]
  linarith only [M.prefix_distance (m := m) hw]

include hw in
theorem bounds (m k : ℕ) : 1 - success M.rate m w ^ k ≤ M.informed m T w k ∧
    M.informed m T w k ≤ 1 - (1 / 2) ^ k := by
  rw [M.sharp hw]
  obtain ⟨a, b⟩ := M.envelope hw m
  exact ⟨sub_le_sub_left (pow_le_pow_left₀ (M.nonnegative hw m) b k) _,
    sub_le_sub_left (pow_le_pow_left₀ (by norm_num) a k) _⟩

theorem general_limit (k : ℕ) (width horizon : ℕ → ℕ)
    (enough : ∀ᶠ m in atTop, width m ≤ horizon m + 1)
    (gap : Tendsto (fun m => contrast M.rate (Fin (width m)) ^ (m + 1)) atTop (𝓝 0)) :
    Tendsto (fun m => M.informed m (horizon m) (width m) k) atTop (𝓝 (1 - (1 / 2) ^ k)) := by
  have lim : Tendsto (fun m => success M.rate m (width m)) atTop (𝓝 (1 / 2)) := by
    simpa only [success, add_zero] using
      ((tendsto_const_nhds (x := (1 : ℝ))).add gap).div_const 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds.sub (lim.pow k)) tendsto_const_nhds ?_ ?_
  · exact enough.mono fun m h => (M.bounds h m k).1
  exact enough.mono fun m h => (M.bounds h m k).2

theorem minimax_limit (w k : ℕ) (horizon : ℕ → ℕ)
    (enough : ∀ᶠ m in atTop, w ≤ horizon m + 1) :
    Tendsto (fun m => M.informed m (horizon m) w k) atTop (𝓝 (1 - (1 / 2) ^ k)) := by
  have h := range_contrast M.rate (Fin w) M.rate_pos M.below
  exact M.general_limit k (fun _ => w) horizon enough
    ((tendsto_pow_atTop_nhds_zero_of_lt_one h.1 h.2).comp (tendsto_add_atTop_nat 1))

include hw in
theorem required {k : ℕ} {ε : ℝ} (hu : M.rate ≤ 1 / 2) (hk : 1 ≤ k)
    (he : ε ≤ 1 / 4) (S : Trial.Tree (M.raw (m := m) (T := T)) w k)
    (h : ∀ b, statDist (Trial.play S b) (ideal m b) ≤ ε) :
    (k : ℝ) * (m + 1) * M.rate * coefficient M.rate ^ w ≤ 8 * ε * (w + 1 : ℝ) := by
  obtain ⟨b, e⟩ := M.oracle_bound hw S
  have z := pow_le_pow_left₀ (M.nonnegative hw m) (M.envelope hw m).2 k
  have u := (sub_le_sub_left z 1).trans (e.trans (h b))
  simpa only [Nat.cast_add, Nat.cast_one] using needed M.rate_pos hu hk he u

end Source
end Mixed

end LatticeSurgery.Seam.Parallel.Merged.Deadline
