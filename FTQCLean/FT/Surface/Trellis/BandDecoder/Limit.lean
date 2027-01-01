/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.BandDecoder.Failure

/-!
# The crossover for the implemented band decoder

The first slice fixes the bit. Its law approaches a fair coin at
fixed lookahead. The same band decoder at logarithmic lookahead
recovers a sublinear number of fresh signs with vanishing word
error. Neither direction depends on the amount of later data.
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

open Filter
open scoped Topology

theorem band_limit (r : ℕ) (horizon : ℕ → ℕ)
    (ht : ∀ᶠ m in atTop, r ≤ horizon m) (b : ℕ → Bits k) :
    Tendsto (fun m => M.bandRisk m (horizon m) r (b m)) atTop (𝓝 (1 - (1 / 2) ^ k)) := by
  have c := range_contrast M.rate (Fin (r + 1)) M.rate_pos M.below
  have e := (tendsto_pow_atTop_nhds_zero_of_lt_one c.1 c.2).comp (tendsto_add_atTop_nat 1)
  have a : Tendsto (fun m => M.accuracy m (horizon m) r) atTop (𝓝 (1 / 2)) := by
    have lo := ((tendsto_const_nhds (x := (1 : ℝ))).sub e).div_const 2
    have hi := ((tendsto_const_nhds (x := (1 : ℝ))).add e).div_const 2
    rw [sub_zero] at lo
    rw [add_zero] at hi
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
      (ht.mono fun m h => ?_) (ht.mono fun m h => ?_)
    · simp only [Function.comp_apply]
      linarith only [(abs_le.mp (M.band_bias h m)).1]
    simp only [Function.comp_apply]
    linarith only [(abs_le.mp (M.band_bias h m)).2]
  simp_rw [band_tv]
  exact tendsto_const_nhds.sub (a.pow k)

theorem band_logarithmic (hp : M.p ≤ Short.rate) (count horizon : ℕ → ℕ)
    (ht : ∀ᶠ m in atTop, Short.width m ≤ horizon m + 1)
    (hk : Tendsto (fun m => (count m : ℝ) / (m + 1)) atTop (𝓝 0))
    (b : (m : ℕ) → Bits (count m)) :
    Tendsto (fun m => M.bandRisk m (horizon m) (Short.width m - 1) (b m)) atTop (𝓝 0) := by
  have u := hk.const_mul 24
  rw [mul_zero] at u
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds u
    (Eventually.of_forall fun _ => statDist_nonneg _ _) ?_
  refine ((eventually_ge_atTop 31).and ht).mono fun m h => ?_
  have a := M.band_cost (show Short.width m - 1 ≤ horizon m by omega) hp m (b m)
  exact (a.trans (mul_le_mul_of_nonneg_left (Short.error (by omega))
    (Nat.cast_nonneg _))).trans_eq (by ring)

end Source
end Mixed

end LatticeSurgery.Seam.Parallel.Merged.Deadline
