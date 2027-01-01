/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.BandDecoder.Tradeoff

/-!
# Vanishing minimax risk at the constructive deadline

The same fixed physical noise source is used for all distances.
The bound applies uniformly in the horizon after the deadline.
The number of independent trials may also grow sublinearly.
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

variable {A : Type} [Fintype A] (M : Source A)

open Filter
open scoped Topology

theorem shrinking (hp : M.p ≤ Short.rate) (hm : 32 ≤ m + 1)
    (ht : Short.width m ≤ T + 1) (k : ℕ) :
    0 ≤ M.informed m T (Short.width m) k ∧
      M.informed m T (Short.width m) k ≤ 24 * ((k : ℝ) / (m + 1)) := by
  constructor
  · have e := strict M.rate_pos M.below m (Short.width m)
    refine le_trans (sub_nonneg.mpr (pow_le_one₀ ?_ e.2.le)) (M.bounds ht m k).1
    exact le_trans (by norm_num) e.1
  have u := (M.upper (m := m) (show Short.width m - 1 ≤ T by omega) hp k).trans
    (mul_le_mul_of_nonneg_left (Short.error hm) (Nat.cast_nonneg (α := ℝ) k))
  rw [Nat.sub_add_cancel Short.nonzero] at u
  exact u.trans_eq (by ring)

theorem vanishing (hp : M.p ≤ Short.rate) (count horizon : ℕ → ℕ)
    (ht : ∀ᶠ m in atTop, Short.width m ≤ horizon m + 1)
    (hk : Tendsto (fun m => (count m : ℝ) / (m + 1)) atTop (𝓝 0)) :
    Tendsto (fun m => M.informed m (horizon m) (Short.width m) (count m)) atTop (𝓝 0) := by
  have u := hk.const_mul 24
  rw [mul_zero] at u
  have event := (eventually_ge_atTop 31).and ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds u ?_ ?_
  · exact event.mono fun m h => (M.shrinking hp (by omega) h.2 _).1
  exact event.mono fun m h => (M.shrinking hp (by omega) h.2 _).2

theorem logarithmic_limit (hp : M.p ≤ Short.rate) (k : ℕ) :
    Tendsto (fun m => M.informed m m (Short.width m) k) atTop (𝓝 0) := by
  apply M.vanishing hp (fun _ => k) id
  · exact (eventually_ge_atTop 31).mono fun m h => Short.fits (by omega)
  have h : Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  exact tendsto_const_nhds.div_atTop (by simpa using h)

end Source
end Mixed

end LatticeSurgery.Seam.Parallel.Merged.Deadline
