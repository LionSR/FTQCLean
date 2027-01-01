/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.DecisionLimits.Guess

/-!
# Minimax limit at fixed lookahead

The horizon can grow arbitrarily with the distance. Strategies,
including randomized ones, may depend on the distance and horizon.
For k independent unknown inputs the optimal worst-case variation
distance tends to one minus two to the power minus k.
-/

open Finset Matrix ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Merged.Deadline

open Memory.Extraction
open Noise (DataBits basis)

variable {m T : ℕ}

open Filter ToggleLaw
open scoped Topology

variable {w k : ℕ} {p : ℝ}

noncomputable def risk (p : ℝ) (S : Strategy m T w k) :=
  ⨆ b, statDist (repeated p S b) (ideal m b)

noncomputable def minimax (p : ℝ) (m T w k : ℕ) :=
  ⨅ S : Strategy m T w k, risk p S

theorem bounds (hp : 0 < p) (hu : p ≤ 1 / 2) (hw : w ≤ T + 1) (m k : ℕ) :
    1 - success p m w ^ k ≤ minimax p m T w k ∧
      minimax p m T w k ≤ 1 - (1 / 2) ^ k := by
  let : Nonempty (Strategy m T w k) := ⟨guess m T w k⟩
  have h (S : Strategy m T w k) : 1 - success p m w ^ k ≤ risk p S := by
    obtain ⟨b, hb⟩ := repeated_bound hp hu hw S
    exact le_ciSup_of_le (Set.finite_range _).bddAbove b hb
  refine ⟨le_ciInf h, (ciInf_le ?_ (guess m T w k)).trans ?_⟩
  · exact ⟨_, Set.forall_mem_range.mpr h⟩
  exact ciSup_le fun b => (benchmark hp hu m T w b).le

theorem minimax_limit (hp : 0 < p) (hu : p ≤ 1 / 2) (w k : ℕ)
    (horizon : ℕ → ℕ) (hw : ∀ᶠ m in atTop, w ≤ horizon m + 1) :
    Tendsto (fun m => minimax p m (horizon m) w k) atTop (𝓝 (1 - (1 / 2) ^ k)) := by
  have h := range_contrast p (Fin w) hp (by linarith)
  have zero := (tendsto_pow_atTop_nhds_zero_of_lt_one h.1 h.2).comp (tendsto_add_atTop_nat 1)
  have lim : Tendsto (fun m => success p m w) atTop (𝓝 (1 / 2)) := by
    simpa only [success, Function.comp_def, add_zero] using
      ((tendsto_const_nhds (x := (1 : ℝ))).add zero).div_const 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds.sub (lim.pow k)) tendsto_const_nhds ?_ ?_
  · exact hw.mono fun m h => (bounds hp hu h m k).1
  exact hw.mono fun m h => (bounds hp hu h m k).2

theorem one_bit_limit (hp : 0 < p) (hu : p ≤ 1 / 2) (w : ℕ) :
    Tendsto (fun m => minimax p m m w 1) atTop (𝓝 (1 / 2)) := by
  have h : ∀ᶠ m in atTop, w ≤ m + 1 := (eventually_ge_atTop w).mono fun _ e => by omega
  have t := minimax_limit hp hu w 1 id h
  norm_num at t
  exact t

end LatticeSurgery.Seam.Parallel.Merged.Deadline
