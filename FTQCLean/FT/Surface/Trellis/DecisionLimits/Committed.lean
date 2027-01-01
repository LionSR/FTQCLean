/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.DecisionLimits.Fixed

/-!
# Applying the lower bound to the existing band decoder

The new logical ZZ sign is latched after b+1 raw report pairs.
Count every terminal outcome and allow any stochastic suffix
described by the physical disclosure model. A single hard input
works simultaneously for all such suffixes.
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

variable {B : Type} [Fintype B] (D : Decision m T w)

noncomputable def finished (d : Suffix A B m T) (b y : F2) :=
  ∑ x, (M.disclose D d).joint b y x

theorem complete (d : Suffix A B m T) (b : F2) :
    M.finished D d b = M.law D b := funext ((M.disclose D d).forget b)

include hw in
theorem single_bound : ∃ b, 1 - success M.rate m w ≤ statDist (M.law D b) (expected m b) := by
  have h := M.indistinct D hw
  rw [F2.sum_eq] at h
  have c : ∃ b, M.law D b b ≤ success M.rate m w := by
    by_contra! h'
    linarith [h' 0, h' 1]
  obtain ⟨b, hb⟩ := c
  have v : IsProbDist (expected m b) := by
    constructor
    · exact fun y => mass_nonneg _
    simp [ideal_bit]
  exact ⟨b, (sub_le_sub_left hb _).trans (point (M.law_prob D b) v b
    (by simp [ideal_bit]))⟩

theorem completed_window (b : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ m₀, ∀ m ≥ m₀, ∀ T, b ≤ T → ∃ a, ∀ {B : Type} [Fintype B] (d : Suffix A B m T),
      1 / 2 - η < statDist (M.finished (deterministic (commits m T b)) d a) (expected m a) := by
  obtain ⟨x, y⟩ := range_contrast M.rate (Fin (b + 1)) M.rate_pos M.below
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one x y
  obtain ⟨m₀, hm⟩ := Filter.eventually_atTop.1 (h.eventually (gt_mem_nhds hη))
  refine ⟨m₀, fun m le T hb => ?_⟩
  obtain ⟨a, ha⟩ := M.single_bound (Nat.succ_le_succ hb) (deterministic (commits m T b))
  refine ⟨a, fun {_} _ d => ?_⟩
  rw [M.complete]
  refine lt_of_lt_of_le ?_ ha
  unfold success
  linarith only [hη, hm (m + 1) (by omega)]

end Source
end Mixed

end LatticeSurgery.Seam.Parallel.Merged.Deadline
