/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.MergeRecord.Effect
import FTQCLean.FT.Surface.Trellis.RowContrast.Random
import FTQCLean.FT.Surface.Trellis.MergeRecord.Distribution
import FTQCLean.FT.Surface.Trellis.DecisionLimits.Distance

/-!
# Exponential contraction for arbitrary joint mark laws

Every selected readout has the same first-port X probability q.
The contraction uses the exact Bernoulli-word contrast at q,
including the case q above one half. All other components of a
two-wire stamp are integrated with their actual joint weights.
-/

open Finset Matrix ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Merged.Deadline

open Memory.Extraction
open Noise (DataBits basis)

variable {m T : ℕ}

namespace Mixed

open Marked.Disintegration (sample)
open ToggleLaw

namespace Source

variable {A : Type} [Fintype A] (M : Source A) {w : ℕ} (D : Decision m T w)

noncomputable def law (b y : F2) := ∑ o, M.raw b o * D.answer o y

theorem law_prob (b : F2) : IsProbDist (M.law D b) := by
  constructor
  · exact fun y => sum_nonneg fun o _ =>
      mul_nonneg ((M.raw_prob b).nonneg o) ((D.prob o).nonneg y)
  unfold law
  rw [sum_comm]
  simp_rw [← mul_sum, fun o => (D.prob o).sum_eq_one, mul_one]
  exact (M.raw_prob b).sum_eq_one

theorem mixture (y : F2) : M.law D 0 y - M.law D 1 y =
    ∑ z, M.weight z * gapAt D (M.record z) y := by
  unfold law raw gapAt predicted
  simp only [sum_mul, mul_sub, mul_sum, mul_assoc, sum_sub_distrib]
  rw [sum_comm, sum_comm (f := fun o z => M.weight z *
    (born (physical (M.record z)) 1 o * D.answer o y))]

theorem influence (hw : w ≤ T + 1) (y : F2) :
    |M.law D 0 y - M.law D 1 y| ≤ contrast M.rate (Fin w) ^ (m + 1) := by
  rw [mixture]
  refine Marked.Disintegration.bound M.sensed M.rate_pos M.below M.probability M.tested
    (fun z => gapAt D (M.record z) y) _ ?_
  intro f h
  simp_rw [M.select]
  have e := product_limit M.rate M.rate_pos.le M.below.le 1
    (fun i : Fin (m + 1) => firstSites i hw) univ
    (fun _ _ _ _ ne => separate hw ne) (fun s => gapAt D (sample (M.options f) s) y)
    (fun s => unit D (sample (M.options f) s) y)
    (fun i _ => odd D hw _ (M.admitted f h) i y)
  rw [card_univ, Fintype.card_fin, mul_one] at e
  exact e

theorem indistinct (hw : w ≤ T + 1) :
    ∑ b, M.law D b b ≤ 2 * success M.rate m w := by
  have z := (M.law_prob D 1).sum_eq_one
  have h := (abs_le.mp (M.influence D hw 0)).2
  rw [F2.sum_eq] at z
  rw [F2.sum_eq, success]
  linarith only [z, h]

end Source

end Mixed

end LatticeSurgery.Seam.Parallel.Merged.Deadline
