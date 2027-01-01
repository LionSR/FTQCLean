/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.RowContrast.WordProduct
import FTQCLean.FT.Surface.Trellis.MergeRecord.ReadoutBits
import FTQCLean.FT.Surface.Trellis.DecisionLimits.Decision

/-!
# A parity rule that reads no future data

Use the product of the signed row likelihood decisions. If any
row is tied, output a fair bit. No latent seed, private errors
or post-deadline observations enter this calculation.
-/

open Finset Matrix ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)

namespace LatticeSurgery.Seam.Parallel.Merged.Deadline

open Memory.Extraction
open Noise (DataBits basis)

variable {m T : ℕ}

namespace Mixed
namespace Readout

open ToggleLaw

theorem product_sign (s : Noise.Rows m) :
    ∏ j, F2.sign ℝ (s j) = F2.sign ℝ (Time.bit s) := by
  unfold Time.bit
  induction (univ : Finset (Fin (m + 1))) using Finset.induction_on with
  | empty => simp [F2.sign_eq_ite]
  | @insert i L hi ih => rw [prod_insert hi, sum_insert hi, F2.sign_add, ih]

variable {w : ℕ} (hw : w ≤ T + 1) (p : ℝ)

def word (o : Reports m T) (j : Fin (m + 1)) :=
  univ.filter fun a : Fin w => (o (a.castLE hw)).1 (atRow j) = 1

noncomputable def score (o : Reports m T) := ∏ j, vote p (word hw o j)

theorem range_score (o : Reports m T) : |score hw p o| ≤ 1 := by
  rw [score, Finset.abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => bounded _ _)

noncomputable def rule (m : ℕ) : Decision m T w where
  answer o b := (1 + F2.sign ℝ b * score hw p o) / 2
  prob o := by
    constructor
    · intro b
      rcases F2.eq_zero_or_eq_one b with rfl|rfl <;> norm_num [F2.sign_eq_ite] <;>
        linarith only [(abs_le.mp (range_score hw p o)).1, (abs_le.mp (range_score hw p o)).2]
    rw [F2.sum_eq]
    norm_num [F2.sign_eq_ite]
    ring
  past o v h := by
    have e : word hw o = word hw v := by
      funext j
      exact filter_congr fun i _ => by rw [h (i.castLE hw) i.isLt]
    simp only [score, e]

end Readout
end Mixed

end LatticeSurgery.Seam.Parallel.Merged.Deadline
