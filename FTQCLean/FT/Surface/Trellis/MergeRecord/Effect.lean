/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.MergeRecord.Colors
import FTQCLean.FT.Surface.Trellis.DecisionLimits.Anti

/-!
# The answer gap on a fixed joint Pauli pattern

Only the classical reports are visible. First sum every quantum
branch and every randomized answer on the original circuit.
Outside the selected readouts, the background is identical on
the two inputs. The unseen Z readout phases drop out separately
for every tape, even if correlated with the tested X components.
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

variable {w : ℕ} (D : Decision m T w) (z : Pattern m T)

noncomputable def predicted (b y : F2) :=
  ∑ o, born (physical z) b o * D.answer o y

theorem range_predicted (b y : F2) :
    0 ≤ predicted D z b y ∧ predicted D z b y ≤ 1 := by
  have h := born_prob (physical z) b
  refine ⟨sum_nonneg fun o _ => mul_nonneg (h.nonneg o) ((D.prob o).nonneg y), ?_⟩
  refine le_trans (sum_le_sum fun o _ => mul_le_of_le_one_right (h.nonneg o) ?_) h.sum_eq_one.le
  exact (single_le_sum (fun i _ => (D.prob o).nonneg i) (mem_univ y)).trans
    (D.prob o).sum_eq_one.le

noncomputable def gapAt (y : F2) := predicted D z 0 y - predicted D z 1 y

theorem unit (y : F2) : |gapAt D z y| ≤ 1 := by
  rw [gapAt, abs_le]
  constructor <;> linarith only [range_predicted D z 0 y, range_predicted D z 1 y]

variable (hw : w ≤ T + 1) (f : Pairing m T) (h : Admits f)
    (j : Fin (m + 1)) (y : F2)

include h in
theorem exchange (S : Support m T) :
    predicted D (sample f (change (sites j hw) S)) 1 y = predicted D (sample f S) 0 y := by
  rw [predicted, ← (twin j T w).sum_comp, predicted]
  refine sum_congr rfl fun o _ => ?_
  rw [sealed_answer, stripped, stripped (physical (sample f S))]
  exact congrArg (· * D.answer o y) (same j (paired f h S j hw) o)

include h in
theorem odd : OddOn (sites j hw) (fun S => gapAt D (sample f S) y) := by
  intro S
  have eq := exchange D hw f h j y (change (sites j hw) S)
  rw [show change (sites j hw) (change (sites j hw) S) = S from
    (change (sites j hw)).symm_apply_apply _] at eq
  dsimp only [gapAt]
  rw [exchange D hw f h, ← eq, neg_sub]

end Mixed

end LatticeSurgery.Seam.Parallel.Merged.Deadline
