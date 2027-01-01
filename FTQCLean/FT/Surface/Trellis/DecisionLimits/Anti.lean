/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.DecisionLimits.Decision
import FTQCLean.FT.Surface.Trellis.RowContrast.Exchange
import FTQCLean.FT.Surface.Trellis.RowContrast.Contrast

/-!
# One antisymmetry per seam row

For a fixed physical draw integrate every private X and Z reading
and the controller's random choice. Complementing any one row of
the early Z readouts exchanges the two input-conditioned answers.
All rows refer to disjoint sets of actual gate occurrences.
-/

open Finset Matrix ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Merged.Deadline

open Memory.Extraction
open Noise (DataBits basis)

variable {m T : ℕ}

open ToggleLaw

variable {w : ℕ} (hw : w ≤ T + 1)

theorem separate {i j : Fin (m + 1)} (h : i ≠ j) :
    Disjoint (sites i hw) (sites j hw) := by
  apply disjoint_left.mpr
  intro e a b
  obtain ⟨k, _, rfl⟩ := mem_map.mp a
  have eq := (only j hw (k.castLE hw) _ _ _ b (placed i _)).2.1
  exact h (Sum.inr.inj (Sum.inl.inj (Sum.inr.inj eq)))

variable (D : Decision m T w) (S : Support m T)

noncomputable def reply (b y : F2) :=
  ∑ o, born (ledger S) b o * D.answer o y

theorem interval (b y : F2) : 0 ≤ reply D S b y ∧ reply D S b y ≤ 1 := by
  have h := born_prob (ledger S) b
  refine ⟨sum_nonneg fun o _ => mul_nonneg (h.nonneg o) ((D.prob o).nonneg y), ?_⟩
  refine le_trans (sum_le_sum fun o _ => mul_le_of_le_one_right (h.nonneg o) ?_) h.sum_eq_one.le
  exact (single_le_sum (fun i _ => (D.prob o).nonneg i) (mem_univ y)).trans
    (D.prob o).sum_eq_one.le

theorem swap_input (j : Fin (m + 1)) (y : F2) :
    reply D (ToggleLaw.change (sites j hw) S) 1 y = reply D S 0 y := by
  rw [reply, ← (twin j T w).sum_comp]
  simp only [same j (pair j hw S), sealed_answer, reply]

noncomputable def gapAt (y : F2) := reply D S 0 y - reply D S 1 y

theorem small (y : F2) : |gapAt D S y| ≤ 1 := by
  rw [gapAt, abs_le]
  constructor <;> linarith only [interval D S 0 y, interval D S 1 y]

theorem antisymmetric (j : Fin (m + 1)) (y : F2) :
    OddOn (sites j hw) (fun s => gapAt D s y) := by
  intro s
  have h := swap_input hw D (ToggleLaw.change (sites j hw) s) j y
  rw [show (ToggleLaw.change (sites j hw)) ((ToggleLaw.change (sites j hw)) s) = s from
    (ToggleLaw.change (sites j hw)).symm_apply_apply _] at h
  change gapAt D (ToggleLaw.change (sites j hw) s) y = -gapAt D s y
  unfold gapAt
  rw [swap_input hw, ← h, neg_sub]

theorem mixture (p : ℝ) (y : F2) :
    bitLaw D p 0 y - bitLaw D p 1 y =
      ∑ s, ToggleLaw.weight p s * gapAt D s y := by
  unfold bitLaw raw gapAt reply ToggleLaw.weight
  simp only [sum_mul, mul_sub, mul_sum, mul_assoc, sum_sub_distrib]
  rw [sum_comm, sum_comm (f := fun o s => faultWeight (fun _ => p) s *
    (born (ledger s) 1 o * D.answer o y))]

end LatticeSurgery.Seam.Parallel.Merged.Deadline
