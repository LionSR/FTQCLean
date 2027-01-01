/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.MergeRecord.Twin
import FTQCLean.FT.Surface.Trellis.MergeRecord.StripZ

/-!
# Removing invisible readout phases from the entire merge record

The phases may differ throughout the measurement tree. On a
fixed tape they multiply to one sign. The equality of Born
weights is pointwise in every physical draw.
-/

open Finset Matrix ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Merged.Deadline

open Memory.Extraction
open Noise (DataBits basis)

variable {m T : ℕ}

namespace Mixed

variable (f : Ledger m T) (o : Reports m T)

theorem through (i : Fin (T + 1)) :
    ∃ a, runPrefix (attach m) (native f) o i =
      F2.sign ℂ a • runPrefix (attach m) (native (simple f)) o i := by
  have step (j) : ∃ b, native f j (o j) = F2.sign ℂ b • native (simple f) j (o j) := by
    unfold native
    rw [simple_round]
    exact round_phase _ _ _ _
  induction i using Fin.induction with
  | zero =>
    obtain ⟨a, h⟩ := step 0
    refine ⟨a, ?_⟩
    simp only [runPrefix, Fin.induction_zero]
    rw [h, Matrix.smul_mul]
  | succ j ih =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨b, hb⟩ := step j.succ
    refine ⟨b + a, ?_⟩
    change _ * runPrefix _ _ _ j.castSucc = F2.sign ℂ _ • (_ * runPrefix _ _ _ j.castSucc)
    rw [ha, hb, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sign_add]

theorem stripped (b : F2) : born f b o = born (simple f) b o := by
  obtain ⟨a, ha⟩ := through f o (Fin.last T)
  have t : (F2.sign ℂ a).normSq = 1 := by simp [F2.sign]
  unfold born channel
  rw [ha, smul_mulVec, mass_smul, t, one_mul]

end Mixed

end LatticeSurgery.Seam.Parallel.Merged.Deadline
