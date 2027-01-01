/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Register.Merged.Compare

/-!
# A merged-patch round using two physical syndrome circuits

Use the native ten layers of each basis on the entire merged patch,
including every bridge wire and spectator. A data entry precedes the
two scans. The phase convention below only chooses a representative
of the Kraus matrix. Both the check bits and the unnormalized output
density with a reference are independent of this convention.
-/

open Finset Matrix ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Merged

open Bell (Mask pa pa_apply pa_right)
open Noise (DataBits)

open Memory.Extraction

variable {m T : ℕ}

def checks (m : ℕ) : Round (Data m) (Check m) (SurfaceMergeXCheck m) where
  sz := ⟨surfaceMergeHZ m, surfaceMerge_rowWeightLe_Z m, surfaceMerge_colWeightLe_Z m⟩
  sx := ⟨surfaceMergeHX m, surfaceMerge_rowWeightLe_X m, surfaceMerge_colWeightLe_X m⟩

abbrev Ledger (m T : ℕ) :=
  Memory.Extraction.Ledger (Data m) (Check m) (SurfaceMergeXCheck m) T

abbrev Reading (m : ℕ) := Word m × (SurfaceMergeXCheck m → F2)

variable (f : Ledger m T) (i : Fin (T + 1))

noncomputable def pulse : Mask (Data m) :=
  ((checks m).dataX (atRound f i), (checks m).dataZ (atRound f i))

noncomputable def correction : SplitSlot m T → F2
  | .inl (j, q) => if j = Fin.last _ then (finalMark f q).2 else 0
  | .inr (k, c) => (checks m).xFlip (atRound f k) c

/-- An effective history in the existing decoder alphabet. The execution
itself draws one joint Pauli mark at each physical location. -/
noncomputable def history : Faults m T where
  scan k := marks (pulse f k) ((checks m).zFlip (atRound f k))
  extra := correction f
  terminal q := (finalMark f (.inl q)).1

theorem early : FrameDem.data (history f).extra i.castSucc = 0 := by
  funext q
  simp [FrameDem.data, history, correction]

theorem late_z : FrameDem.data (history f).extra (Fin.last (T + 1)) =
    fun q => (finalMark f q).2 := by
  funext q
  simp [FrameDem.data, history, correction]

theorem record (s : Reading m) :
    Bell.mergedRound (history f) i s = gain (pulse f i) •
      (xMeas (checks m).sx.check (s.2 + (checks m).xFlip (atRound f i)) *
        (project (checks m).sz.check (s.1 + (checks m).zFlip (atRound f i)) *
          (zph ((pulse f i).2) * shift ((pulse f i).1)))) := by
  rw [Bell.mergedRound, early, zph_zero, Matrix.one_mul]
  change _ * measured (marks _ _) s.1 = _
  rw [measured_eq, Matrix.mul_smul]
  rfl

noncomputable def phase :=
  gain (pulse f i) * F2.sign ℂ ((checks m).phase (atRound f i))

theorem phase_unit : ‖phase f i‖ = 1 := by simp [phase, gain_unit, F2.sign]

/-- The measured records are unchanged. The scalar is independent
of the input and of both records. -/
theorem round_eq (s : Reading m) :
    phase f i • (checks m).native (atRound f i) s.1 s.2 = Bell.mergedRound (history f) i s := by
  rw [Round.native_eq, Round.record_eq, record, smul_smul, phase, mul_assoc, F2.sign_mul_self,
    mul_one]
  rfl

theorem round_tp : Kraus.IsTP (fun s : Reading m =>
    (checks m).native (atRound f i) s.1 s.2) := Round.native_complete _ _

end LatticeSurgery.Seam.Parallel.Merged
