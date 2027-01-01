/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Register.Merged.Bridge

/-!
# Repeated merged scans, bridge contraction and Bell feedback

The same full-history decoder receives both reported check words
at every round. An explicit phase compares this physical circuit to
the old decoder model on each complete record, without changing its
parity or applying an extra operation to the remaining patches.
-/

open Finset Matrix ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Merged

open Bell (Mask pa pa_apply pa_right)
open Noise (DataBits)

open Memory.Extraction
open Noise (bridgeRead)

variable {m T : ℕ}

open Bell (EndDraw MergeTape SplitTape)

variable (f : Ledger m T)

noncomputable def native (i : Fin (T + 1)) (r : Reading m) :=
  (checks m).native (atRound f i) r.1 r.2

noncomputable def prefixPhase (i : Fin (T + 1)) : ℂ :=
  Fin.induction (motive := fun _ => ℂ) (phase f 0) (fun j c => phase f j.succ * c) i

theorem prefix_unit (i : Fin (T + 1)) : ‖prefixPhase f i‖ = 1 := by
  induction i using Fin.induction with
  | zero => exact phase_unit _ _
  | succ j ih =>
    simp only [prefixPhase, Fin.induction_succ, norm_mul, phase_unit, one_mul] at ih ⊢
    exact ih

theorem through (r : Reports m T) (i : Fin (T + 1)) :
    prefixPhase f i • runPrefix (attach m) (native f) r i =
      runPrefix (attach m) (Bell.mergedRound (history f)) r i := by
  have step (j : Fin (T + 1)) :
      phase f j • native f j (r j) = Bell.mergedRound (history f) j (r j) := round_eq _ _ _
  induction i using Fin.induction with
  | zero =>
    simp only [prefixPhase, runPrefix, Fin.induction_zero]
    rw [← Matrix.smul_mul, step]
  | succ j ih =>
    change (phase f j.succ * prefixPhase f j.castSucc) •
      (native f j.succ (r j.succ) * runPrefix _ _ _ j.castSucc) =
        Bell.mergedRound _ j.succ (r j.succ) * runPrefix _ _ _ j.castSucc
    rw [← smul_smul, ← Matrix.mul_smul, ih, ← Matrix.smul_mul, step]

noncomputable def split (r : SplitTape m T) :=
  read f r.2 * runPrefix (attach m) (native f) r.1 (Fin.last T)

noncomputable def scalar (r : SplitTape m T) :=
  F2.sign ℂ (bridgeSign f r.2) * prefixPhase f (Fin.last T)

theorem scalar_unit (r : SplitTape m T) : ‖scalar f r‖ = 1 := by
  simp [scalar, F2.sign, prefix_unit]

theorem split_eq (r : SplitTape m T) : scalar f r • split f r = Bell.rawSplit (history f) r := by
  rw [scalar, split, ← smul_smul, ← Matrix.mul_smul, through, ← Matrix.smul_mul, read_eq]
  simp only [Bell.rawSplit, Matrix.mul_assoc]

variable (d : EndDraw m)

/-- Direct physical circuit. Its readout is `Bell.parity`. -/
noncomputable def merge (r : MergeTape m T) :=
  d.terminal (Bell.mergeDecode r.1) r.2 * split f r.1

theorem merge_eq (r : MergeTape m T) :
    scalar f r.1 • merge f d r = Bell.merge (history f) d r := by
  rw [merge, ← Matrix.mul_smul, split_eq]
  rfl

end LatticeSurgery.Seam.Parallel.Merged
