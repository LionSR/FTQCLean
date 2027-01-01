/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.MergeRecord.Record
import FTQCLean.FT.Surface.Trellis.Scan.AllMin

/-!
# The sign experiment on an encoded pair

Separate the native 21-layer instrument into an X history and a
Z history, up to a scalar for each observed transcript. There is
no terminal data-cleanup assumption. The sign decoder will only
use the first few Z reports in this transcript.
-/

open Finset Matrix ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Merged.Deadline

open Memory.Extraction
open Noise (DataBits basis)

variable {m T : ℕ}

namespace Short

variable (f : Ledger m T) (o : Reports m T)

noncomputable def errors : Time.History m T where
  data i := (checks m).dataX (atRound f i)
  flip i := (checks m).zFlip (atRound f i)
  terminal := 0

noncomputable def phaseErrors := (checks m).zHistory f

def stream : Time.Tape m T := fun i => (o i).1

def second (i : Fin (T + 1)) := (o i).2

noncomputable def step (i : Fin (T + 1)) :=
  xMeas (surfaceMergeHX m) (second o i + FrameDem.flip (phaseErrors f) i) *
    (Time.observe (stream o i + (errors f).flip i) *
      (zph (FrameDem.data (phaseErrors f) i.castSucc) * shift ((errors f).data i)))

theorem one_step (i : Fin (T + 1)) : ∃ c : ℂ, native f i (o i) = c • step f o i := by
  rw [native, Round.native_eq, Round.record_eq]
  refine ⟨_, congrArg (fun v => F2.sign ℂ _ • v) ?_⟩
  rw [step, phaseErrors, Round.z_data, Round.x_report, serial_diag]
  rfl

theorem every (i : Fin (T + 1)) :
    ∃ c : ℂ, runPrefix (attach m) (native f) o i =
      c • Time.throughZ (errors f) (phaseErrors f) (stream o) (second o) i := by
  induction i using Fin.induction with
  | zero =>
    obtain ⟨c, e⟩ := one_step f o 0
    refine ⟨c, ?_⟩
    simp only [runPrefix, Time.throughZ, Fin.induction_zero, e, step, Matrix.smul_mul,
      Matrix.mul_assoc, Fin.castSucc_zero]
  | succ j ih =>
    obtain ⟨a, ea⟩ := one_step f o j.succ
    obtain ⟨c, ec⟩ := ih
    refine ⟨a * c, ?_⟩
    simp only [runPrefix, Time.throughZ, Fin.induction_succ] at ec ⊢
    rw [ea, ec, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    simp only [step, Matrix.mul_assoc]

end Short

end LatticeSurgery.Seam.Parallel.Merged.Deadline
