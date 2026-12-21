/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceSyndromeBranch

/-!
# Repeated extraction in the protected two-patch memory

All noisy rounds now run the entry, preparation, matching, basis change
and readout matrices. The final data wait precedes the same ideal terminal
syndromes and whole-history decoders as in memoryStepXZ. The inherited
failure test is applied to the two induced histories of this one draw.
-/

open Finset Matrix ManyBody QuantumCircuit
open ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (bitSign sign_add)

namespace LatticeSurgery.Seam.Parallel.Memory.Extraction

open LatticeSurgery.Seam.Time LatticeSurgery.Seam.Time.Detector
open SurfaceUniversal PatchRegister

def pairRound (m : ℕ) : Round (Patches m) (OldZ m) (SurfaceMergeXCheck m) where
  sz := ⟨capH m, capH_rowWeightLe m, capH_colWeightLe m⟩
  sx := ⟨mergePatchHX m, mergePatchHX_rowWeightLe m, mergePatchHX_colWeightLe m⟩

abbrev MemoryDraw (m T : ℕ) := Ledger (Patches m) (OldZ m) (SurfaceMergeXCheck m) T

namespace MemoryDraw

variable {m T n : ℕ} (f : MemoryDraw m T)

noncomputable def induced : Fault m T where
  x := F2.support ((pairRound m).xHistory f)
  z := F2.support ((pairRound m).zHistory f)

theorem project_eq (s : Early.OldWord m) : project (pairRound m).sz.check s = synProj s := by
  change project (capH m) s = _
  simp [project, synProj, capH_mulVec]

noncomputable def signs (i : Fin (T + 1)) := (pairRound m).phase (atRound f i)

private theorem single_eq (i : Fin (T + 1)) (r : Reports m T) :
    (pairRound m).record (atRound f i) (r i).1 (r i).2 =
      bitSign (signs f i) •
        (xSynProj ((r i).2 + FrameDem.flip ((pairRound m).zHistory f) i) *
          (synProj ((r i).1 + FrameDem.flip ((pairRound m).xHistory f) i) *
            (zph (FrameDem.data ((pairRound m).zHistory f) i.castSucc) *
              shift (FrameDem.data ((pairRound m).xHistory f) i.castSucc)))) := by
  rw [Round.record_eq, project_eq, Round.x_report, Round.z_report, Round.z_data, Round.x_data]
  rfl

theorem through_eq (r : Reports m T) (i : Fin (T + 1)) :
    (pairRound m).run f r i =
      bitSign (totalPhase (signs f) i) •
        memRoundsXZ ((pairRound m).xHistory f) ((pairRound m).zHistory f)
          (fun j => (r j).1) (fun j => (r j).2) i := by
  induction i using Fin.induction with
  | zero =>
    simp only [Round.run, Fin.induction_zero, totalPhase, memRoundsXZ]
    exact single_eq f 0 r
  | succ j ih =>
    simp only [Round.run, Fin.induction_succ, totalPhase, memRoundsXZ] at ih ⊢
    rw [single_eq, ih, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sign_add]
    simp only [Matrix.mul_assoc]

/-- The terminal syndrome bits remain perfect and are present in the tape. -/
noncomputable def circuit (r : Tape m T) : Matrix (Early.Word m) (Early.Word m) ℂ :=
  zMemKraus (memZProblem m T).minWeightDecoder (fun i => (r.1.1 i).2) r.2 *
    (memKraus (memProblem m T).minWeightDecoder (fun i => (r.1.1 i).1) r.1.2 *
      (shift (fun q => (finalMark f q).1) * (zph (fun q => (finalMark f q).2) *
        (pairRound m).run f r.1.1 (Fin.last T))))

theorem represents : Represents (circuit f) (induced f).step.op := by
  refine ⟨totalPhase (signs f) (Fin.last T), fun r => ?_⟩
  simp only [circuit, through_eq, Matrix.mul_smul, induced, Fault.step, memoryStepXZ,
    F2.indicator_support, Round.x_end, Round.z_end]

theorem complete : Kraus.IsTP (circuit f) :=
  (represents f).tp (induced f).tp

noncomputable def recover (i j : Fin n) (r : Tape m T) := lift i j (circuit f r)

theorem recover_eq (i j : Fin n) :
    Represents (recover f i j) ((induced f).recover i j) := by
  obtain ⟨e, k⟩ := represents f
  refine ⟨e, fun r => ?_⟩
  ext x y
  simp only [recover, Fault.recover, lift, k, Matrix.smul_apply, smul_eq_mul, mul_assoc]

theorem resolves {i j : Fin n} (h : i ≠ j) (good : ¬ (induced f).Fails) :
    Resolves (surfRegCode n m) (recover f i j) (fun _ : Unit => 1) (fun _ => ()) :=
  (recover_eq f i j).resolves ((induced f).resolves h good)

noncomputable def gate (g : Gate) (i j : Fin n) (r : Tape m T) :=
  recover f i j r * g.ideal i m

theorem gate_eq (g : Gate) (i j : Fin n) :
    Represents (gate f g i j) ((induced f).applyGate g i j) :=
  (recover_eq f i j).after (g.ideal i m)

theorem gate_complete (g : Gate) {i j : Fin n} (h : i ≠ j) :
    Kraus.IsTP (gate f g i j) :=
  (gate_eq f g i j).tp ((induced f).tp_applyGate g h)

end MemoryDraw

end LatticeSurgery.Seam.Parallel.Memory.Extraction
