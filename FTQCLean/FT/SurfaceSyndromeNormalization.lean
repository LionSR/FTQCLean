/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceSyndromeTerminal

/-!
# Trace preservation for the actual scan matrices

Each scan includes every report. Normalization uses only unitary data
marks, the bijection of report words under a flip and completeness of
the check instrument. No assumption on the fault distribution enters.
-/

open Finset Matrix ManyBody QuantumCircuit
open ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (bitSign sign_add)

namespace LatticeSurgery.Seam.Parallel.Memory.Extraction

variable {P C Z X : Type} [Fintype P] [Fintype C] [Fintype Z] [Fintype X]
  [DecidableEq P] [DecidableEq C] [DecidableEq Z] [DecidableEq X]

private theorem iso {A B : Matrix (P → F2) (P → F2) ℂ}
    (a : Aᴴ * A = 1) (b : Bᴴ * B = 1) : (A * B)ᴴ * (A * B) = 1 := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ, a, Matrix.one_mul, b]

theorem Scan.complete (S : Scan P C) (f : Draw P C) : Kraus.IsTP (S.record f) := by
  have a : Kraus.IsTP (project S.check) := tp_diagonal (fun y => S.check *ᵥ y)
  have h := tp_relabel a (Equiv.addRight (S.frame f).flip)
  have k : (zph (S.frame f).z * shift (S.frame f).x)ᴴ *
      (zph (S.frame f).z * shift (S.frame f).x) = 1 :=
    iso ((Matrix.conjTranspose_mul_of_mem_unitaryGroup (Pauli.toMatrix_mem_unitaryGroup _)))
      ((Matrix.conjTranspose_mul_of_mem_unitaryGroup (Pauli.toMatrix_mem_unitaryGroup _)))
  have n : ‖bitSign (S.frame f).phase‖ = 1 := by simp [bitSign]
  change Kraus.IsTP (fun s => S.record f s)
  simp_rw [Scan.record_eq]
  exact tp_phase (tp_after h k) n

theorem Scan.completeX (S : Scan P C) (f : Draw P C) : Kraus.IsTP (S.recordX f) := by
  have h := tp_relabel (tp_xMeas S.check) (Equiv.addRight (S.frame f).flip)
  have k : (shift (S.frame f).z * zph (S.frame f).x)ᴴ *
      (shift (S.frame f).z * zph (S.frame f).x) = 1 :=
    iso ((Matrix.conjTranspose_mul_of_mem_unitaryGroup (Pauli.toMatrix_mem_unitaryGroup _)))
      ((Matrix.conjTranspose_mul_of_mem_unitaryGroup (Pauli.toMatrix_mem_unitaryGroup _)))
  have n : ‖bitSign (S.frame f).phase‖ = 1 := by simp [bitSign]
  change Kraus.IsTP (fun s => S.recordX f s)
  simp_rw [Scan.recordX_eq]
  exact tp_phase (tp_after h k) n

theorem Round.complete (R : Round P Z X) (f : Pattern P Z X) :
    Kraus.IsTP (fun r : (Z → F2) × (X → F2) => R.record f r.1 r.2) :=
  tp_after (tp_pair (R.sz.complete (zDraw f))
    (L := fun _ => R.sx.recordX (xDraw f)) (fun _ => R.sx.completeX _))
    (iso ((Matrix.conjTranspose_mul_of_mem_unitaryGroup (Pauli.toMatrix_mem_unitaryGroup _)))
      ((Matrix.conjTranspose_mul_of_mem_unitaryGroup (Pauli.toMatrix_mem_unitaryGroup _))))

theorem Round.repeated {T : ℕ} (R : Round P Z X) (f : Ledger P Z X T) :
    Kraus.IsTP fun r => R.run f r (Fin.last T) := by
  let k (i : Fin (T + 1)) (o : (Z → F2) × (X → F2)) := R.record (atRound f i) o.1 o.2
  have h (r) (i : Fin (T + 1)) : R.run f r i = runPrefix 1 k r i := by
    induction i using Fin.induction with
    | zero => simp only [run, runPrefix, Fin.induction_zero, Matrix.mul_one]; rfl
    | succ j ih =>
      simp only [run, runPrefix, Fin.induction_succ] at ih ⊢
      rw [ih]
  simp_rw [h]
  exact tp_runPrefix 1 (by simp) k (fun i => R.complete _)

end LatticeSurgery.Seam.Parallel.Memory.Extraction
