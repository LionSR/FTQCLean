/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Factory.Distillation.Terminal

/-!
# Trace preservation of noisy code growth

Use both syndrome records in every noisy round and in the exact terminal
readout. The final gauge choice and the two decoded corrections depend
on the records. Each is a Pauli, even on an uncorrectable branch.
-/

open Finset Matrix SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory

open Logical


namespace Expansion

open CodeGrowth
open Persistent (shift)

variable {P X Z : Type} [Fintype P] [DecidableEq P] [Fintype X] [Fintype Z]
  [DecidableEq X] [DecidableEq Z] {T : ℕ}

abbrev Readings (X Z : Type) := (Z → F2) × (X → F2)
abbrev Reports (X Z : Type) (T : ℕ) := Fin (T + 1) → Readings X Z
abbrev Tape (X Z : Type) (T : ℕ) := Reports X Z T × Readings X Z

theorem W_iso (x z : P → F2) : (W x z)ᴴ * W x z = 1 := by
  have h : (shift x)ᴴ * shift x = 1 :=
    (Matrix.conjTranspose_mul_of_mem_unitaryGroup (Pauli.toMatrix_mem_unitaryGroup _))
  rw [W, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (shift x)ᴴ, h,
    Matrix.one_mul]
  exact (Matrix.conjTranspose_mul_of_mem_unitaryGroup (Pauli.toMatrix_mem_unitaryGroup _))

variable (G : Growth P X Z)

theorem joint_tp : Kraus.IsTP fun y : Readings X Z => M G.HZ G.HX y.1 y.2 := by
  have h : Kraus.IsTP (zMeas G.HZ) := tp_diagonal (fun v => G.HZ *ᵥ v)
  exact tp_relabel (tp_pair (tp_xMeas G.HX) (L := fun _ => zMeas G.HZ) (fun _ => h))
    (Equiv.prodComm _ _)

variable (x : FrameDem.Fault P Z T → F2) (z : FrameDem.Fault P X T → F2)

noncomputable def stepOp (i : Fin (T + 1)) (y : Readings X Z) :=
  M G.HZ G.HX (y.1 + FrameDem.flip x i) (y.2 + FrameDem.flip z i) *
    W (FrameDem.data x i.castSucc) (FrameDem.data z i.castSucc)

theorem step_tp (i : Fin (T + 1)) : Kraus.IsTP (stepOp G x z i) :=
  tp_after (tp_relabel (joint_tp G) (Equiv.prodCongr (Equiv.addRight (FrameDem.flip x i))
    (Equiv.addRight (FrameDem.flip z i)))) (W_iso _ _)

omit [DecidableEq Z] in
theorem steps (r : Reports X Z T) (i : Fin (T + 1)) :
    G.rounds x z (fun j => (r j).1) (fun j => (r j).2) i =
      runPrefix 1 (stepOp G x z) r i := by
  induction i using Fin.induction with
  | zero =>
    change stepOp G x z 0 (r 0) = stepOp G x z 0 (r 0) * 1
    rw [Matrix.mul_one]
  | succ j ih =>
    simp only [Growth.rounds, runPrefix, Fin.induction_succ] at ih ⊢
    rw [← ih]
    rfl

variable (dx : Decoder (prob G.HZ G.oldZ G.zL T)) (dz : Decoder (prob G.HX G.oldX G.xL T))

noncomputable def op (r : Tape X Z T) :=
  G.kraus dx dz x z (fun j => (r.1 j).1) (fun j => (r.1 j).2) r.2.1 r.2.2

theorem tp : Kraus.IsTP (op G x z dx dz) := by
  have a : Kraus.IsTP fun r : Reports X Z T =>
      G.rounds x z (fun j => (r j).1) (fun j => (r j).2) (Fin.last T) := by
    simp_rw [steps]
    exact tp_runPrefix 1 (by simp) _ (step_tp G x z)
  have b := tp_correct a (A := fun _ =>
    W (FrameDem.data x (Fin.last (T + 1))) (FrameDem.data z (Fin.last (T + 1))))
    (fun _ => W_iso _ _)
  have c := tp_pair b (L := fun _ (y : Readings X Z) => M G.HZ G.HX y.1 y.2)
    (fun _ => joint_tp G)
  exact tp_correct c (A := fun r =>
    W (corr G.HZ G.oldZ G.zL G.gZ dx (fun j => (r.1 j).1) r.2.1)
      (corr G.HX G.oldX G.xL G.gX dz (fun j => (r.1 j).2) r.2.2)) (fun _ => W_iso _ _)

end Expansion

end LatticeSurgery.Seam.Parallel.Register.Factory
