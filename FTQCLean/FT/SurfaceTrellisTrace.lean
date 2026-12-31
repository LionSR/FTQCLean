/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceTrellisPathCost

/-!
# From a frontier path to an actual preparation fault history

The open right boundary has no report. Set its unmeasured final
data column to zero in the fitted history. On an unknown initial
check the initial reference is a free offset, including its line
component. Only the syndrome of that component enters recovery.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization

namespace Trellis

open FrameDem

variable {P Q : Type} [Fintype P] [Fintype Q] {T : ℕ}
    (A : Checks P Q) (known : Bool) (r : Trace Q T) (u : Trace P T)

def fitted : Fault P Q T → F2
  | .inl (i, p) => Fin.lastCases (motive := fun _ => F2) 0 (fun j => jump known u j p) i
  | .inr (j, c) => discrepancy A known r u j c

theorem data_fit (i : Fin (T + 1)) :
    data (fitted A known r u) i.castSucc = jump known u i := by
  funext p
  simp [data, fitted]

theorem end_fit : data (fitted A known r u) (Fin.last _) = 0 := by
  funext p
  simp [data, fitted]

theorem flip_fit (i : Fin (T + 1)) :
    flip (fitted A known r u) i = discrepancy A known r u i := rfl

theorem cost_fit :
    hammingNorm (fitted A known r u) = prefixCost A known r u (Fin.last _) := by
  rw [FrameDem.hammingNorm_eq, Fin.sum_univ_castSucc, end_fit, hammingNorm_zero, add_zero,
    ← sum_add_distrib, cost_last]
  exact sum_congr rfl fun i _ => by rw [bill, data_fit, flip_fit]

omit [Fintype P] [Fintype Q] in
theorem acc_succ (g : Fault P Q T → F2) (i : Fin T) :
    acc g i.succ.castSucc = data g i.succ.castSucc + acc g i.castSucc.castSucc := by
  rw [acc_pred g _ (by simp)]
  rfl

theorem acc_fit (i : Fin (T + 1)) :
    acc (fitted A known r u) i.castSucc = u i + offset known (u 0) := by
  induction i using Fin.induction with
  | zero =>
    rw [Fin.castSucc_zero, acc_zero, ← Fin.castSucc_zero, data_fit]
    cases known <;> simp [offset, jump, F2.vec_add_self]
  | succ i ih =>
    rw [acc_succ, data_fit, ih]
    simp only [jump, Fin.cases_succ, add_assoc, ← add_assoc (u i.castSucc), F2.vec_add_self,
      zero_add]

omit [Fintype P] [Fintype Q] in
theorem acc_terminal (g : Fault P Q T → F2) :
    final g = data g (Fin.last _) + acc g (Fin.last T).castSucc := by
  rw [← acc_last, acc_pred g _ (by simp)]
  rfl

theorem final_fit :
    final (fitted A known r u) = u (Fin.last _) + offset known (u 0) := by
  rw [acc_terminal, end_fit, zero_add, acc_fit]

theorem record_eq (g : Fault P Q T → F2) (i : Fin (T + 1)) :
    FrameDem.record A.H g i.castSucc = A.H *ᵥ acc g i.castSucc + flip g i := by
  simp only [FrameDem.record, flipE, Fin.val_castSucc, Fin.is_lt, ↓reduceDIte]

theorem record_fit (i : Fin (T + 1)) :
    FrameDem.record A.H (fitted A known r u) i.castSucc =
      raw known r i + A.H *ᵥ offset known (u 0) := by
  rw [record_eq, acc_fit, flip_fit, discrepancy, Matrix.mulVec_add]
  rw [add_comm (raw known r i), add_add_add_comm, F2.vec_add_self, zero_add, add_comm]

theorem matches_fit :
    Detector.Matches A.H known (fitted A known r u)
      (offset known (r 0) + A.H *ᵥ offset known (u 0)) r := by
  constructor
  · intro h
    simp [h, offset]
  intro i
  rw [record_fit, raw, add_assoc (r i) (offset known (r 0)), add_assoc, F2.vec_add_self, add_zero]

end Trellis

end LatticeSurgery.Seam.Parallel.Initialization
