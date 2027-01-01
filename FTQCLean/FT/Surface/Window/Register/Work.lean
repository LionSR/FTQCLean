/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Register.Measure

/-!
# Work of the actual word-driven implementation

Include the pulse accepting a new report and every internal
pulse before the next request or termination. Padding waits
never incur an additional candidate test.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization

open SurfaceComputation.Window

namespace Checks

variable {P Q : Type} [Fintype P] [Fintype Q] [DecidableEq Q]
    (A : Checks P Q) (known : Bool) (b : ℕ)

open Detector (Queue slice slide stream rows changes band)

noncomputable def attempts (s : A.Machine known b) (m : ℕ) :=
  ∑ i : Fin m, A.examining known b ((A.coast known b)^[i.val] s)

theorem accumulated (s : A.Machine known b) (m : ℕ) :
    A.spent known b ((A.coast known b)^[m] s) =
      A.spent known b s + A.attempts known b s m := by
  induction m with
  | zero => simp [attempts]
  | succ m ih =>
    rw [Function.iterate_succ_apply', measure_coast, ih]
    simp only [attempts, Fin.sum_univ_castSucc, Fin.val_last, Fin.val_castSucc, Nat.add_assoc]

noncomputable def fed (r : Reports P Q) (i : ℕ) :=
  (List.range i).foldl (A.send known b r) (A.idle known b)

noncomputable def work (r : Reports P Q) (i : ℕ) :=
  ∑ j : Fin i,
    let s := A.fed known b r j.val
    A.examining known b s + A.attempts known b
      (A.pulse known b s (stream r (j.val + 1))) (A.duration known b)

theorem spent_eq (r : Reports P Q) (i : ℕ) :
    A.spent known b (A.fed known b r i) = A.work known b r i := by
  induction i with
  | zero => simp [fed, idle, spent, work]
  | succ i ih =>
    rw [fed, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← fed]
    rw [send, receive, settle, accumulated, measure, ih]
    simp only [work, Fin.sum_univ_castSucc, Fin.val_last, Fin.val_castSucc, Nat.add_assoc]

theorem work_eq (r : Reports P Q) :
    A.work known b r (Fintype.card P + 1) = A.cost known b := by
  rw [← spent_eq, fed, consumed]
  rfl

end Checks

end LatticeSurgery.Seam.Parallel.Initialization
