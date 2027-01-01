/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Register.Retire

/-!
# Exactly one ordered request per physical word

The request log is an observation used in the proof. The finite
state machine has no such log. The statement includes short scans
and histories on which a restricted syndrome is infeasible.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization

open SurfaceComputation.Window

namespace Checks

variable {P Q : Type} [Fintype P] [Fintype Q] [DecidableEq Q]
    (A : Checks P Q) (known : Bool) (b : ℕ)

open Detector (Queue slice slide stream rows changes band)

theorem launched {i : ℕ} (hi : i ≤ Fintype.card P + 2) (s : A.Store known b i) :
    A.cursor known b (A.launch known b i s) = i + b + 1 := by
  rcases hi.eq_or_lt with rfl | lt
  · simp [launch, cursor]
  simp [launch, lt, cursor]

theorem moves (s : A.Machine known b) (w : Q → F2) :
    A.cursor known b (A.pulse known b s w) =
      A.cursor known b s + (A.wants known b s).toNat := by
  rcases s with ⟨k, a⟩ | (⟨i, u⟩ | z)
  · by_cases h : k.val < b + 1
    · simp [pulse, cursor, wants, h]
    rw [pulse, dite_eq_right h, launched _ _ _ (Nat.zero_le _)]
    simp only [cursor, wants, h, decide_false, Bool.toNat_false]
    omega
  · by_cases h : u.2.2.1.val < A.tests known b i.val
    · simp [pulse, cursor, wants, h]
    rw [pulse, ite_eq_right h, launched _ _ _ (Nat.succ_le_of_lt i.isLt)]
    simp only [cursor, wants, h, decide_false, Bool.not_false, Bool.toNat_true]
    omega
  rfl

noncomputable def logReads (r : Reports P Q) (t : ℕ) :=
  (List.range t).filterMap fun k =>
    (A.request known b ((A.step known b r)^[k] (A.idle known b))).map Fin.val

theorem read_prefix (r : Reports P Q) (t : ℕ) :
    A.logReads known b r t = List.range (min (Fintype.card P + 1)
      (A.cursor known b ((A.step known b r)^[t] (A.idle known b)))) := by
  induction t with
  | zero => simp [logReads, idle, cursor]
  | succ t ih =>
    rw [logReads, List.range_succ, List.filterMap_append, ← logReads, ih,
      Function.iterate_succ_apply' (A.step known b r)]
    rw [List.filterMap_cons, List.filterMap_nil]
    generalize (A.step known b r)^[t] (A.idle known b) = s
    rw [step, moves]
    by_cases h : A.wants known b s
    · rw [request, ite_eq_left h, h]
      by_cases hl : A.cursor known b s < Fintype.card P + 1
      · rw [dite_eq_left hl, min_eq_right hl.le, Bool.toNat_true,
          min_eq_right (Nat.succ_le_of_lt hl), List.range_succ]
        rfl
      rw [dite_eq_right hl, min_eq_left (le_of_not_gt hl),
        min_eq_left ((le_of_not_gt hl).trans (Nat.le_add_right _ _))]
      exact List.append_nil _
    rw [request, ite_eq_right h, Bool.eq_false_iff.mpr h, Bool.toNat_false, add_zero]
    exact List.append_nil _

theorem reads (r : Reports P Q) : A.logReads known b r (A.duration known b) =
    List.range (Fintype.card P + 1) := by
  rw [read_prefix, returns, cursor, min_eq_left (by omega)]

end Checks

end LatticeSurgery.Seam.Parallel.Initialization
