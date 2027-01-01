/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Register.Work

/-!
# Which state is reached during a physical word call

Each noninitial state of the reference pulse clock is reached by a
prefix of one of the bounded calls to receive. In particular every
cut is exercised on that word-driven implementation, including when
several final fits run after the last word.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization

open SurfaceComputation.Window

namespace Checks

variable {P Q : Type} [Fintype P] [Fintype Q] [DecidableEq Q]
    (A : Checks P Q) (known : Bool) (b : ℕ)

open Detector (Queue slice slide stream rows changes band)

variable (r : Reports P Q)

private theorem before_read (t : ℕ) {i : Fin (Fintype.card P + 1)}
    (h : A.request known b ((A.step known b r)^[t] (A.idle known b)) = some i) :
    A.fed known b r i.val = (A.step known b r)^[t] (A.idle known b) := by
  have eq := A.received_prefix known b r t
  rw [A.read_prefix, A.waiting _ _ h] at eq
  have c : A.cursor known b ((A.step known b r)^[t] (A.idle known b)) = i.val := by
    unfold request at h
    split at h
    · split at h
      · exact congrArg Fin.val (Option.some.inj h)
      contradiction
    contradiction
  rw [c, min_eq_right i.isLt.le] at eq
  exact eq

private theorem traced (t : ℕ) :
    ∃ i : Fin (Fintype.card P + 1), ∃ k ≤ t,
      (A.coast known b)^[k] (A.pulse known b (A.fed known b r i.val) (r i)) =
        (A.step known b r)^[t + 1] (A.idle known b) := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    rw [Function.iterate_succ_apply']
    cases e : A.request known b ((A.step known b r)^[t] (A.idle known b)) with
    | some i =>
      refine ⟨i, 0, Nat.zero_le _, ?_⟩
      rw [before_read _ _ _ _ _ e, step, e]
      rfl
    | none =>
      cases t with
      | zero => simp [request, idle, wants, cursor] at e
      | succ t =>
        obtain ⟨i, k, hk, eq⟩ := ih t (by omega)
        refine ⟨i, k + 1, Nat.succ_le_succ hk, ?_⟩
        rw [Function.iterate_succ_apply', eq, internal _ _ _ r e]

def During (s : A.Machine known b) : Prop :=
  ∃ i : Fin (Fintype.card P + 1), ∃ k < A.duration known b,
    (A.coast known b)^[k] (A.pulse known b (A.fed known b r i.val) (r i)) = s

theorem during (i : ℕ) (hi : i ≤ Fintype.card P + 2) :
    A.During known b r (A.launch known b i (A.drive known b r i)) := by
  have mono : StrictMono (A.elapsed known b) :=
    strictMono_nat_of_lt_succ fun j => by rw [elapsed]; omega
  have lt : 0 < A.elapsed known b i :=
    (show 0 < A.elapsed known b 0 by rw [elapsed]; omega).trans_le (mono.monotone (Nat.zero_le _))
  have le : A.elapsed known b i ≤ A.duration known b := by rw [duration_eq]; exact mono.monotone hi
  rw [← reaches _ _ _ _ _ hi]
  obtain ⟨j, k, hk, eq⟩ := A.traced known b r (A.elapsed known b i - 1)
  rw [Nat.sub_add_cancel lt] at eq
  exact ⟨j, k, by omega, eq⟩

end Checks

end LatticeSurgery.Seam.Parallel.Initialization
