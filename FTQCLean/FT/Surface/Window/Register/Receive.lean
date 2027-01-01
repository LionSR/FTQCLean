/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Register.Settle

/-!
# A word-driven interface to the same controller

The machine waits for each real report exactly once. Between
reports it can only take internal transitions. After the last
word those transitions include the padding and final correction.
These claims require no syndromic consistency assumption.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization

open SurfaceComputation.Window

namespace Checks

variable {P Q : Type} [Fintype P] [Fintype Q] [DecidableEq Q]
    (A : Checks P Q) (known : Bool) (b : ℕ)

open Detector (Queue slice slide stream rows changes band)

noncomputable def receive (s : A.Machine known b) (w : Q → F2) :=
  A.settle known b (A.pulse known b s w)

noncomputable def send (r : Reports P Q) (s : A.Machine known b) (k : ℕ) :=
  A.receive known b s (stream r (k + 1))

theorem received_prefix (r : Reports P Q) (t : ℕ) :
    (A.logReads known b r t).foldl (A.send known b r) (A.idle known b) =
      A.settle known b ((A.step known b r)^[t] (A.idle known b)) := by
  induction t with
  | zero => simp [logReads, awakened]
  | succ t ih =>
    have u := A.still known b r t
    rw [logReads, List.range_succ, List.filterMap_append, List.foldl_append, ← logReads, ih,
      Function.iterate_succ_apply' (A.step known b r)]
    rw [List.filterMap_cons, List.filterMap_nil]
    dsimp only at u
    generalize (A.step known b r)^[t] (A.idle known b) = s at u ⊢
    cases e : A.request known b s with
    | none =>
      rw [internal _ _ _ r e] at u
      rw [u]
      rfl
    | some i =>
      have v : stream r (i.val + 1) = r i := by rw [stream, dite_eq_left i.isLt]
      rw [waiting _ _ _ e, step, e]
      change A.receive known b s (stream r (i.val + 1)) = _
      rw [v]
      rfl

theorem consumed (r : Reports P Q) :
    (List.range (Fintype.card P + 1)).foldl (A.send known b r) (A.idle known b) =
      .inr (.inr (A.buffered known b r)) := by
  have h := A.received_prefix known b r (A.duration known b)
  rw [reads, returns, stable] at h
  exact h

def result : A.Machine known b → P → F2
  | .inr (.inr z) => z
  | _ => 0

end Checks

end LatticeSurgery.Seam.Parallel.Initialization
