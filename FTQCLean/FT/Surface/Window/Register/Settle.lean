/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Register.Reads

/-!
# Waiting for a real word without consulting its value

The transition `coast` runs the finite controller until a request
or a terminal state. A fixed bound allows iteration without a
termination test in the proof. Once a word is wanted, every
additional such transition is the identity.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization

open SurfaceComputation.Window

namespace Checks

variable {P Q : Type} [Fintype P] [Fintype Q] [DecidableEq Q]
    (A : Checks P Q) (known : Bool) (b : ℕ)

open Detector (Queue slice slide stream rows changes band)

noncomputable def coast (s : A.Machine known b) : A.Machine known b :=
  match A.request known b s with
  | none => A.pulse known b s 0
  | some _ => s

noncomputable def settle := (A.coast known b)^[A.duration known b]

theorem waiting {s : A.Machine known b} {i : Fin (Fintype.card P + 1)}
    (h : A.request known b s = some i) : A.settle known b s = s :=
  Function.iterate_fixed (show A.coast known b s = s by rw [coast, h]) _

theorem internal (r : Reports P Q) {s : A.Machine known b} (h : A.request known b s = none) :
    A.coast known b s = A.step known b r s := by
  rw [coast, step, h]
  rfl

theorem stopped (r : Reports P Q) (t : ℕ) {s : A.Machine known b} {z : P → F2}
    (h : (A.step known b r)^[t] s = .inr (.inr z)) :
    (A.coast known b)^[t] (A.coast known b s) = (A.coast known b)^[t] s := by
  induction t generalizing s with
  | zero =>
    rw [Function.iterate_zero_apply] at h
    subst s
    rfl
  | succ t ih =>
    cases e : A.request known b s with
    | some i =>
      have u : A.coast known b s = s := by rw [coast, e]
      rw [u]
    | none =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      apply ih
      rw [internal _ _ _ r e, ← Function.iterate_succ_apply]
      exact h

theorem still (r : Reports P Q) (t : ℕ) :
    let s := (A.step known b r)^[t] (A.idle known b)
    A.settle known b (A.coast known b s) = A.settle known b s := by
  apply A.stopped known b r _ (z := A.buffered known b r)
  rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, returns]
  exact Function.iterate_fixed (A.terminal known b r _) _

theorem awakened :
    A.settle known b (A.idle known b) = A.idle known b := by
  apply A.waiting known b (i := 0)
  simp [request, wants, cursor, idle]

theorem stable (z : P → F2) :
    A.settle known b (.inr (.inr z)) = .inr (.inr z) :=
  Function.iterate_fixed (show A.coast known b (.inr (.inr z)) = .inr (.inr z) from rfl) _

end Checks

end LatticeSurgery.Seam.Parallel.Initialization
