/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Decoder.Stream

/-!
# Online output and causality

A single forward sweep can return any additive statistic of the
committed corrections. The accumulator and one row of endpoints
suffice between solves. Advancing one step uses b+1 detector rows.
A new detector row in turn can require the preceding raw report.
-/

open Finset Matrix

namespace SurfaceComputation.Window

variable {J O V : Type} [Fintype J] [Fintype O] [Fintype V]
  {P : DistProblem J O V}

namespace Band

variable (B : Band P) {M : Type} [AddCommMonoid M]

/-- In addition to the current fit, store one cut state and an accumulator.
For outgoing frames the accumulator is a single data word. -/
noncomputable def sweep (α : (V → F2) →+ M) (b : ℕ) (y : J → F2) :
    (i : ℕ) → (B.Edge i → F2) × M
  | 0 => (0, 0)
  | i + 1 =>
    let prev := sweep α b y i
    let z := B.emit i b prev.1 (fun j => y j.val)
    (B.pass i z, prev.2 + α (B.stamp i z))

theorem past_succ (a : V → F2) (i : ℕ) :
    B.past (i + 1) a = B.past i a + B.stamp i (fun v => a v.val) := by
  funext v
  rcases lt_trichotomy (B.time v) i with e|e|e
  · simp [past, stamp, e, e.ne, e.trans (Nat.lt_succ_self i)]
  · simp [past, stamp, e]
  simp [past, stamp, e.ne', not_lt.mpr (le_of_lt e), not_lt.mpr (Nat.succ_le_of_lt e)]

theorem sweep_eq (α : (V → F2) →+ M) (b i : ℕ) (y : J → F2) :
    B.sweep α b y i = (B.state b y i, α (B.past i (B.decode b y))) := by
  induction i with
  | zero =>
    have z : B.past 0 (B.decode b y) = 0 := by ext; simp [past]
    simp [sweep, state, z]
  | succ i ih =>
    have e : B.emit i b (B.state b y i) (fun j => y j.val) =
        (fun v : B.Layer i => B.decode b y v.val) :=
      funext fun v => (B.emitted b i y v).symm
    rw [sweep, ih, state, past_succ, map_add]
    simp only [e]

theorem output (α : (V → F2) →+ M) (b i : ℕ) (y : J → F2)
    (endTime : ∀ v, B.time v < i) :
    (B.sweep α b y i).2 = α (B.decode b y) := by
  have h : B.past i (B.decode b y) = B.decode b y := by ext v; simp [past, endTime]
  rw [sweep_eq, h]

/-- Even the state after emitting slice i is independent of all
observations strictly after i+b. -/
theorem causal (α : (V → F2) →+ M) (b i : ℕ) {y z : J → F2}
    (seen : ∀ j, B.row j < i + b → y j = z j) :
    B.sweep α b y i = B.sweep α b z i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h : (fun j : B.Rows i b => y j.val) = (fun j => z j.val) := by
      funext j
      have := j.property.2
      exact seen _ (by omega)
    rw [sweep, sweep, ih (fun j hj => seen j (by omega)), h]

end Band

end SurfaceComputation.Window
