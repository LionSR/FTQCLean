/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Register.Prime

/-!
# Running the counter directly from the port

A launch tries every word. One commit then starts the next
solve or retires to the output register. All bounds below are
independent of the supplied check stream.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization

open SurfaceComputation.Window

namespace Checks

variable {P Q : Type} [Fintype P] [Fintype Q] [DecidableEq Q]
    (A : Checks P Q) (known : Bool) (b : ℕ)

open Detector (Queue slice slide stream rows changes band)

theorem ticks (i : ℕ) (s : A.Store known b i) {k : ℕ} (hk : k ≤ A.tests known b i) :
    (((A.testNext known b i)^[k] (A.beginAt known b i s)).2.2.1.val) = k := by
  rw [running]
  exact (Search.clock _ _ _ hk).2

theorem testing (r : Reports P Q) {i : ℕ} (hi : i < Fintype.card P + 2)
    (s : A.Store known b i) {k : ℕ} (hk : k ≤ A.tests known b i) :
    (A.step known b r)^[k] (A.launch known b i s) = .inr
      (.inl ⟨⟨i, hi⟩, (A.testNext known b i)^[k] (A.beginAt known b i s)⟩) := by
  induction k with
  | zero => simp only [Function.iterate_zero_apply, launch, dite_eq_left hi]
  | succ k ih =>
    have h : k < A.tests known b i := hk
    rw [Function.iterate_succ_apply', ih h.le, Function.iterate_succ_apply']
    simp only [step, pulse, ticks _ _ _ _ s h.le, ite_eq_left h]

theorem retire (r : Reports P Q) {i : ℕ} (hi : i < Fintype.card P + 2) :
    (A.step known b r)^[A.tests known b i + 1] (A.launch known b i (A.drive known b r i)) =
      A.launch known b (i + 1) (A.drive known b r (i + 1)) := by
  have t := A.ticks known b i (A.drive known b r i) le_rfl
  rw [Function.iterate_succ_apply', testing _ _ _ _ hi _ le_rfl,
    offered _ _ _ _ (by simp [wants, t])]
  simp only [cursor, pulse, t, lt_self_iff_false, ↓reduceIte, drive, iterates]

def elapsed : ℕ → ℕ
  | 0 => b + 2
  | i + 1 => A.tests known b i + 1 + elapsed i

theorem reaches (r : Reports P Q) (i : ℕ) (hi : i ≤ Fintype.card P + 2) :
    (A.step known b r)^[A.elapsed known b i] (A.idle known b) =
      A.launch known b i (A.drive known b r i) := by
  induction i with
  | zero => exact A.primed known b r
  | succ i ih =>
    rw [elapsed, Function.iterate_add_apply, ih (by omega), retire _ _ _ _ hi]

def duration := b + 2 + (Fintype.card P + 2) + A.cost known b

theorem duration_eq : A.duration known b = A.elapsed known b (Fintype.card P + 2) := by
  suffices h : ∀ i, b + 2 + i + ∑ j : Fin i, A.tests known b j.val = A.elapsed known b i by
    exact h _
  intro i
  induction i with
  | zero => simp [elapsed]
  | succ i ih =>
    rw [Fin.sum_univ_castSucc, elapsed, ← ih]
    simp only [Fin.val_castSucc, Fin.val_last]
    omega

theorem returns (r : Reports P Q) :
    (A.step known b r)^[A.duration known b] (A.idle known b) =
      .inr (.inr (A.buffered known b r)) := by
  rw [duration_eq, reaches _ _ _ _ _ le_rfl]
  simp only [launch, lt_self_iff_false, ↓reduceDIte, buffered]

end Checks

end LatticeSurgery.Seam.Parallel.Initialization
