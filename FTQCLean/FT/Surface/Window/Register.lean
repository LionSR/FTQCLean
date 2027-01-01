/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Register.Receive

/-!
# Counting all states, including the first and last

During a solve the slice and binary search counters already tell
the controller when to ask for a new word. The initial counter
and the returned word occupy disjoint summands of the state space.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization

open SurfaceComputation.Window

namespace Checks

variable {P Q : Type} [Fintype P] [Fintype Q] [DecidableEq Q]
    (A : Checks P Q) (known : Bool) (b : ℕ)

open Detector (Queue slice slide stream rows changes band)

private theorem room {n : ℕ} (h : 0 < n) : n + 3 ≤ 2 ^ (n + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  clear h
  induction m with
  | zero => decide
  | succ m ih =>
    rw [pow_succ]
    exact le_trans (by omega) (Nat.mul_le_mul_right 2 ih)

theorem machine_area [DecidableEq P] (q : Nonempty P) :
    Fintype.card (A.Machine known b) ≤ 2 ^ ((6 * b + 12) * Fintype.card P + 2) := by
  let B := (6 * b + 11) * Fintype.card P
  have p := Fintype.card_pos_iff.mpr q
  have warm : Fintype.card (Fin (b + 2) × Queue Q b) ≤ 2 ^ B := by
    simp only [Queue, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun,
      show Fintype.card F2 = 2 from rfl, ← pow_mul]
    have l : b + 2 ≤ 2 ^ (b + 1) := Nat.lt_two_pow_self
    refine (Nat.mul_le_mul_right _ l).trans ?_
    rw [← pow_add]
    refine Nat.pow_le_pow_right (by decide) ?_
    unfold B
    nlinarith [Nat.mul_le_mul_left (b + 2) A.count]
  have done : Fintype.card (P → F2) ≤ 2 ^ B := by
    rw [Fintype.card_fun, show Fintype.card F2 = 2 from rfl]
    exact Nat.pow_le_pow_right (by decide) (by unfold B; nlinarith)
  unfold Machine
  rw [Fintype.card_sum, Fintype.card_sum]
  refine (Nat.add_le_add warm (Nat.add_le_add (A.active_room known b) done)).trans ?_
  calc
    _ = (Fintype.card P + 3) * 2 ^ (B + 1) := by
      change 2 ^ B + ((Fintype.card P + 2) * 2 ^ (B + 1) + 2 ^ B) = _
      rw [pow_succ]
      ring
    _ ≤ 2 ^ (Fintype.card P + 1) * 2 ^ (B + 1) := Nat.mul_le_mul_right _ (room p)
    _ = _ := by
      rw [← pow_add]
      exact congrArg (fun i : ℕ => 2 ^ i) (by unfold B; ring)

end Checks

end LatticeSurgery.Seam.Parallel.Initialization
