/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.LatinSquare.TrimBudget

/-!
# Sizing the disjoint squares at a fixed deadline

Use as many full squares as the payload allows, then at most
two smaller squares for the remainder. The number of full blocks
is unbounded. All use the same three batches, hence the same
deadline. Both redundancy and excess incidence work have order
at most `√k + k/T`.
-/

namespace StabCode.Batched

variable {k l R P e u w b T : ℕ}

theorem Fits.repeat_add (h : Fits k w R e) (h' : Fits l w P u) (m : ℕ) :
    Fits (m * k + l) w (m * R + P) (m * e + u) := by
  induction m with
  | zero => simpa using h'
  | succ m ih =>
    simpa only [Nat.succ_mul, add_assoc, add_left_comm, add_comm] using h.add ih

/-- A full block with its three simultaneous costs. -/
theorem Fits.full (b : ℕ) :
    Fits (b * (b + 1)) (b + 4) (3 * b + 5) (8 * b + 10) := by
  apply trim (b := b + 2) (by omega) <;> linarith

/-- Exact floor and remainder budgets. -/
theorem Fits.fill (k : ℕ) (hb : 1 ≤ b) :
    let m := k / (b * (b + 1))
    let t := (k % (b * (b + 1))).sqrt
    Fits k (b + 4) (m * (3 * b + 5) + (3 * t + 5 * (2 * t).sqrt + 14))
      (m * (8 * b + 10) + (8 * t + 12 * (2 * t).sqrt + 30)) := by
  let p := b * (b + 1)
  have ht : (k % p).sqrt ≤ b := by
    have h : k % p < (b + 1) * (b + 1) :=
      (Nat.mod_lt _ (by unfold p; positivity : 0 < p)).trans_le
        (Nat.mul_le_mul_right _ (Nat.le_succ _))
    exact Nat.le_of_lt_succ (Nat.sqrt_lt.mpr h)
  have hh := (full b).repeat_add
    ((trim_two (k % p)).mono (Nat.add_le_add_right ht 4) le_rfl le_rfl) (k / p)
  rw [show k / p * (b * (b + 1)) + k % p = k from Nat.div_add_mod' k p] at hh
  exact hh

/-- Leading bounds for the complete blocks, without rounding
the number of blocks up. -/
private theorem bulk (hT : 18 ≤ T) (k : ℕ) :
    let b := T / 3 - 4
    let m := k / (b * (b + 1))
    m * (3 * b + 5) ≤ 9 * k / (T - 17) ∧ m * (8 * b + 10) ≤ 24 * k / (T - 17) := by
  let b := T / 3 - 4
  let m := k / (b * (b + 1))
  have hb : 2 ≤ b := by unfold b; omega
  have hx : T - 17 + 3 ≤ 3 * b := by unfold b; omega
  have hp : m * (b * (b + 1)) ≤ k := Nat.div_mul_le_self _ _
  have hr : (3 * b + 5) * (T - 17) ≤ 9 * (b * (b + 1)) := by
    linarith [Nat.mul_le_mul_left (3 * b + 5) hx]
  have he : (8 * b + 10) * (T - 17) ≤ 24 * (b * (b + 1)) := by
    linarith [Nat.mul_le_mul_left (8 * b + 10) hx]
  dsimp only
  constructor
  · rw [Nat.le_div_iff_mul_le (by omega), mul_assoc]
    exact (Nat.mul_le_mul_left m hr).trans (by rw [mul_left_comm]; gcongr)
  rw [Nat.le_div_iff_mul_le (by omega), mul_assoc]
  exact (Nat.mul_le_mul_left m he).trans (by rw [mul_left_comm]; gcongr)

/-- Redundancy sufficient at this deadline. -/
def space (k T : ℕ) :=
  9 * k / (T - 17) + (3 * k.sqrt + 5 * (2 * k.sqrt).sqrt + 14)

/-- Excess over `n+2k` sufficient at this deadline. -/
def overhead (k T : ℕ) :=
  24 * k / (T - 17) + (8 * k.sqrt + 12 * (2 * k.sqrt).sqrt + 30)

/-- **All deadlines of at least eighteen layers.** The estimate
uses a simple envelope. At individual deadlines `Fits.fill`
gives the tighter budget with the actual remainder. -/
theorem Fits.deadline (k : ℕ) (hT : 18 ≤ T) :
    Fits k (T / 3) (space k T) (overhead k T) := by
  let b := T / 3 - 4
  have hh := fill k (show 1 ≤ b by unfold b; omega)
  have h₁ := Nat.sqrt_le_sqrt (Nat.mod_le k (b * (b + 1)))
  have h₂ := Nat.sqrt_le_sqrt (Nat.mul_le_mul_left 2 h₁)
  obtain ⟨hr, he⟩ := bulk hT k
  refine hh.mono (by unfold b; omega) (Nat.add_le_add hr ?_) (Nat.add_le_add he ?_) <;> omega

end StabCode.Batched
