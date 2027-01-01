/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Construction.Square
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Construction.Rectangles
import Mathlib.NumberTheory.SumFourSquares

/-!
# All sufficiently large payload increments on existing checks

Take one nearly maximal square. Lagrange's four-square theorem
applied to the remainder introduces at most four smaller
squares. Drop terms of order zero or one and pay the last
bounded amount using orders two, four and five. This gives an
exact payload with a square-root cost for its increment.
-/

open Finset Function

set_option synthInstance.maxSize 512

namespace Symp.Checks.TripartiteLatin

open PairedLatin

/-- A group of internal squares contributes `d` logical qubits,
using `h` heavy centers in total. -/
def Increment (d h : ℕ) : Prop :=
  ∃ j r, Component h 0 0 j r h ∧ j + r = d ∧ j ≤ h

namespace Increment

variable {m n h k : ℕ}

theorem empty : Increment 0 0 := ⟨0, 0, Component.empty, rfl, le_rfl⟩

theorem square (hn : 2 ≤ n) : Increment (n ^ 2 + 1) (3 * n) :=
  ⟨1, _, Component.square hn, by omega, by omega⟩

theorem add (a : Increment m h) (b : Increment n k) : Increment (m + n) (h + k) := by
  obtain ⟨_, _, ha, rfl, hx⟩ := a
  obtain ⟨_, _, hb, rfl, hy⟩ := b
  exact ⟨_, _, ha.add hb, by omega, by omega⟩

private theorem fives (a : ℕ) : Increment (5 * a) (6 * a) := by
  induction a with
  | zero => exact empty
  | succ a ih =>
    rw [Nat.mul_succ, Nat.mul_succ]
    exact ih.add (square (n := 2) (by decide))

/-- `5, 17, 26` together represent every integer from 39 on. -/
theorem small (hm : 39 ≤ m) : ∃ h, Increment m h ∧ 5 * h ≤ 6 * m := by
  have h₀ : Increment 17 12 := square (n := 4) (by decide)
  have h₁ : Increment 26 15 := square (n := 5) (by decide)
  have p (a b : ℕ) (hp : Increment a b) (hx : a ≤ m) (he : a % 5 = m % 5)
      (hh : 5 * b ≤ 6 * a) : ∃ h, Increment m h ∧ 5 * h ≤ 6 * m := by
    have hc := hp.add (fives ((m - a) / 5))
    rw [show a + 5 * ((m - a) / 5) = m by omega] at hc
    exact ⟨_, hc, by omega⟩
  rcases show m % 5 = 0 ∨ m % 5 = 1 ∨ m % 5 = 2 ∨ m % 5 = 3 ∨ m % 5 = 4 by omega with
    he | he | he | he | he
  · exact p _ _ empty (by omega) (by omega) (by decide)
  · exact p _ _ h₁ (by omega) (by omega) (by decide)
  · exact p _ _ h₀ (by omega) (by omega) (by decide)
  · exact p _ _ (h₀.add h₁) (by omega) (by omega) (by decide)
  exact p _ _ (h₀.add h₀) (by omega) (by omega) (by decide)

private theorem skip (q : ℕ) :
    ∃ d h, Increment d h ∧ d ≤ q ^ 2 + 1 ∧ q ^ 2 ≤ d + 1 ∧ h ≤ 3 * q := by
  by_cases hq : 2 ≤ q
  · exact ⟨_, _, square hq, le_rfl, by omega, le_rfl⟩
  exact ⟨_, _, empty, by omega, by nlinarith, by omega⟩

private theorem four (m : ℕ) :
    ∃ d h, Increment d h ∧ d ≤ m + 4 ∧ m ≤ d + 4 ∧ h ≤ 6 * m.sqrt + 3 := by
  obtain ⟨a, b, c, e, rfl⟩ := Nat.sum_four_squares m
  obtain ⟨_, _, ha, ha₁, ha₂, ha₃⟩ := skip a
  obtain ⟨_, _, hb, hb₁, hb₂, hb₃⟩ := skip b
  obtain ⟨_, _, hc, hc₁, hc₂, hc₃⟩ := skip c
  obtain ⟨_, _, he, he₁, he₂, he₃⟩ := skip e
  have hl : (a + b + c + e) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + e ^ 2) := by
    nlinarith only [sq_nonneg ((a : ℤ) - b), sq_nonneg ((c : ℤ) - e),
      sq_nonneg ((a : ℤ) + b - c - e)]
  have hu := Nat.lt_succ_sqrt' (a ^ 2 + b ^ 2 + c ^ 2 + e ^ 2)
  rw [Nat.succ_eq_add_one] at hu
  have hq : a + b + c + e < 2 * ((a ^ 2 + b ^ 2 + c ^ 2 + e ^ 2).sqrt + 1) := by
    by_contra! hn
    nlinarith only [hl, hu, Nat.pow_le_pow_left hn 2]
  exact ⟨_, _, ((ha.add hb).add hc).add he, by omega, by omega, by omega⟩

/-- Exact increment with a single square paying the leading term. -/
theorem cover (hm : 48 ≤ m) :
    ∃ h, Increment m h ∧ h ≤ 3 * m.sqrt + 6 * (2 * m.sqrt).sqrt + 59 := by
  let q := (m - 44).sqrt
  have hq : 2 ≤ q := Nat.le_sqrt.mpr (by omega)
  have hl : q ^ 2 ≤ m - 44 := Nat.sqrt_le' _
  have hu : m - 44 < (q + 1) ^ 2 := Nat.lt_succ_sqrt' _
  have ht : q ≤ m.sqrt := Nat.sqrt_le_sqrt (Nat.sub_le _ _)
  let r := m - 44 - q ^ 2
  have hr : r ≤ 2 * m.sqrt := by
    have : m - 44 ≤ q ^ 2 + 2 * q := by nlinarith
    unfold r
    omega
  obtain ⟨d, h, a, h₁, h₂, h₃⟩ := four r
  have hs : 39 ≤ m - (q ^ 2 + 1 + d) := by unfold r at *; omega
  obtain ⟨_, b, hb⟩ := small hs
  have hp := ((square hq).add a).add b
  rw [Nat.add_sub_of_le (by omega : q ^ 2 + 1 + d ≤ m)] at hp
  have := Nat.sqrt_le_sqrt hr
  exact ⟨_, hp, by unfold r at *; omega⟩

end Increment

end Symp.Checks.TripartiteLatin
