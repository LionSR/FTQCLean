/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Premium.Tariff
import Mathlib.Tactic.Ring

/-!
# Reducing the board width while preserving the panel calculation

Start at a width `t` and save `ρ` checks. Shrink the square to
`b = t-ρ` and add `ρ` batches. Its lists have the length of lists
on the larger, fictitious square `B = (1+3ρ)b`. Translating the
payload gives the same allocation problem there, always in the
range in which the panel can attain the balanced price.
-/

namespace Symp.Checks.TripartiteLatin

/-- The working width for the division of the two lists. -/
def span (t ρ : ℕ) := (1 + 3 * ρ) * (t - ρ)

/-- The squared leading correction after saving `ρ` layers. -/
def batchArea (k t ρ : ℕ) :=
  63 * k + (56 + 42 * ρ) * t + 21 * ρ ^ 2 + 70 * ρ - 63 * t ^ 2

/-- Sufficient premium at length `k + 3t + 1 - ρ`. -/
def batchPrice (k t ρ : ℕ) :=
  (23 * t + (batchArea k t ρ).sqrt - 5 * ρ) / 3 + 24 * (span t ρ).sqrt.sqrt + 129

structure Saving (k t ρ : ℕ) : Prop extends Range k t where
  positive : 1 ≤ ρ
  room : 65536 * (ρ + 1) ≤ t

namespace Saving

variable {k t ρ : ℕ} (h : Saving k t ρ)
include h

theorem dimensions :
    t - ρ + ρ = t ∧ span t ρ = t - ρ + 3 * (ρ * (t - ρ)) ∧
    128 * (span t ρ).sqrt ≤ t - ρ := by
  have hr := h.room
  have hx : 16384 * (1 + 3 * ρ) ≤ t - ρ := by omega
  refine ⟨by omega, by simp [span, add_mul, mul_assoc], ?_⟩
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _)
  rw [mul_pow]
  have he : 16384 * span t ρ ≤ (t - ρ) ^ 2 := by
    rw [span, ← mul_assoc, sq]
    exact Nat.mul_le_mul_right _ hx
  exact (Nat.mul_le_mul_left _ (Nat.sqrt_le' _)).trans he

/-- Translate the payload. The number of edges used for internal
triangles stays unchanged under this transformation. -/
theorem aligned :
    let b := t - ρ
    let B := span t ρ
    ∃ K, Range K B ∧ K + b ^ 2 + 4 * (ρ * b) = B ^ 2 + k + 2 * ρ ∧
      quota K B ≤ 6 * B ∧ 7 * area K B = batchArea k t ρ := by
  intro b B
  have hp := h.positive
  have hs : b + ρ = t := h.dimensions.1
  have hb : B = b + 3 * (ρ * b) := h.dimensions.2.1
  have hl : 65536 + 16 * ρ ≤ b := by have := h.room; omega
  have ht : 65536 ≤ B := by omega
  have he : t ^ 2 = b ^ 2 + 2 * (ρ * b) + ρ ^ 2 := by rw [← hs]; ring
  have hu : ρ ^ 2 + 12 * ρ ≤ ρ * b := by
    nlinarith only [Nat.mul_le_mul_left ρ (show ρ + 12 ≤ b by omega)]
  have hv : b ≤ ρ * b := Nat.le_mul_of_pos_left _ hp
  have hw : 3 * b ^ 2 + 12 * (ρ * b) ≤ 3 * k + 6 * ρ + 2 * B + 1 := by
    have := h.lower
    omega
  let K := B ^ 2 + k + 2 * ρ - b ^ 2 - 4 * (ρ * b)
  have hk : K + b ^ 2 + 4 * (ρ * b) = B ^ 2 + k + 2 * ρ := by
    have := Nat.le_self_pow (by decide : 2 ≠ 0) B
    unfold K
    omega
  have hh : 3 * K + 4 * B ≤ 3 * B ^ 2 + 6 * B := by have := h.upper; omega
  have f : Range K B := ⟨ht, by omega, by omega⟩
  refine ⟨K, f, hk, ?_⟩
  obtain ⟨hq, hf, _⟩ := f.eqns
  refine ⟨by omega, ?_⟩
  unfold batchArea
  rw [add_mul 56, mul_assoc 42, show ρ * t = ρ * b + ρ ^ 2 by rw [← hs, mul_add, sq]]
  omega

theorem translate :
    let b := t - ρ
    let B := span t ρ
    ∃ K, Range K B ∧ K + b ^ 2 + 4 * (ρ * b) = B ^ 2 + k + 2 * ρ ∧
      tariff K B = (batchArea k t ρ).sqrt := by
  obtain ⟨K, f, hk, hq, he⟩ := h.aligned
  refine ⟨K, f, hk, ?_⟩
  rw [tariff, ite_eq_left hq, he]

end Saving

end Symp.Checks.TripartiteLatin
