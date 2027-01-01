/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Panels.Offset
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Premium.FineWindow

/-!
# Fewer batches at the same deadline

At each saving `ρ` use the offset to reduce the number
of batches from `ρ` to about `ρ/7`. The new choice is
admissible even when the reference width is too small to
meet the original hypothesis on the payload.
-/

open StabCode.Work

namespace Symp.Checks.TripartiteLatin

/-- Premium at the smaller batch count, with the same
total number of checks. -/
def reducedPrice (k ρ : ℕ) :=
  let j := offset k.sqrt ρ
  finePrice k (k.sqrt - j) (ρ - 3 * j)

namespace Offset

variable {k t ρ j r b : ℕ} (h : Offset t ρ j r b)
include h

theorem translate (hl : t ^ 2 ≤ k) (hu : k ≤ t ^ 2 + 2 * t) :
    let B := span (t - j) r
    ∃ K, Range K B ∧ K + b ^ 2 + 4 * (r * b) = B ^ 2 + k + 2 * r ∧
      quota K B ≤ 6 * B ∧ 7 * area K B = batchArea k (t - j) r := by
  intro B
  have hb : B = b + 3 * (r * b) := h.dimensions.1
  have hs := h.room_left
  have ht : 65536 ≤ B := by omega
  have he : t ^ 2 = b ^ 2 + 2 * (r * b) + 2 * (j * b) + (r + j) ^ 2 := by
    rw [← h.board]
    ring
  have hw : 3 * b ^ 2 + 12 * (r * b) ≤ 3 * k + 6 * r + 2 * B := by omega
  let K := B ^ 2 + k + 2 * r - b ^ 2 - 4 * (r * b)
  have hk : K + b ^ 2 + 4 * (r * b) = B ^ 2 + k + 2 * r := by
    have := Nat.le_self_pow (by decide : 2 ≠ 0) B
    unfold K
    omega
  have hc := h.capacity
  rw [mul_assoc 6 j, mul_assoc 12] at hc
  have hh : 3 * K ≤ 3 * B ^ 2 + 2 * B := by omega
  have f : Range K B := ⟨ht, by omega, by omega⟩
  obtain ⟨hq, hf, _⟩ := f.eqns
  refine ⟨K, f, hk, by omega, ?_⟩
  have ht' : t - j = b + r := by have := h.board; omega
  rw [batchArea, ht']
  have h₁ : (b + r) ^ 2 = b ^ 2 + 2 * (r * b) + r ^ 2 := by ring
  rw [h₁, add_mul 56, mul_assoc 42, show r * (b + r) = r * b + r ^ 2 by ring]
  omega

theorem design (hl : t ^ 2 ≤ k) (hu : k ≤ t ^ 2 + 2 * t) :
    BatchDesign k b r (finePrice k (t - j) r) := by
  obtain ⟨_, f, he, hq, ha⟩ := h.translate hl hu
  obtain ⟨hb, hv⟩ := h.dimensions
  have := h.board
  have := h.batches
  have := h.room_left
  exact Balanced.of_translation f he hq ha (by omega) hb hv (by omega)

omit h

variable (f : Offset k.sqrt ρ j r b)
include f

/-- Exact change of area relative to the previous translation. -/
theorem area :
    batchArea k (k.sqrt - j) r + 168 * ρ * j + 266 * j =
      batchArea k k.sqrt ρ + 252 * j ^ 2 := by
  have hn : (k.sqrt - j) ^ 2 + 2 * k.sqrt * j = k.sqrt ^ 2 + j ^ 2 := by
    have hh : k.sqrt - j + j = k.sqrt := Nat.sub_add_cancel (by have := f.board; omega)
    nlinarith only [congrArg (· ^ 2) hh, congrArg (· * j) hh]
  have hl := (Nat.pow_le_pow_left (Nat.sub_le k.sqrt j) 2).trans (Nat.sqrt_le' k)
  have h₁ : 63 * (k.sqrt - j) ^ 2 ≤ 63 * k + (56 + 42 * r) * (k.sqrt - j) +
      21 * r ^ 2 + 70 * r := by omega
  have h₂ : 63 * k.sqrt ^ 2 ≤ 63 * k + (56 + 42 * ρ) * k.sqrt +
      21 * ρ ^ 2 + 70 * ρ := by have := Nat.sqrt_le' k; omega
  have he : k.sqrt - j + j = k.sqrt := Nat.sub_add_cancel (by have := f.board; omega)
  have hs := Nat.sub_add_cancel h₁
  have ht := Nat.sub_add_cancel h₂
  unfold batchArea
  rw [← f.batches] at ht ⊢
  nlinarith only [hs, ht, hn, he, congrArg (r * ·) he]

theorem smaller : batchArea k (k.sqrt - j) r ≤ batchArea k k.sqrt ρ := by
  nlinarith only [f.area, congrArg (· * j) f.batches, Nat.zero_le j, Nat.zero_le (j ^ 2),
    Nat.zero_le (r * j)]

theorem near_demand :
    batchArea k (k.sqrt - j) r ≤ peakDemand k ρ + 154 * ρ := by
  have hh : ρ ≤ 4 * j + 4 := by
    have := f.batches
    have := f.near
    have := small f.room
    omega
  have h₁ : ρ ≤ 6 * j + 4 := by omega
  have h₂ : 2 * j ≤ ρ := by have := f.batches; omega
  have ht := mul_nonneg (show 0 ≤ (ρ : ℤ) - 2 * j by omega)
    (show 0 ≤ 6 * (j : ℤ) + 4 - ρ by omega)
  nlinarith only [ht, f.area, FineWindow.area k ρ, Nat.zero_le j]

end Offset

end Symp.Checks.TripartiteLatin
