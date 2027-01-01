/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Panels.Assembly
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Panels.BatchDesign
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Panels.Rebase

/-!
# A sixteenth-root rounding cost at fixed savings

The correction from the balanced panel is bounded by
`20⌊B^(1/8)⌋ + 62` gates with effective width `B=(1+3ρ)(t-ρ)`.
The bound covers all positive savings in the batch range and
the first third of the interval between squares at zero saving.
-/

namespace Symp.Checks.TripartiteLatin

/-- Premium with the partial shifts and both integer corrections. -/
def finePrice (k t ρ : ℕ) :=
  (23 * t + (batchArea k t ρ).sqrt + 60 * (span t ρ).sqrt.sqrt.sqrt + 184 - 5 * ρ) / 3

/-- `ρ=0` uses a balanced panel on the original square.
For `ρ>0` the translation always lands in the balanced region. -/
structure Balanced (k t ρ : ℕ) : Prop extends Range k t where
  room : 65536 * (ρ + 1) ≤ t
  original : ρ = 0 → quota k t ≤ 6 * t

namespace Balanced

variable {k t ρ : ℕ} (h : Balanced k t ρ)
include h

theorem checks : 3 * (t - ρ) + 2 * ρ + 1 = 3 * t + 1 - ρ := by
  have := h.room
  omega

theorem dimensions :
    t - ρ + ρ = t ∧ span t ρ = t - ρ + 3 * (ρ * (t - ρ)) ∧
    128 * (span t ρ).sqrt ≤ t - ρ := by
  rcases Nat.eq_zero_or_pos ρ with rfl | hp
  · have := h.scale.2.2.2
    simp [span]
    omega
  exact Saving.dimensions ⟨h.toRange, hp, h.room⟩

theorem aligned :
    let b := t - ρ
    let B := span t ρ
    ∃ K, Range K B ∧ K + b ^ 2 + 4 * (ρ * b) = B ^ 2 + k + 2 * ρ ∧
      quota K B ≤ 6 * B ∧ 7 * area K B = batchArea k t ρ := by
  rcases Nat.eq_zero_or_pos ρ with rfl | hp
  · simp only [span, mul_zero, add_zero, tsub_zero, one_mul, zero_mul]
    refine ⟨k, h.toRange, add_comm _ _, h.original rfl, ?_⟩
    obtain ⟨hq, hf, _⟩ := h.eqns
    unfold batchArea
    simp only [mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0)]
    omega
  exact Saving.aligned ⟨h.toRange, hp, h.room⟩

omit h in
/-- Convert a balanced allocation made on the translated
board into the original clock and gate budget. -/
theorem of_panels {K b c : ℕ} (f : Range K (span t ρ))
    (he : K + b ^ 2 + 4 * (ρ * b) = span t ρ ^ 2 + k + 2 * ρ)
    (panels : ∃ x W H J U P, Component H x W J U P ∧ span t ρ + x = 3 * W ∧
      K + 2 * W = span t ρ ^ 2 + J + U ∧ H + 2 * x ≤ 6 * (span t ρ).sqrt ∧ J ≤ 7 ∧
      3 * P ≤ x + 9 * J + (7 * area K (span t ρ)).sqrt + c)
    (hu : 7 * area K (span t ρ) = batchArea k t ρ)
    (ht : b + ρ = t) (hb : span t ρ = b + 3 * (ρ * b))
    (hv : 80 * (span t ρ).sqrt ≤ b) (hr : 64 * ρ ≤ b) :
    BatchDesign k b ρ ((23 * t + (batchArea k t ρ).sqrt + c - 5 * ρ) / 3) := by
  obtain ⟨x, W, H, J, U, P, m, hl, hw, hs, hj, hp⟩ := panels
  have hh := f.scale.1
  rw [hu] at hp
  let w := W - ρ * b
  have hw' : w + ρ * b = W := by unfold w; omega
  apply m.batches (w := w)
  all_goals first | omega | rw [mul_assoc 2 ρ]; omega

omit h in
theorem of_translation {K b : ℕ} (f : Range K (span t ρ))
    (he : K + b ^ 2 + 4 * (ρ * b) = span t ρ ^ 2 + k + 2 * ρ)
    (hq : quota K (span t ρ) ≤ 6 * span t ρ)
    (hu : 7 * area K (span t ρ) = batchArea k t ρ)
    (ht : b + ρ = t) (hb : span t ρ = b + 3 * (ρ * b))
    (hv : 80 * (span t ρ).sqrt ≤ b) (hr : 64 * ρ ≤ b) :
    BatchDesign k b ρ (finePrice k t ρ) := by
  rw [finePrice, add_assoc _ _ 184]
  apply of_panels f he _ hu ht hb hv hr
  simpa only [add_assoc _ _ 184] using f.assemble hq

theorem design : BatchDesign k (t - ρ) ρ (finePrice k t ρ) := by
  obtain ⟨K, f, he, hq, hu⟩ := h.aligned
  obtain ⟨ht, hb, hv⟩ := h.dimensions
  have hr := h.room
  exact of_translation f he hq hu ht hb (by omega) (by omega)

/-- The new budget is always strictly smaller, with no change
in the three resource limits. -/
theorem improves : finePrice k t ρ < batchPrice k t ρ := by
  obtain ⟨_, f, _⟩ := h.aligned
  have hs := f.scale.2.1
  have := Nat.sqrt_le_self (span t ρ).sqrt.sqrt
  unfold finePrice batchPrice
  omega

end Balanced

end Symp.Checks.TripartiteLatin
