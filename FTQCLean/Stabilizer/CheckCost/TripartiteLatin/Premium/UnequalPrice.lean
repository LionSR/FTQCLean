/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Premium.FinePrice
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Panels.UnequalAssembly

/-!
# A thirty-second-root price correction at fixed savings

When the square-root demand is at least 4096, use the unequal
panel. For smaller inputs keep the previous construction. The
comparison holds pointwise at identical resource budgets.
-/

namespace Symp.Checks.TripartiteLatin

/-- Premium after the second rounding. -/
def unequalPrice (k t ρ : ℕ) :=
  if 4096 ≤ (batchArea k t ρ).sqrt then
    (23 * t + (batchArea k t ρ).sqrt + 60 * (span t ρ).sqrt.sqrt.sqrt.sqrt + 172 - 5 * ρ) / 3
  else finePrice k t ρ

variable {k t ρ : ℕ}

theorem unequalPrice_le (k t ρ : ℕ) : unequalPrice k t ρ ≤ finePrice k t ρ := by
  have := Nat.sqrt_le_self (span t ρ).sqrt.sqrt.sqrt
  unfold unequalPrice finePrice
  split <;> omega

/-- The saving is exact for the two explicit sufficient gate
budgets. Floor division causes no additional loss. -/
theorem unequalPrice_saving (ht : ρ ≤ t) (hu : 4096 ≤ (batchArea k t ρ).sqrt) :
    let p := (span t ρ).sqrt.sqrt.sqrt
    unequalPrice k t ρ + 20 * (p - p.sqrt) + 4 = finePrice k t ρ := by
  rw [unequalPrice, ite_eq_left hu, finePrice]
  have := Nat.sqrt_le_self (span t ρ).sqrt.sqrt.sqrt
  dsimp only
  omega

namespace Balanced

theorem unequal_of_translation {K b : ℕ} (f : Range K (span t ρ))
    (he : K + b ^ 2 + 4 * (ρ * b) = span t ρ ^ 2 + k + 2 * ρ)
    (hq : quota K (span t ρ) ≤ 6 * span t ρ)
    (hu : 7 * area K (span t ρ) = batchArea k t ρ)
    (ht : b + ρ = t) (hb : span t ρ = b + 3 * (ρ * b))
    (hv : 80 * (span t ρ).sqrt ≤ b) (hr : 64 * ρ ≤ b) :
    BatchDesign k b ρ (unequalPrice k t ρ) := by
  unfold unequalPrice
  split
  · rename_i hh
    rw [add_assoc _ _ 172]
    apply of_panels f he _ hu ht hb hv hr
    rw [← hu] at hh
    simpa only [add_assoc _ _ 172] using f.assemble_unequal hq hh
  exact of_translation f he hq hu ht hb hv hr

theorem unequal (p : Balanced k t ρ) :
    BatchDesign k (t - ρ) ρ (unequalPrice k t ρ) := by
  obtain ⟨K, f, he, hq, hu⟩ := p.aligned
  obtain ⟨ht, hb, hv⟩ := p.dimensions
  have := p.room
  exact unequal_of_translation f he hq hu ht hb (by omega) (by omega)

end Balanced

end Symp.Checks.TripartiteLatin
