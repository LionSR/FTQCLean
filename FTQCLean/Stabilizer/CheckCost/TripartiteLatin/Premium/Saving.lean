/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Panels.BatchDesign
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Panels.Rebase
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Panels.Uniform
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Panels.Budget

/-!
# A simultaneous reduction of spare sites, controls and depth

Every full batch saves one unit of each resource after shrinking
the square by one. The balanced panel absorbs the payload even
when the number of batches grows with the side length.
-/

namespace Symp.Checks.TripartiteLatin

variable {k t ρ : ℕ}

theorem Saving.design (h : Saving k t ρ) :
    BatchDesign k (t - ρ) ρ (batchPrice k t ρ) := by
  obtain ⟨K, hK, he, hu⟩ := h.translate
  obtain ⟨x, l, W, f⟩ := hK.round
  obtain ⟨z, m, c, g, d, a⟩ := f.allocate
  obtain ⟨u, j, r, p, hg, ha, hj⟩ := a.fill
  obtain ⟨ht, hb, hv⟩ := h.dimensions
  obtain ⟨_, _, hp, _⟩ := hK.scale
  have hr := h.room
  have hm := a.count
  have hl := a.lists
  have hw := a.payload
  have hf := a.cost
  have hn := hK.tariff_bound
  rw [hu] at hf hn
  let w := W - ρ * (t - ρ)
  have hw' : w + ρ * (t - ρ) = W := by unfold w; omega
  unfold batchPrice
  apply (a.panel.add p).batches (w := w)
  all_goals first | omega | rw [mul_assoc 2 ρ]; omega

theorem Saving.checks (h : Saving k t ρ) :
    3 * (t - ρ) + 2 * ρ + 1 = 3 * t + 1 - ρ := by
  have := h.room
  omega

theorem Saving.work (h : Saving k t ρ) :
    StabCode.Work (k + (3 * t + 1 - ρ)) k 3
      (k + (3 * t + 1 - ρ) + 2 * k + batchPrice k t ρ) := by
  rw [← h.checks]
  exact h.design.work

/-- The normal range includes every point between successive squares. -/
theorem Saving.at_floor (hp : 1 ≤ ρ) (ht : 65536 * (ρ + 1) ≤ k.sqrt) :
    Saving k k.sqrt ρ :=
  ⟨exact_range (by omega), hp, ht⟩

/-- Near the next square three batches preserve the original
deadline and reach the balanced price there too. -/
theorem Saving.at_next (ht : 262144 ≤ k.sqrt) (hk : 3 * k.sqrt ^ 2 + 4 * k.sqrt ≤ 3 * k) :
    Saving k (k.sqrt + 1) 3 := by
  have : k < (k.sqrt + 1) ^ 2 := Nat.lt_succ_sqrt' k
  exact ⟨⟨by omega, by nlinarith only [hk], by omega⟩, by decide, by omega⟩

end Symp.Checks.TripartiteLatin
