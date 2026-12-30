/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.TripartiteLatin.InverseScale

/-!
# The inverse threshold for growing savings

Prices on either side of `3/14` eventually lie strictly on
opposite sides of the gate budget. This gives a squeeze test
for the number of layers, controls or spare sites saved.
-/

open Filter Real Topology StabCode.Work

namespace Symp.Checks.TripartiteLatin

namespace FastWindow

/-- The least premium allowed by the lower inequality. -/
def floorPrice (k m : ℕ) :=
  (23 * k.sqrt + (fastDemand k m - 1).sqrt + 3 - (58 + 10 * m)) / 3

theorem floorPrice_le {k m e : ℕ} :
    floorPrice k m ≤ e ↔ 23 * k.sqrt + (fastDemand k m - 1).sqrt + 1 ≤ 3 * e + 58 + 10 * m := by
  unfold floorPrice
  omega

theorem ends {k m e : ℕ} (h : FastWindow k m e) :
    FastWindow k m (floorPrice k m) ∧ FastWindow k m (batchPrice k k.sqrt (m + 1)) := by
  have := h.lower
  have hu := h.upper
  exact ⟨⟨floorPrice_le.mp le_rfl, (floorPrice_le.mpr h.lower).trans hu⟩, ⟨by omega, le_rfl⟩⟩

end FastWindow

namespace IntermediateBudget

variable {e : ℕ → ℕ} {a : ℝ} (h : IntermediateBudget e)
include h

/-- Below the threshold even the explicit price fits. -/
theorem affordable (ha : 0 < a) (hu : a < 3 / 14)
    (hw : ∀ᶠ k in atTop, ∃ p, FastWindow k (trial e a k) p) :
    ∀ᶠ k in atTop, batchPrice k k.sqrt (trial e a k + 1) < e k := by
  have hp := h.price (f := fun k => batchPrice k k.sqrt (trial e a k + 1)) ha
    (hw.mono fun _ ⟨_, w⟩ => w.ends.2)
  have hx : √(42 * a) / 3 < 1 := by
    rw [div_lt_one (by norm_num), Real.sqrt_lt' (by norm_num)]
    linarith
  filter_upwards [hp.eventually (gt_mem_nhds hx), h.positive] with k hh he
  have hc := (div_lt_one he).mp hh
  unfold correction at hc
  exact_mod_cast (sub_lt_sub_iff_right _).mp hc

/-- Above the threshold even the necessary price is too high. -/
theorem excluded (ha : 3 / 14 < a)
    (hw : ∀ᶠ k in atTop, ∃ p, FastWindow k (trial e a k) p) :
    ∀ᶠ k in atTop, e k < FastWindow.floorPrice k (trial e a k) := by
  have hp := h.price (f := fun k => FastWindow.floorPrice k (trial e a k)) (by linarith : 0 < a)
    (hw.mono fun _ ⟨_, w⟩ => w.ends.1)
  have hx : 1 < √(42 * a) / 3 := by
    rw [one_lt_div (by norm_num), Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    linarith
  filter_upwards [hp.eventually (lt_mem_nhds hx), h.positive] with k hh he
  have hc := (one_lt_div he).mp hh
  unfold correction at hc
  exact_mod_cast (sub_lt_sub_iff_right _).mp hc

/-- Any saving that eventually dominates each trial below
the threshold and falls below each trial above it has the
same sharp asymptotic. -/
theorem squeeze {z : ℕ → ℝ}
    (hl : ∀ a : ℝ, 0 < a → a < 3 / 14 → ∀ᶠ k in atTop, (trial e a k : ℝ) ≤ z k)
    (hu : ∀ a : ℝ, 3 / 14 < a → ∀ᶠ k in atTop, z k ≤ (trial e a k : ℝ)) :
    Tendsto (fun k => z k / savingsScale k (e k)) atTop (𝓝 (3 / 14)) := by
  have hs := h.scale_tends.eventually (eventually_gt_atTop 0)
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨a, ha, ha'⟩ := exists_between (max_lt hb (by norm_num : (0 : ℝ) < 3 / 14))
    obtain ⟨hba, hp⟩ := max_lt_iff.mp ha
    filter_upwards [hs, hl a hp ha', (h.trial_ratio hp).eventually (lt_mem_nhds hba)]
      with k hk ht hh
    exact hh.trans_le (div_le_div_of_nonneg_right ht hk.le)
  intro b hb
  obtain ⟨a, ha, ha'⟩ := exists_between hb
  have hp : 0 < a := by linarith
  filter_upwards [hs, hu a ha, (h.trial_ratio hp).eventually (gt_mem_nhds ha')] with k hk ht hh
  exact (div_le_div_of_nonneg_right ht hk.le).trans_lt hh

end IntermediateBudget

end Symp.Checks.TripartiteLatin
