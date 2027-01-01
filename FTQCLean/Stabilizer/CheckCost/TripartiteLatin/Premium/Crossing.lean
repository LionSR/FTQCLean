/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Premium.InverseScale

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

/-- The exclusion still holds if the circuit can raise its
premium by a lower-order amount. -/
theorem excluded_with {d : ℕ → ℕ} (ha : 3 / 14 < a)
    (hw : ∀ᶠ k in atTop, ∃ p, FastWindow k (trial e a k) p)
    (hd : Tendsto (fun k => (d k : ℝ) / correction k (e k)) atTop (𝓝 0)) :
    ∀ᶠ k in atTop, e k + d k < FastWindow.floorPrice k (trial e a k) := by
  have hp := h.price (f := fun k => FastWindow.floorPrice k (trial e a k)) (by linarith : 0 < a)
    (hw.mono fun _ ⟨_, w⟩ => w.ends.1)
  have hx : 1 < √(42 * a) / 3 - 0 := by
    rw [sub_zero, one_lt_div (by norm_num), Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    linarith
  filter_upwards [(hp.sub hd).eventually (lt_mem_nhds hx), h.positive] with k hh he
  rw [← sub_div, one_lt_div he] at hh
  unfold correction at hh
  have : (e k : ℝ) + d k < FastWindow.floorPrice k (trial e a k) := by linarith
  exact_mod_cast this

/-- Above the threshold even the necessary price is too high. -/
theorem excluded (ha : 3 / 14 < a)
    (hw : ∀ᶠ k in atTop, ∃ p, FastWindow k (trial e a k) p) :
    ∀ᶠ k in atTop, e k < FastWindow.floorPrice k (trial e a k) :=
  h.excluded_with (d := fun _ => 0) ha hw (by simp)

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

/-- Common squeeze for integer resource costs at both fixed
premium and fixed total gate count. -/
theorem cost_limit {f : ℕ → ℕ} {w : ℕ} (hw : 0 < w)
    (hl : ∀ a, 0 < a → a < 3 / 14 → ∀ᶠ k in atTop, f k ≤ w * (3 * k.sqrt - trial e a k))
    (hu : ∀ a, 3 / 14 < a → ∀ᶠ k in atTop, w * (3 * k.sqrt - trial e a k) ≤ f k) :
    Tendsto (fun k => (3 * (w : ℝ) * k.sqrt - f k) / savingsScale k (e k))
      atTop (𝓝 (3 * (w : ℝ) / 14)) := by
  let z := fun k : ℕ => 3 * (k.sqrt : ℝ) - f k / (w : ℝ)
  have h₁ (a : ℝ) (ha : 0 < a) (hb : a < 3 / 14) :
      ∀ᶠ k in atTop, (trial e a k : ℝ) ≤ z k := by
    filter_upwards [hl a ha hb, h.room ha] with k ht hk
    have hv : f k + w * trial e a k ≤ w * (3 * k.sqrt) := by
      have hh := Nat.add_le_add_left ht (w * trial e a k)
      rw [← mul_add, Nat.add_sub_of_le (by omega : trial e a k ≤ 3 * k.sqrt)] at hh
      rwa [add_comm] at hh
    have hx : (f k : ℝ) + w * (trial e a k : ℝ) ≤ w * (3 * (k.sqrt : ℝ)) :=
      by exact_mod_cast hv
    unfold z
    rw [le_sub_comm, div_le_iff₀ (by positivity)]
    linarith
  have h₂ (a : ℝ) (ha : 3 / 14 < a) : ∀ᶠ k in atTop, z k ≤ (trial e a k : ℝ) := by
    filter_upwards [hu a ha] with k ht
    rw [Nat.mul_sub] at ht
    have hx : (w : ℝ) * (3 * (k.sqrt : ℝ)) ≤ f k + w * (trial e a k : ℝ) :=
      by exact_mod_cast Nat.sub_le_iff_le_add.mp ht
    unfold z
    rw [sub_le_comm, le_div_iff₀ (by positivity)]
    linarith
  have hh := (h.squeeze h₁ h₂).const_mul (w : ℝ)
  rw [show (w : ℝ) * (3 / 14) = 3 * w / 14 by ring] at hh
  apply hh.congr
  intro k
  unfold z
  rw [← mul_div_assoc, mul_sub, mul_div_cancel₀ _ (by positivity : (w : ℝ) ≠ 0)]
  ring

theorem remove_floor {f : ℕ → ℕ} {w : ℕ}
    (hl : Tendsto (fun k => (3 * (w : ℝ) * k.sqrt - f k) / savingsScale k (e k))
      atTop (𝓝 (3 * (w : ℝ) / 14))) :
    Tendsto (fun k : ℕ => (3 * (w : ℝ) * √(k : ℝ) - f k) / savingsScale k (e k))
      atTop (𝓝 (3 * (w : ℝ) / 14)) := by
  have hu := hl.add (h.scale_tends.const_div_atTop (3 * w))
  rw [add_zero] at hu
  have hs := h.scale_tends.eventually (eventually_gt_atTop 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [hs] with k hk
    exact div_le_div_of_nonneg_right (sub_le_sub
      (mul_le_mul_of_nonneg_left Real.nat_sqrt_le_real_sqrt (by positivity)) le_rfl) hk.le
  filter_upwards [hs] with k hk
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ hk.le
  have hh := mul_le_mul_of_nonneg_left (Real.real_sqrt_le_nat_sqrt_succ (a := k))
    (by positivity : 0 ≤ 3 * (w : ℝ))
  linarith

end IntermediateBudget

end Symp.Checks.TripartiteLatin
