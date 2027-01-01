/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.TotalGates.Length
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Premium.Crossing

/-!
# How much premium can a shorter register recover?

Give every competitor `3k + 3⌊√k⌋ + e` gates. A circuit with
fewer than `3⌊√k⌋` spare sites gets to use more premium.
The two-site count makes this increase negligible compared
with the surcharge `g = e - (23/3)√k` throughout the intermediate
regime. The estimates hold uniformly over competing lengths.
-/

open Filter Real Topology StabCode.Work

namespace Symp.Checks.TripartiteLatin

/-- Use the same total gate count at every length. -/
def fixedGates (k e : ℕ) := 3 * k + 3 * k.sqrt + e

namespace IntermediateBudget

private def offBound (k e : ℕ) := 4 * (3 * e - 23 * k.sqrt) + 1650

/-- An upper bound on the number of gates recovered by
shortening the register below `k+3⌊√k⌋`. -/
def shortening (k e : ℕ) :=
  (offBound k e ^ 2 + 264 * k.sqrt) / (5 * k.sqrt)

variable {e : ℕ → ℕ} (h : IntermediateBudget e)
include h

theorem correction_tends : Tendsto (fun k => correction k (e k)) atTop atTop := by
  have ht : Tendsto (fun k : ℕ => √√(k : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  apply (h.above.atTop_mul_atTop₀ ht).congr'
  filter_upwards [eventually_gt_atTop 0] with k hk
  exact div_mul_cancel₀ _ (by positivity)

private theorem off_ratio :
    Tendsto (fun k => (offBound k (e k) : ℝ) / correction k (e k)) atTop (𝓝 12) := by
  have hu := (h.correction_tends.const_div_atTop 1742).const_add 12
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [h.positive] with k hk
    have hl : 12 * (e k : ℝ) + 1650 ≤ offBound k (e k) + 92 * (k.sqrt : ℝ) := by
      exact_mod_cast (show 12 * e k + 1650 ≤ offBound k (e k) + 92 * k.sqrt by
        unfold offBound; omega)
    rw [le_div_iff₀ hk, correction]
    linarith only [hl, Real.nat_sqrt_le_real_sqrt (a := k)]
  filter_upwards [h.positive] with k hk
  have hd : 23 * (k.sqrt : ℝ) ≤ 3 * (e k : ℝ) := by
    unfold correction at hk
    linarith only [hk, Real.nat_sqrt_le_real_sqrt (a := k)]
  have hh : (offBound k (e k) : ℝ) + 92 * (k.sqrt : ℝ) = 12 * (e k : ℝ) + 1650 := by
    have : 23 * k.sqrt ≤ 3 * e k := by exact_mod_cast hd
    exact_mod_cast (show offBound k (e k) + 92 * k.sqrt = 12 * e k + 1650 by
      unfold offBound; omega)
  rw [div_le_iff₀ hk, add_mul, div_mul_cancel₀ _ hk.ne', correction]
  linarith only [hh, Real.real_sqrt_le_nat_sqrt_succ (a := k)]

private theorem off_small :
    Tendsto (fun k => (offBound k (e k) : ℝ) / k.sqrt) atTop (𝓝 0) := by
  have hh := (h.off_ratio.mul h.below).div FastWindow.floor_ratio one_ne_zero
  rw [mul_zero, zero_div] at hh
  apply hh.congr'
  filter_upwards [h.positive, eventually_gt_atTop 0] with k he hk
  rw [Pi.div_apply, ← mul_div_assoc, div_mul_cancel₀ _ he.ne']
  field_simp

theorem shortening_small :
    Tendsto (fun k => (shortening k (e k) : ℝ) / correction k (e k)) atTop (𝓝 0) := by
  have hu := (h.off_ratio.mul h.off_small).add (h.correction_tends.const_div_atTop 264)
  rw [mul_zero, add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [h.positive] with k hk
    exact div_nonneg (by positivity) hk.le
  filter_upwards [h.positive, FastWindow.root_tends.eventually (eventually_gt_atTop 0)]
    with k he hk
  have hl : shortening k (e k) * k.sqrt ≤ offBound k (e k) ^ 2 + 264 * k.sqrt :=
    (Nat.mul_le_mul_left _ (by omega : k.sqrt ≤ 5 * k.sqrt)).trans (Nat.div_mul_le_self _ _)
  have ht : (shortening k (e k) : ℝ) * k.sqrt ≤ (offBound k (e k) : ℝ) ^ 2 + 264 * k.sqrt :=
    by exact_mod_cast hl
  field_simp
  linarith only [ht]

/-- A fixed total gate count gives a uniform upper bound on
the effective premium, even when the length is chosen freely. -/
theorem effective_price :
    ∀ᶠ k in atTop, ∀ {n}, StabCode.Work n k 3 (fixedGates k (e k)) →
      fixedGates k (e k) ≤ n + 2 * k + (e k + shortening k (e k)) := by
  filter_upwards [FastWindow.eventually_room h.off_small] with k hk
  intro n hw
  have ht := (Nat.mul_le_mul_right _ (by decide : 8 ≤ 65536)).trans hk
  clear hk
  unfold offBound at ht
  have hsize : 8 * ((3 * e k - 23 * k.sqrt) + 1038) ≤ k.sqrt := by
    exact (Nat.mul_le_mul_left 8 (by omega : 3 * e k - 23 * k.sqrt + 1038 ≤
      4 * (3 * e k - 23 * k.sqrt) + 1650 + 2)).trans ht
  have hp := hw.total_length (d := 3 * k.sqrt + e k) (D := 3 * e k - 23 * k.sqrt)
    (by unfold fixedGates; omega) (by omega) hsize
  have hs : 3 * k.sqrt - (n - k) ≤ shortening k (e k) := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < 5 * k.sqrt)).mpr
    rwa [mul_comm]
  obtain ⟨S, _, _, _, hl, _⟩ := hw
  have hr := S.rank_add_numLogical
  rw [Fintype.card_fin] at hr
  unfold fixedGates
  omega

end IntermediateBudget

end Symp.Checks.TripartiteLatin
