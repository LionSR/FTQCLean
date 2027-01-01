/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Bounds.LayerOptima

/-!
# Trading logarithmic redundancy for gates and depth

Measure length in bits. With `r ~ a log₂ n` and `a > 1`, the
coefficient for work per site is `3 a p / 2` where `H₂(p)=1/a`
and `p < 1/2`. At full width, add one for the depth coefficient.
The log and ceiling estimates also cover all intermediate lengths.
-/

open Filter Topology Real PauliReadout

noncomputable section

namespace StabCode

/-- Length of the address, before rounding to a whole bit. -/
def address (n : ℕ) : ℝ := log n / log 2

variable {α : Type*} {l : Filter α} {N R A : α → ℕ} {p a : ℝ}

theorem address_pos {n : ℕ} (hn : 1 < n) : 0 < address n :=
  div_pos (log_pos (by exact_mod_cast hn)) (log_pos (by norm_num))

private theorem address_band {n : ℕ} (hn : 0 < n) :
    address n ≤ Nat.clog 2 n ∧ (Nat.clog 2 n : ℝ) ≤ address n + 1 := by
  have hp : 0 < log 2 := log_pos (by norm_num)
  unfold address
  rw [div_le_iff₀ hp, ← log_pow]
  constructor
  · exact log_le_log (by positivity) (by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) n)
  have hh := log_le_log (show (0 : ℝ) < 2 ^ Nat.clog 2 n by positivity)
    (show (2 : ℝ) ^ Nat.clog 2 n ≤ 2 * n by exact_mod_cast (clog_small hn).le)
  rw [log_mul (by norm_num) (by positivity), log_pow] at hh
  field_simp
  linarith

/-- Rounding a binary logarithm to the next bit has negligible
relative cost. -/
theorem address_round (hn : Tendsto N l atTop) :
    Tendsto (fun i => (Nat.clog 2 (N i) : ℝ) / address (N i)) l (𝓝 1) := by
  have ht : Tendsto (fun i => address (N i)) l atTop :=
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)).atTop_div_const
      (log_pos (by norm_num))
  have hu := (ht.const_div_atTop 1).const_add 1
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [hn.eventually (eventually_gt_atTop 1)] with i hi
    exact (one_le_div (address_pos hi)).mpr (address_band (by omega)).1
  filter_upwards [hn.eventually (eventually_gt_atTop 1)] with i hi
  have hh := address_pos hi
  nth_rw 1 [← div_self hh.ne']
  rw [← add_div]
  exact div_le_div_of_nonneg_right (address_band (by omega)).2 hh.le

/-- The implicit fanout prefix still has coefficient one with
subpolynomially many checks. -/
theorem SmallChecks.height (h : SmallChecks l N R) :
    Tendsto (fun i => (copyHeight (N i) (R i) : ℝ) / address (N i)) l (𝓝 1) := by
  have hv := (h.small.add (h.bits.const_div_atTop (log 2))).const_sub 1
  rw [add_zero, sub_zero] at hv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hv (address_round h.blocks) ?_ ?_
  · filter_upwards [h.room, h.rows.eventually (eventually_gt_atTop 0),
      h.bits.eventually (eventually_gt_atTop 0)] with i hr hr' hn
    have h₀ : R i ≤ N i := by have := LayerWindow.enough hr; omega
    have h₁ : N i < (N i / R i + 1) * R i := (Nat.div_lt_iff_lt_mul hr').mp (by omega)
    have h₂ : N i ≤ 2 ^ copyHeight (N i) (R i) * 2 * R i := by
      refine h₁.le.trans (Nat.mul_le_mul_right _ ?_)
      have : N i / R i ≤ 2 ^ copyHeight (N i) (R i) := Nat.le_pow_clog (by decide) _
      have := Nat.div_pos h₀ hr'
      omega
    have hh := log_le_log (show (0 : ℝ) < N i by exact_mod_cast (hr'.trans_le h₀))
      (show (N i : ℝ) ≤ 2 ^ copyHeight (N i) (R i) * 2 * R i by exact_mod_cast h₂)
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by norm_num),
      log_pow] at hh
    unfold address
    rw [div_div_eq_mul_div]
    field_simp
    linarith
  filter_upwards [h.blocks.eventually (eventually_gt_atTop 1)] with i hi
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.clog_mono_right _ (Nat.div_le_self _ _)))
    (address_pos hi).le

theorem SmallChecks.copies (h : SmallChecks l N R) (ha : ∀ᶠ i in l, N i ≤ A i) :
    Tendsto (fun i => copiesPerRow (N i) (R i) (A i)) l atTop := by
  refine tendsto_atTop.2 fun m => ?_
  filter_upwards [h.room, ha, h.rows.eventually (eventually_ge_atTop (m + 1))]
    with i hr ha hm
  rw [copiesPerRow, min_eq_right ha, Nat.le_div_iff_mul_le (by omega)]
  have hv : (R i) ^ 2 ≤ (R i) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
  exact (Nat.mul_le_mul_right _ (show m ≤ R i by omega)).trans
    (by rw [← sq]; omega)

/-- **Full-width price at every fixed multiplier above one.**
Both the gate count and time are optimized over all eligible
codes, generating lists, choices of copies and schedules. -/
theorem LayerScale.address_limits (hn : Tendsto N l atTop) (ha : ∀ᶠ i in l, N i ≤ A i)
    (hr : Tendsto (fun i => R i / address (N i)) l (𝓝 a))
    (hc : 1 < a) (hp : 0 < p) (hp' : p < 1 / 2) (he : binEntropy p = log 2 / a) :
    Tendsto (fun i => (leastGates (N i) (N i - R i) (A i) : ℝ) / (N i * address (N i)))
      l (𝓝 (3 * a * p / 2)) ∧
    Tendsto (fun i => (leastDepth (N i) (N i - R i) (A i) : ℝ) / address (N i))
      l (𝓝 (1 + 3 * a * p / 2)) := by
  have ha₀ : 0 < a := by linarith
  have hs : LayerScale l N R (fun i => p * R i) := by
    apply logarithmic hn hp hp'
    rw [he]
    refine (tendsto_const_nhds.div hr ha₀.ne').congr' ?_
    filter_upwards [hn.eventually (eventually_gt_atTop 1)] with i hi
    rw [Pi.div_apply, div_div_eq_mul_div, address, mul_div_cancel₀ _ (log_pos (by norm_num)).ne']
  have ha' : ∀ᶠ i in l, R i ≤ A i :=
    (hs.room.and ha).mono fun _ hi => by have := LayerWindow.enough hi.1; omega
  have hg := (hs.static_limits ha').1.mul (hr.const_mul p)
  have ht := hs.height.add ((hs.time_limit (hs.copies ha)).mul (hr.const_mul p))
  rw [show (3 : ℝ) / 2 * (p * a) = 3 * a * p / 2 by ring] at hg ht
  have h₀ := hs.checks.eventually (eventually_gt_atTop 0)
  have h₁ := hs.sites.eventually (eventually_gt_atTop 0)
  constructor
  · refine hg.congr' ?_
    filter_upwards [h₀, h₁, hn.eventually (eventually_gt_atTop 1)] with i hi hi' hn
    have := address_pos hn
    field_simp
  refine ht.congr' ?_
  filter_upwards [ha, h₀, h₁, hn.eventually (eventually_gt_atTop 1)] with i ha hi hi' hn
  have := address_pos hn
  rw [depthWork, min_eq_right ha]
  field_simp
  ring

end StabCode
