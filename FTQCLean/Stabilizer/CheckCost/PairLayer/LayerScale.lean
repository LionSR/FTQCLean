/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.PairLayer.LayerWindow
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# An asymptotically sharp syndrome-weight scale

A sufficient condition is a crossing of the entropy of the
proposed layers through the log block length. Only strict bounds
on the two sides of the crossing are needed. The conclusion
retains the simultaneous row and site guarantee.
-/

open Filter Real Topology

namespace StabCode

variable {α : Type*} {l : Filter α} {N R : α → ℕ} {X : α → ℝ}

/-- Subpolynomial check count. -/
structure SmallChecks (l : Filter α) (N R : α → ℕ) : Prop where
  blocks : Tendsto N l atTop
  rows : Tendsto R l atTop
  small : Tendsto (fun i => log (R i) / log (N i)) l (𝓝 0)

namespace SmallChecks

theorem sites (h : SmallChecks l N R) : Tendsto (fun i => (N i : ℝ)) l atTop :=
  tendsto_natCast_atTop_atTop.comp h.blocks

theorem checks (h : SmallChecks l N R) : Tendsto (fun i => (R i : ℝ)) l atTop :=
  tendsto_natCast_atTop_atTop.comp h.rows

theorem bits (h : SmallChecks l N R) : Tendsto (fun i => log (N i)) l atTop :=
  tendsto_log_atTop.comp h.sites

theorem negligible (h : SmallChecks l N R) (m : ℕ) :
    Tendsto (fun i => (R i : ℝ) ^ m / N i) l (𝓝 0) := by
  have ht := (h.small.const_mul (m : ℝ)).const_sub 1
  rw [mul_zero, sub_zero] at ht
  have hv := ht.pos_mul_atTop (by norm_num) h.bits
  refine (tendsto_exp_neg_atTop_nhds_zero.comp hv).congr' ?_
  filter_upwards [h.sites.eventually (eventually_gt_atTop 0),
    h.checks.eventually (eventually_gt_atTop 0),
    h.bits.eventually (eventually_gt_atTop 0)] with i hn hr hl
  change exp (-((1 - _ * (_ / _)) * _)) = _
  rw [sub_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hl.ne', neg_sub, ← log_pow, exp_sub,
    exp_log (by positivity), exp_log hn]

theorem room (h : SmallChecks l N R) : ∀ᶠ i in l, 256 * (R i) ^ 3 ≤ N i := by
  have hh := (h.negligible 3).const_mul 256
  rw [mul_zero] at hh
  filter_upwards [hh.eventually (gt_mem_nhds zero_lt_one),
    h.sites.eventually (eventually_gt_atTop 0)] with i hi hn
  rw [← mul_div_assoc, div_lt_one hn] at hi
  exact_mod_cast hi.le

/-- Cost of keeping the maximum row weight close to the average. -/
theorem slack (h : SmallChecks l N R) {b : ℝ} (hb : 1 < b) :
    ∀ᶠ i in l, log (54 * (N i : ℝ) * R i * (R i + 1 : ℝ)) ≤ b * log (N i) := by
  have ht := ((h.bits.const_div_atTop (log 108)).add (h.small.const_mul 2)).const_add 1
  rw [mul_zero, add_zero, add_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hb),
    h.sites.eventually (eventually_gt_atTop 0),
    h.checks.eventually (eventually_ge_atTop 1),
    h.bits.eventually (eventually_gt_atTop 0)] with i hi hn hr hl
  have hr' : 0 < (R i : ℝ) := by linarith
  have hx : 54 * (N i : ℝ) * R i * (R i + 1 : ℝ) ≤ 108 * N i * (R i : ℝ) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ (N i : ℝ) * R i)]
  refine (log_le_log (by positivity) hx).trans ?_
  rw [log_mul (by positivity) (by positivity), log_mul (by norm_num) hn.ne', log_pow]
  have hw := mul_lt_mul_of_pos_right hi hl
  rw [add_mul, one_mul, add_mul, div_mul_cancel₀ _ hl.ne', mul_assoc,
    div_mul_cancel₀ _ hl.ne'] at hw
  push_cast
  linarith

end SmallChecks

/-- At syndrome weight `X` the feasible and necessary incidence
costs agree to first order. -/
structure LayerScale (l : Filter α) (N R : α → ℕ) (X : α → ℝ) : Prop
    extends SmallChecks l N R where
  grows : Tendsto X l atTop
  bands : ∀ {a b : ℝ}, 0 < a → a < 1 → 1 < b →
    ∀ᶠ i in l, LayerWindow (N i) (R i) (a * X i) (b * X i)

namespace LayerScale

/-- Sufficient entropy criterion allowing a different test weight
on each side of the crossing. -/
theorem of_crossing (h : SmallChecks l N R) (hg : Tendsto X l atTop)
    (lo : ∀ a : ℝ, 0 < a → a < 1 → ∀ᶠ i in l,
      2 * (a * X i) < R i ∧ R i * binEntropy (a * X i / R i) ≤ log (N i))
    (hi : ∀ b : ℝ, 1 < b → ∃ c d : ℝ, 1 < c ∧ c ≤ b ∧ 1 < d ∧ ∀ᶠ i in l,
      2 * (c * X i + 2) ≤ R i ∧ d * log (N i) ≤ R i * binEntropy (c * X i / R i)) :
    LayerScale l N R X := by
  refine ⟨h, hg, fun {a b} ha ha' hb => ?_⟩
  obtain ⟨c, d, hc, hc', hd, ht⟩ := hi b hb
  filter_upwards [h.room, h.rows.eventually (eventually_gt_atTop 0), h.slack hd,
    hg.eventually (eventually_ge_atTop 4), lo a ha ha', ht] with i hr hr' hs hx hl hu
  have hx' : 0 < X i := by linarith
  have hw := LayerWindow.of_entropy hr' hr (mul_pos ha hx') hl.1
    (by nlinarith : 4 ≤ c * X i) hu.1 hl.2 (hs.trans hu.2)
  refine { hw with upper := ?_ }
  obtain ⟨v, hv, hv', hq⟩ := hw.upper
  exact ⟨v, hv, hv'.trans (by gcongr), hq⟩

end LayerScale
end StabCode
