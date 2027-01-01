/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.FowlerCircuit.UnitPassage

/-!
# An analytic suppression law for the ordinary blossom decoder

New bounds for the reset memory circuits in arXiv:1206.0800v2,
Fig. 2, and the six-step variant. The same decoder works for the
entire tradeoff between physical noise and distance. A forward and
a backward step have combined tilt `q = t + 1/t`. This is quadratic
in `t - 1` near one, so the allowed `t - 1` can be of the order of
the square root of the rate gap.
-/

open Finset ComposableFT Real

namespace FowlerCircuit

open FowlerCircuit.Directed

variable {b : CheckBasis} {m T : ℕ} {p h t ε : ℝ}

namespace Directed

noncomputable def tiltSum (t : ℝ) : ℝ := t + t⁻¹

/-- Sum of the upper bounds on the twelve directed links, scaled
by fifteen. Two directions for each kind are counted separately. -/
def load (b : CheckBasis) (p h q : ℝ) : ℝ :=
  match b with
  | .Z => (68 * p + 20 * h) * q + (192 * p + 80 * h)
  | .X => (58 * p + 20 * h) * q + (224 * p + 80 * h)

theorem row_eq (b : CheckBasis) (p h ε t : ℝ) :
    row b p h ε t = load b p h (tiltSum t) / 15 / ε + 3 * (tiltSum t + 2) * ε := by
  rw [row,Fintype.sum_prod_type,LineKind.sum_univ]
  cases b <;>
    simp [vec,LineKind.dir,sideRates,equalWeight,load,tiltSum] <;> ring

theorem two_le_tiltSum (ht : 0 < t) : 2 ≤ tiltSum t := by
  unfold tiltSum
  rw [← one_div,← sub_le_iff_le_add',le_div_iff₀ ht]
  nlinarith [sq_nonneg (t - 1)]

/-- The auxiliary exponential weight `ε` is constant across the
physical links. It cancels from the minimum-cost objective. -/
theorem row_strict_of_load (ht : 1 ≤ t)
    (hl : 4 * (tiltSum t + 2) * load b p h (tiltSum t) ≤ 5) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ row b p h ε t ≤ 1 := by
  have hq := two_le_tiltSum (by linarith : 0 < t)
  have h0 : 0 < tiltSum t + 2 := by linarith
  refine ⟨(6 * (tiltSum t + 2))⁻¹,by positivity,inv_lt_one_of_one_lt₀ (by linarith),?_⟩
  rw [row_eq,div_inv_eq_mul,show 3 * (tiltSum t + 2) * (6 * (tiltSum t + 2))⁻¹ =
    1 / 2 by field_simp; ring]
  linarith

/-- A row bound with a non-strict upper bound on the auxiliary weight. -/
theorem row_of_load (ht : 1 ≤ t)
    (hl : 4 * (tiltSum t + 2) * load b p h (tiltSum t) ≤ 5) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ row b p h ε t ≤ 1 := by
  obtain ⟨ε,he,he1,hr⟩ := row_strict_of_load ht hl
  exact ⟨ε,he,he1.le,hr⟩

end Directed

/-- **Tradeoff between rate and distance**, with an independent
Hadamard-step error rate. No subdivision, tuning, or change to the
ordinary Edmonds decoder. -/
theorem unit_tvDist_of_load (hp : 0 ≤ p) (hp1 : p ≤ 1) (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (ht : 1 ≤ t) (hl : 4 * (tiltSum t + 2) * load b p h (tiltSum t) ≤ 5) (hm : 1 ≤ m) :
    tvDist (memoryLaw p h (blossomDecoder b m T)) (pointDistOn (some 0)) ≤
      4 * (T + 2) * (m + 1) / t ^ (m + 1) := by
  obtain ⟨ε,he,he1,hr⟩ := row_of_load ht hl
  exact unit_tvDist_of_row hp hp1 hh hh1 he he1 ht hr hm isUnitMatchingDecoder_blossomDecoder

namespace Directed

private theorem tilt_gap (ht : 1 ≤ t) :
    (tiltSum t + 2) ^ 2 ≤ 16 * (1 + (t - 1) ^ 2 / 2) := by
  have ht0 : 0 < t := by linarith
  unfold tiltSum
  field_simp
  nlinarith [mul_nonneg (pow_nonneg (sub_nonneg.mpr ht) 3)
    (by linarith : 0 ≤ 7 * t + 1)]

theorem load_gap (hp : 0 ≤ p) (hh : 0 ≤ h) (ht : 1 ≤ t) :
    4 * (tiltSum t + 2) * load b p h (tiltSum t) ≤
      5 * ((1088 * p + 384 * h) * (1 + (t - 1) ^ 2 / 2)) := by
  have hq := two_le_tiltSum (by linarith : 0 < t)
  have ha : load b p h (tiltSum t) ≤ (85 * p + 30 * h) * (tiltSum t + 2) := by
    cases b <;> unfold load <;> nlinarith
  have h1 := mul_le_mul_of_nonneg_left ha (by linarith : 0 ≤ 4 * (tiltSum t + 2))
  have h2 := mul_le_mul_of_nonneg_left (tilt_gap ht) (by positivity : 0 ≤ 85 * p + 30 * h)
  linarith

/-- Low-noise estimate. Only the three directions advancing across
the patch enter the leading coefficient. -/
theorem load_low (hp : 0 ≤ p) (hh : 0 ≤ h) (hhp : h ≤ p) (ht : 3 ≤ t) :
    4 * (tiltSum t + 2) * load b p h (tiltSum t) ≤
      4 * (68 * p + 20 * h) * (t + 3) ^ 2 := by
  have ht0 : 0 < t := by linarith
  have hq := two_le_tiltSum ht0
  have hb : tiltSum t ≤ t + 1 / 3 := by
    rw [tiltSum,← one_div]
    exact add_le_add le_rfl (one_div_le_one_div_of_le (by norm_num) ht)
  have ha : load b p h (tiltSum t) ≤ (68 * p + 20 * h) * (tiltSum t + 10 / 3) := by
    cases b <;> unfold load <;> nlinarith
  have h1 := mul_le_mul_of_nonneg_left ha (by linarith : 0 ≤ 4 * (tiltSum t + 2))
  have h2 : (tiltSum t + 2) * (tiltSum t + 10 / 3) ≤ (t + 3) ^ 2 := by
    refine le_trans ?_ (pow_le_pow_left₀ (by linarith : 0 ≤ tiltSum t + 8 / 3)
      (by linarith : tiltSum t + 8 / 3 ≤ t + 3) 2)
    nlinarith
  linarith [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 68 * p + 20 * h)]

end Directed

/-- **Quadratic gap test.** For the eight-step circuit use
`1472 p (1 + (t-1)^2 / 2) ≤ 1`. For six steps replace 1472 by 1088.
The proof is uniform at every positive distance above one. -/
theorem unit_tvDist_gap (hp : 0 ≤ p) (hh : 0 ≤ h) (ht : 1 ≤ t)
    (hr : (1088 * p + 384 * h) * (1 + (t - 1) ^ 2 / 2) ≤ 1) (hm : 1 ≤ m) :
    tvDist (memoryLaw p h (blossomDecoder b m T)) (pointDistOn (some 0)) ≤
      4 * (T + 2) * (m + 1) / t ^ (m + 1) := by
  have hl : 1088 * p + 384 * h ≤ 1 :=
    (le_mul_of_one_le_right (by positivity) (by nlinarith)).trans hr
  exact unit_tvDist_of_load hp (by linarith) hh (by linarith) ht
    ((load_gap hp hh ht).trans (by linarith)) hm

/-- The suppression base grows at least as the square root of the
relative gap below the sufficient unit-weight cutoff. -/
theorem unit_tvDist_sqrt_gap (hp : 0 ≤ p) (hh : 0 ≤ h)
    (h0 : 0 < 1088 * p + 384 * h) (hr : 1088 * p + 384 * h ≤ 1) (hm : 1 ≤ m) :
    tvDist (memoryLaw p h (blossomDecoder b m T)) (pointDistOn (some 0)) ≤
      4 * (T + 2) * (m + 1) /
        (1 + √(2 * ((1088 * p + 384 * h)⁻¹ - 1))) ^ (m + 1) := by
  have hx := sub_nonneg.mpr ((one_le_inv₀ h0).mpr hr)
  refine unit_tvDist_gap hp hh (le_add_of_nonneg_right (sqrt_nonneg _)) ?_ hm
  rw [add_sub_cancel_left, sq_sqrt (by positivity)]
  field_simp
  exact le_of_eq (by ring)

/-- A complementary low-noise tradeoff with a smaller leading
coefficient. For `t ≥ 3` it suffices that `352 p (t+3)² ≤ 5` in
eight steps or `272 p (t+3)² ≤ 5` in six. -/
theorem unit_tvDist_low (hp : 0 ≤ p) (hh : 0 ≤ h) (hhp : h ≤ p) (ht : 3 ≤ t)
    (hr : 4 * (68 * p + 20 * h) * (t + 3) ^ 2 ≤ 5) (hm : 1 ≤ m) :
    tvDist (memoryLaw p h (blossomDecoder b m T)) (pointDistOn (some 0)) ≤
      4 * (T + 2) * (m + 1) / t ^ (m + 1) := by
  have hp1 : p ≤ 1 := by
    have h1 := le_mul_of_one_le_right (by positivity : 0 ≤ 4 * (68 * p + 20 * h))
      (by nlinarith : 1 ≤ (t + 3) ^ 2)
    linarith
  exact unit_tvDist_of_load hp hp1 hh (hhp.trans hp1) (by linarith)
    ((load_low hp hh hhp ht).trans hr) hm

/-- **Continuous low-noise suppression law.** The coefficient of
`p` inside the leading square root is `352/5` for eight steps,
`272/5` for six. The proof works on the original graph. -/
theorem unit_tvDist_low_sqrt (hp : 0 < p) (hh : 0 ≤ h) (hhp : h ≤ p)
    (hr : 36 * (272 * p + 80 * h) ≤ 5) (hm : 1 ≤ m) :
    let u := √((272 * p + 80 * h) / 5)
    tvDist (memoryLaw p h (blossomDecoder b m T)) (pointDistOn (some 0)) ≤
      4 * (T + 2) * (m + 1) * (u / (1 - 3 * u)) ^ (m + 1) := by
  let u := √((272 * p + 80 * h) / 5)
  have hu0 : 0 < u := by unfold u; positivity
  have hu : u ^ 2 = (272 * p + 80 * h) / 5 := sq_sqrt (by positivity)
  have h6 : 6 * u ≤ 1 := by nlinarith
  have ht : 3 ≤ u⁻¹ - 3 := by
    rw [le_sub_iff_add_le,← one_div,le_div_iff₀ hu0]
    linarith
  refine le_trans (unit_tvDist_low hp.le hh hhp ht ?_ hm) (le_of_eq ?_)
  · rw [sub_add_cancel,inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    linarith
  · have hx : (u⁻¹ - 3)⁻¹ = u / (1 - 3 * u) := by
      rw [← one_div u,div_sub' hu0.ne',mul_comm u (3 : ℝ),inv_div]
    rw [div_eq_mul_inv, ← inv_pow, hx]

/-- The corresponding bit budget. With `d = m+1`, each certified
bit of suppression per site contributes `d` bits to the budget. -/
theorem unit_tvDist_of_bits {a k : ℕ} (ha : 2 ≤ a)
    (hp : 0 ≤ p) (hh : 0 ≤ h) (hhp : h ≤ p)
    (hr : 4 * (68 * p + 20 * h) * (2 ^ a + 3) ^ 2 ≤ 5)
    (hm : 1 ≤ m) (budget : 4 * (T + 2) * (m + 1) * 2 ^ k ≤ 2 ^ (a * (m + 1))) :
    tvDist (memoryLaw p h (blossomDecoder b m T)) (pointDistOn (some 0)) ≤ 1 / 2 ^ k := by
  have ht : (3 : ℝ) ≤ 2 ^ a :=
    le_trans (by norm_num : (3 : ℝ) ≤ 2 ^ 2) (pow_le_pow_right₀ (by norm_num) ha)
  refine le_trans (unit_tvDist_low hp hh hhp ht hr hm) ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_mul]
  exact_mod_cast budget

end FowlerCircuit
