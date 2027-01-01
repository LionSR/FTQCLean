/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.Leakage.MissScaling
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# When do imperfect leakage reports reduce the leading cost?

With `δ = mp` define `a = log(max(δ, μ)) / log δ`, the number of
suppression bits in the miss probability relative to the number in
the start probability, capped at one. For any low-noise family the
wire ratio to the best record-only decoder, multiplied by `(1+a)²`,
tends to one. Thus a fixed positive miss probability removes the
leading saving, while `μ = δ^α` leaves a fraction `1/(1+min(1,α))²`.
-/

open Filter Topology

namespace Toric.Extraction.Leakage.Partial

noncomputable section

variable {m : ℕ} {p μ α : ℝ}

/-- The exponent of the miss probability relative to the effective
start probability, capped at one. This also handles perfect flags. -/
def quality (m : ℕ) (p μ : ℝ) :=
  BinaryRate.bits (max (m * p) μ) / BinaryRate.bits (m * p)

private theorem bits_pos {x : ℝ} (hx : 0 < x) (hx' : x < 1) : 0 < BinaryRate.bits x :=
  div_pos (Real.log_pos (one_lt_inv₀ hx |>.mpr hx')) (Real.log_pos (by norm_num))

theorem quality_mem (hp : 0 < m * p) (hp' : m * p < 1) (hu : μ ≤ 1) :
    0 ≤ quality m p μ ∧ quality m p μ ≤ 1 := by
  have h := bits_pos hp hp'
  have hz : 0 < max (m * p) μ := hp.trans_le (le_max_left _ _)
  have he : max (m * p) μ ≤ 1 := max_le hp'.le hu
  unfold quality
  rw [div_le_one h]
  refine ⟨div_nonneg ?_ h.le, ?_⟩
  · rw [BinaryRate.bits, Real.log_inv]
    exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos hz.le he)) (Real.log_pos (by norm_num)).le
  · simp only [BinaryRate.bits, Real.log_inv]
    exact div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log hp (le_max_left _ _)))
      (Real.log_pos (by norm_num)).le

/-- Exact identity for the effective rate, before taking limits. -/
theorem bits_eq (hp : 0 < m * p) (hp' : m * p < 1) (hu : 0 ≤ μ) :
    bits m p μ = (1 + quality m p μ) / 2 * BinaryRate.bits (m * p) := by
  have hsq : effective m p μ ^ 2 = m * p * max (m * p) μ := by
    rcases le_total μ (m * p) with h | h
    · rw [max_eq_left h, effective, max_eq_left, sq]
      exact (Real.sqrt_le_iff).mpr ⟨hp.le, by rw [sq]; gcongr⟩
    · rw [max_eq_right h, effective, max_eq_right, Real.sq_sqrt (mul_nonneg hp.le hu)]
      exact (Real.le_sqrt hp.le (mul_nonneg hp.le hu)).mpr (by rw [sq]; gcongr)
  have hlog := congrArg Real.log hsq
  rw [Real.log_pow, Real.log_mul hp.ne' (hp.trans_le (le_max_left _ _)).ne'] at hlog
  push_cast at hlog
  unfold quality
  rw [div_mul_eq_mul_div, add_mul, one_mul, div_mul_cancel₀ _ (bits_pos hp hp').ne']
  simp only [bits, BinaryRate.bits, Real.log_inv]
  rw [← add_div, div_right_comm _ (Real.log 2) 2]
  congr 1
  linarith

theorem quality_power (hp : 0 < m * p) (hp' : m * p < 1) (α : ℝ) :
    quality m p ((m * p : ℝ) ^ α) = min 1 α := by
  unfold quality
  rcases le_total α 1 with ha | ha
  · rw [min_eq_right ha, max_eq_right (Real.self_le_rpow_of_le_one hp.le hp'.le ha),
      div_eq_iff (bits_pos hp hp').ne']
    simp only [BinaryRate.bits, Real.log_inv, Real.log_rpow hp]
    ring
  · rw [min_eq_left ha, max_eq_left (Real.rpow_le_self_of_le_one hp.le hp'.le ha),
      div_self (bits_pos hp hp').ne']

variable {ι : Type*} {l : Filter ι} {P U : ι → ℝ} {R H M K D : ι → ℕ}

/-- Wire cost relative to the minimum over all record-only decoders. -/
def relative (T ℓ k : ℕ) (p : ℝ) (D : ℕ) : ℝ :=
  (Fintype.card (Wire D) : ℝ) / Fintype.card (Wire (Leakage.optimum T ℓ false p k))

private theorem eventually_small (h : LowNoise l R H M K P) :
    ∀ᶠ i in l, 0 < M i * P i ∧ M i * P i < 1 := by
  have ht : Tendsto (fun i => (M i : ℝ) * P i) l (𝓝 0) :=
    h.small.mono_right nhdsWithin_le_nhds
  exact (h.small.eventually self_mem_nhdsWithin).and
    (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)))

/-- **Full scaling curve, including oscillating detection quality.**
This holds for any design with optimal leading cost, in particular
the optimum and the coarse-flag decoder. -/
theorem Cost.curve (hc : Cost l R M K D P U)
    (h : LowNoise l R H M K P) (hu : ∀ᶠ i in l, 0 ≤ U i ∧ U i ≤ 1) :
    Tendsto (fun i => (1 + quality (M i) (P i) (U i)) ^ 2 *
      relative (R i) (H i) (K i) (P i) (D i)) l (𝓝 1) := by
  have hb := (h.optimal_and_recommended false).1.2
  have hn : (4 : ℝ) * (stride false : ℝ) ^ 2 ≠ 0 := by norm_num [stride]
  have hz := (hc.2.div hb hn).const_mul 4
  rw [show 4 * (4 * (2 : ℝ) ^ 2 / (4 * (stride false : ℝ) ^ 2)) = 1 by
    norm_num [stride]] at hz
  refine hz.congr' ?_
  filter_upwards [eventually_small h, hu, hb.eventually_ne hn] with i hi hv hh
  have he := left_ne_zero_of_mul hh
  simp only [relative, Pi.div_apply]
  rw [bits_eq hi.1 hi.2 hv.1, mul_div_assoc _ (BinaryRate.bits _) _, mul_pow,
    mul_assoc, mul_div_assoc,
    mul_div_mul_left _ _ he]
  ring

/-- A desired limiting wire fraction is attained exactly when the
capped detection exponent has the corresponding limit. -/
theorem Cost.ratio_iff (hc : Cost l R M K D P U)
    (h : LowNoise l R H M K P) (hu : ∀ᶠ i in l, 0 ≤ U i ∧ U i ≤ 1) (ha : 0 ≤ α) :
    Tendsto (fun i => relative (R i) (H i) (K i) (P i) (D i)) l (𝓝 (1 / (1 + α) ^ 2)) ↔
      Tendsto (fun i => quality (M i) (P i) (U i)) l (𝓝 α) := by
  have hq : ∀ᶠ i in l, 0 < 1 + quality (M i) (P i) (U i) := by
    filter_upwards [eventually_small h, hu] with i hi hv
    exact add_pos_of_pos_of_nonneg zero_lt_one (quality_mem hi.1 hi.2 hv.2).1
  have he := hc.curve h hu
  constructor
  · intro hw
    have hn : (1 : ℝ) / (1 + α) ^ 2 ≠ 0 := by positivity
    have ht := (he.div hw hn).sqrt.sub_const 1
    rw [one_div_one_div, Real.sqrt_sq (by positivity), add_sub_cancel_left] at ht
    refine ht.congr' ?_
    filter_upwards [hw.eventually_ne hn,hq] with i hi hv
    simp only [Pi.div_apply]
    rw [mul_div_cancel_right₀ _ hi, Real.sqrt_sq hv.le, add_sub_cancel_left]
  · intro ht
    refine (he.div ((ht.const_add 1).pow 2) (by positivity)).congr' ?_
    filter_upwards [hq] with i hi
    exact mul_div_cancel_left₀ _ (pow_ne_zero 2 hi.ne')

/-- **Power law for missed detections.** The physical miss probability
is `(mp)^α`. The cost fraction ranges from one at zero exponent to one
quarter at exponent one and above. -/
theorem power_saving (h : LowNoise l R H M K P) (ha : 0 ≤ α) :
    let miss i := (M i * P i : ℝ) ^ α
    let best i := optimum (R i) (H i) (P i) (miss i) (K i)
    let coarse i := recommended (R i) (M i) (K i) (P i) (miss i)
    Tendsto (fun i => relative (R i) (H i) (K i) (P i) (best i)) l
      (𝓝 (1 / (1 + min 1 α) ^ 2)) ∧
    Tendsto (fun i => relative (R i) (H i) (K i) (P i) (coarse i)) l
      (𝓝 (1 / (1 + min 1 α) ^ 2)) := by
  let miss i := (M i * P i : ℝ) ^ α
  have hu : ∀ᶠ i in l, 0 ≤ miss i ∧ miss i ≤ 1 := by
    filter_upwards [eventually_small h] with i hi
    exact ⟨Real.rpow_nonneg hi.1.le _, Real.rpow_le_one hi.1.le hi.2.le ha⟩
  have he : Tendsto (fun i => quality (M i) (P i) (miss i)) l (𝓝 (min 1 α)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_small h] with i hi
    exact (quality_power hi.1 hi.2 _).symm
  have hn := le_min (by norm_num : (0 : ℝ) ≤ 1) ha
  obtain ⟨ho,hc⟩ := optimal_and_recommended h hu
  exact ⟨(ho.ratio_iff h hu hn).mpr he, (hc.ratio_iff h hu hn).mpr he⟩

/-- **Fixed positive miss rate.** The optimal wire count is equivalent
to the record-only one, even for arbitrarily small fixed miss probability. -/
theorem fixed_misses (h : LowNoise l R H M K P) (hu : 0 < μ) (hu' : μ ≤ 1) :
    Tendsto (fun i => relative (R i) (H i) (K i) (P i)
      (optimum (R i) (H i) (P i) μ (K i))) l (𝓝 1) := by
  have hv : ∀ᶠ _ in l, 0 ≤ μ ∧ μ ≤ 1 := Eventually.of_forall fun _ => ⟨hu.le,hu'⟩
  have he : Tendsto (fun i => quality (M i) (P i) μ) l (𝓝 0) := by
    have ht : Tendsto (fun i => (M i : ℝ) * P i) l (𝓝 0) :=
      h.small.mono_right nhdsWithin_le_nhds
    refine ((BinaryRate.tendsto_bits h.small).const_div_atTop (BinaryRate.bits μ)).congr' ?_
    filter_upwards [ht.eventually (gt_mem_nhds hu)] with i hi
    simp only [quality, max_eq_right hi.le]
  have hc := (optimal_and_recommended h (U := fun _ => μ) hv).1
  simpa using (hc.ratio_iff h hv (le_refl (0 : ℝ))).mpr he

end

end Toric.Extraction.Leakage.Partial
