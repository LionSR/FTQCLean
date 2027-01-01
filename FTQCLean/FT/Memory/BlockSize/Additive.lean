/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Memory.BlockSize.RatePressure
import FTQCLean.ForMathlib.Combinatorics.BinomialEntropy

/-!
# The additive term forced by the Pauli sphere

Beyond the leading check fraction `p log₂(1/p)`, the layer test
already costs at least `(log₂(3e) - o(1))p`. This conclusion uses
only the leading-order optimum as a hypothesis on the family.
The proof keeps the volume of all three Pauli labels, the full
binomial entropy and the rounding loss at the mean layer.
-/

open Filter Real Topology IsLocalStochastic.Count QHBCrude

namespace StabCode.Memory

variable {k r t : ℕ} {p : ℝ}

/-- Integer sphere count with an explicit entropy remainder. -/
theorem log_sphere_lower (ht : 0 < t) (hp : 0 < p) (hp' : p < 1)
    (hx : (t : ℝ) ≤ k * p) :
    t * (log p⁻¹ + 1 + log 3 - p) ≤ log (w t k) + log (k + 1 : ℝ) := by
  have ht' : (0 : ℝ) < t := by positivity
  have hk : 0 < k := Nat.pos_of_ne_zero fun h => by simp [h, ht'.not_ge] at hx
  have hk' : (0 : ℝ) < k := by positivity
  have htk : t ≤ k := by exact_mod_cast hx.trans (mul_le_of_le_one_right hk'.le hp'.le)
  let z := (t : ℝ) / k
  have hz : 0 < z := by unfold z; positivity
  have hzp : z ≤ p := (div_le_iff₀ hk').mpr (by rwa [mul_comm])
  have hz' := hzp.trans_lt hp'
  have h₁ : log p⁻¹ ≤ log z⁻¹ := log_le_log (by positivity) (one_div_le_one_div_of_le
    hz hzp |>.trans_eq (one_div z)) |>.trans' (by rw [one_div])
  have h₂ : z ≤ log (1 - z)⁻¹ := by
    rw [log_inv]
    linarith only [log_le_sub_one_of_pos (sub_pos.mpr hz')]
  have hb : z * (log p⁻¹ + 1 - p) ≤ binEntropy z := by
    rw [binEntropy]
    linarith only [mul_le_mul_of_nonneg_left h₁ hz.le,
      mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hz'.le),
      mul_le_mul_of_nonneg_left hzp hz.le]
  have hc := mul_le_mul_of_nonneg_left hb hk'.le
  rw [← mul_assoc, show (k : ℝ) * z = t by exact mul_div_cancel₀ _ hk'.ne'] at hc
  have hl := (abs_le.mp (Nat.abs_log_choose_sub_le htk)).1
  have hn : (0 : ℝ) < k.choose t := by exact_mod_cast Nat.choose_pos htk
  rw [w, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, log_mul (by positivity) hn.ne', log_pow]
  unfold z at hc
  linarith only [hc, hl]

/-- An additive redundancy converse in nats per block. -/
theorem LayerTest.additive (h : LayerTest k r p) (hp' : p ≤ 1 / 2) (hx : 1 ≤ k * p) :
    k * p * (log p⁻¹ + 1 + log 3 - p) ≤
      r * log 2 + 2 * log p⁻¹ + log (k * p) + 6 := by
  have hk := h.payload
  have hp := h.positive
  let t := ⌊k * p⌋₊
  have ht : 1 ≤ t := Nat.le_floor (by simpa)
  have ht₁ : (t : ℝ) ≤ k * p := Nat.floor_le (by positivity)
  have ht₂ : k * p < (t : ℝ) + 1 := Nat.lt_floor_add_one _
  have ht' : t ≤ k := by
    exact_mod_cast ht₁.trans (mul_le_of_le_one_right (by positivity) h.probability)
  have hs : 1 ≤ sharp k t p := by
    simpa using pow_le_of_mean ht' hp.le h.probability zero_le_one le_rfl (by simpa)
  have hb := h.bound t ht' (by linarith)
  have hl := log_le_log (by exact_mod_cast QCode.Sphere.w_pos ht' : (0 : ℝ) < w t k)
    (by exact_mod_cast hb : (w t k : ℝ) ≤ 2 ^ (r + 1))
  rw [log_pow, Nat.cast_add, Nat.cast_one] at hl
  have hc := log_sphere_lower ht hp (by linarith : p < 1) ht₁
  have hz := log_le_log (by positivity) (by
    have hh : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith : (k + 1 : ℝ) ≤ 2 * k)
  rw [log_mul (by norm_num) (by positivity)] at hz
  have hv : 0 ≤ log p⁻¹ := log_nonneg (by
    rw [← one_div]
    exact (one_le_div hp).mpr h.probability)
  have h₂ := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  have h₃ := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
  have hu := mul_le_mul_of_nonneg_right ht₂.le (show 0 ≤ log p⁻¹ + 1 + log 3 - p by
    linarith [log_nonneg (by norm_num : (1 : ℝ) ≤ 3)])
  rw [log_mul (by positivity) hp.ne']
  linarith [log_inv p]

variable {α : Type*} {l : Filter α} {K R : α → ℕ} {P : α → ℝ}

theorem noise_log_pow (hp : Tendsto P l (𝓝 0)) (hp₀ : ∀ᶠ i in l, 0 < P i) (m : ℕ) :
    Tendsto (fun i => P i * log (P i)⁻¹ ^ m) l (𝓝 0) := by
  have hh := tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hp, hp₀⟩ :
    Tendsto P l (𝓝[>] 0))
  simpa only [Function.comp_def, id_eq, div_inv_eq_mul, mul_comm] using
    (isLittleO_pow_log_id_atTop (n := m)).tendsto_div_nhds_zero.comp hh

namespace Efficient

theorem additive (h : Efficient l K R P) {a : ℝ} (ha : a < 1 + log 3) :
    ∀ᶠ i in l, K i * P i * (log (P i)⁻¹ + a) ≤ R i * log 2 := by
  have hx := h.mean_growth
  have h₁ := h.many.inv_tendsto_atTop
  have h₂ := isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hx
  have ht := (((h₁.const_mul 2).add h₂).add (hx.const_div_atTop 6)).add h.noise
  simp only [Pi.inv_apply, inv_div, Function.comp_apply, id_eq, mul_zero, add_zero] at ht
  filter_upwards [h.test, hx.eventually (eventually_ge_atTop 1),
    h.noise.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2),
    ht.eventually_lt_const (sub_pos.mpr ha)] with i hi hz hp he
  have hp' : 0 < K i * P i := zero_lt_one.trans_le hz
  rw [← mul_div_assoc, ← add_div, ← add_div, ← lt_sub_iff_add_lt, div_lt_iff₀ hp'] at he
  linarith only [hi.additive hp.le hz, he]

/-- Matching the leading term from above suffices. -/
theorem rate (h : Efficient l K R P) :
    Tendsto (fun i => R i * log 2 / (K i * P i * log (P i)⁻¹)) l (𝓝 1) := by
  have hp : 0 < 1 + log 3 := by positivity
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · filter_upwards [h.additive hp, h.test, h.log_growth.eventually (eventually_gt_atTop 0)]
      with i hi ht hl
    have := ht.positive
    have := ht.payload
    rw [add_zero] at hi
    exact ha.trans_le ((one_le_div (by positivity)).mpr hi)
  filter_upwards [h.upper b hb, h.test, h.log_growth.eventually (eventually_gt_atTop 0)]
    with i hi ht hl
  have := ht.positive
  have := ht.payload
  rwa [div_lt_iff₀ (by positivity), ← mul_assoc]

theorem rank_over_payload_log (h : Efficient l K R P) (a : ℝ) :
    Tendsto (fun i => R i * (log (P i)⁻¹ + a) / K i) l (𝓝 0) := by
  have h₀ := h.test.mono fun _ hi => hi.positive
  have hh := (h.rate.mul ((noise_log_pow h.noise h₀ 2).add
    ((noise_log_pow h.noise h₀ 1).mul_const a))).div_const (log 2)
  simp only [zero_mul, add_zero, mul_zero, zero_div, pow_one] at hh
  refine hh.congr' ?_
  filter_upwards [h.test, h.log_growth.eventually (eventually_gt_atTop 0)] with i hi hl
  have hp := hi.positive
  have hk := hi.payload
  have h₂ := log_pos (by norm_num : (1 : ℝ) < 2)
  generalize log (P i)⁻¹ = L at hl ⊢
  field_simp

/-- **Additive check cost per physical qubit.** This uses `n=k+r`,
so the denominator is the number of physical sites. -/
theorem physical_additive (h : Efficient l K R P) {a : ℝ} (ha : a < 1 + log 3) :
    ∀ᶠ i in l, (K i + (R i : ℝ)) * P i * (log (P i)⁻¹ + a) ≤ R i * log 2 := by
  obtain ⟨b, hab, hb⟩ := exists_between ha
  filter_upwards [h.additive hb, h.test, (h.rank_over_payload_log a).eventually_lt_const
    (sub_pos.mpr hab)] with i hi ht hx
  have hk := ht.payload
  rw [div_lt_iff₀ (by positivity)] at hx
  linarith only [hi, mul_lt_mul_of_pos_right hx ht.positive]

/-- Normalize by physical sites first. The change back to logical
sites has a vanishing relative cost. -/
theorem of_physical (ht : ∀ᶠ i in l, LayerTest (K i) (R i) (P i)) (hp : Tendsto P l (𝓝 0))
    (hr : ∀ b : ℝ, 1 < b → ∀ᶠ i in l,
      R i * log 2 < b * ((K i + (R i : ℝ)) * P i) * log (P i)⁻¹) :
    Efficient l K R P := by
  refine ⟨ht, hp, fun a ha => ?_⟩
  obtain ⟨b, hb, hab⟩ := exists_between ha
  have h₂ := log_pos (by norm_num : (1 : ℝ) < 2)
  have h₁ := noise_log_pow hp (ht.mono fun _ hi => hi.positive) 1
  simp only [pow_one] at h₁
  have h₀ := h₁.const_mul (a * b)
  rw [mul_zero] at h₀
  filter_upwards [hr b hb, h₀.eventually_lt_const (mul_pos (sub_pos.mpr hab) h₂)]
    with i hi hs
  by_contra! hbad
  linarith only [mul_le_mul_of_nonneg_right hs.le (Nat.cast_nonneg (α := ℝ) (R i)),
    mul_le_mul_of_nonneg_left hbad (zero_le_one.trans hb.le),
    mul_lt_mul_of_pos_left hi (zero_lt_one.trans ha)]

theorem of_additive (ht : ∀ᶠ i in l, LayerTest (K i) (R i) (P i)) (hp : Tendsto P l (𝓝 0))
    {a : ℝ} (hr : ∀ᶠ i in l,
      R i * log 2 ≤ (K i + (R i : ℝ)) * P i * (log (P i)⁻¹ + a)) :
    Efficient l K R P := by
  refine of_physical ht hp fun b hb => ?_
  have hl : Tendsto (fun i => log (P i)⁻¹) l atTop :=
    tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hp, ht.mono fun _ hi => hi.positive⟩))
  filter_upwards [ht, hr, hl.eventually (eventually_gt_atTop (a / (b - 1)))] with i hi hu hs
  have := hi.payload
  have := hi.positive
  rw [div_lt_iff₀ (sub_pos.mpr hb)] at hs
  refine hu.trans_lt ?_
  linarith only [mul_lt_mul_of_pos_left hs
    (by positivity : 0 < (K i + (R i : ℝ)) * P i)]

theorem of_limit (ht : ∀ᶠ i in l, LayerTest (K i) (R i) (P i)) (hp : Tendsto P l (𝓝 0))
    (hr : Tendsto (fun i => R i * log 2 / ((K i + (R i : ℝ)) * P i * log (P i)⁻¹))
      l (𝓝 1)) : Efficient l K R P := by
  refine of_physical ht hp fun b hb => ?_
  have hl : Tendsto (fun i => log (P i)⁻¹) l atTop :=
    tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hp, ht.mono fun _ hi => hi.positive⟩))
  filter_upwards [ht, hr.eventually_lt_const hb, hl.eventually (eventually_gt_atTop 0)]
    with i hi hu hs
  have := hi.payload
  have := hi.positive
  rwa [div_lt_iff₀ (by positivity), ← mul_assoc] at hu

end Efficient

/-- **Uniform additive converse.** For every `a < log(3e)` and all
sufficiently small `p`, the redundancy is at least
`n p (log(1/p)+a)/log 2`. This is uniform in length, rank, schedule
and risk budget, as soon as the layer test applies. -/
theorem LayerTest.uniform_additive {a : ℝ} (ha : a < 1 + log 3) :
    ∀ᶠ p in 𝓝[>] (0 : ℝ), ∀ k r : ℕ, LayerTest k r p →
      (k + (r : ℝ)) * p * (log p⁻¹ + a) ≤ r * log 2 := by
  by_contra h
  obtain ⟨P, hp, hh⟩ := frequently_iff_seq_forall.mp (not_eventually.mp h)
  push Not at hh
  choose K R ht hr using hh
  have he := Efficient.of_additive (K := K) (R := R) (Eventually.of_forall ht)
    (tendsto_nhdsWithin_iff.mp hp).1 (Eventually.of_forall (fun i => (hr i).le))
  obtain ⟨i, hi⟩ := (he.physical_additive ha).exists
  exact (hr i).not_ge hi

end StabCode.Memory
