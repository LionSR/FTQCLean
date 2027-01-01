/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Memory.BlockSize.Crowding

/-!
# A uniform length obstruction near the optimal check fraction

The probe margin `d` can vary with the instance. It must be
bounded below by a positive constant, and `d/log(1/p)` must tend
to zero. If the available check nats per expected physical fault
are below `log(1/p) + log(3e) + d` by any fixed positive amount,
then `kp d² ≥ (2-o(1)) log(1/p)² log(m/ε)`. The factor `2` is
retained even when the number of rounds and risk both vary.
-/

open Filter Real Topology

noncomputable section

namespace StabCode.Memory

variable {α : Type*} {l : Filter α} {K R : α → ℕ} {P Y Z D : α → ℝ}
  {η c : ℝ}

theorem Efficient.loss (h : Efficient l K R P) (hy : Tendsto Y l (𝓝 1)) :
    Tendsto (fun i => Layers.loss (K i) (R i) (P i) (Y i)) l (𝓝 0) := by
  have hx := h.mean_growth
  have h₁ := (hx.const_div_atTop (2 * log 2)).add
    (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hx)
  have h₂ := (h₁.add h.many.inv_tendsto_atTop).add ((h.rank_over_payload_log 0).const_mul 2)
  have hh := h₂.add (hy.mul ((hy.log one_ne_zero).add (h.noise.mul hy)))
  simpa only [Layers.loss, Pi.inv_apply, inv_div, Function.comp_apply, id_eq, add_zero,
    mul_zero, zero_mul, log_one, add_div] using hh

namespace Layers

/-- The relative position of the next whole layer. -/
def probe (k : ℕ) (p d : ℝ) :=
  (⌈k * p * (1 + d / log p⁻¹)⌉₊ : ℝ) / (k * p)

theorem probe_bounds {k : ℕ} {p d : ℝ} (hk : 0 < k) (hp : 0 < p) (hl : 0 < log p⁻¹)
    (hd : 0 ≤ d) :
    1 + d / log p⁻¹ ≤ probe k p d ∧
      probe k p d ≤ 1 + d / log p⁻¹ + 1 / (k * p) := by
  have hx : 0 < k * p := by positivity
  rw [probe, le_div_iff₀ hx, div_le_iff₀ hx, add_mul _ (1 / (k * p)),
    div_mul_cancel₀ _ hx.ne', mul_comm _ (k * p)]
  exact ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le⟩

private theorem length {x p d y z : ℝ} (hx : 0 < x) (hl : 0 < log p⁻¹)
    (hz : 0 < z) (hη : 0 < η) (hd : η ≤ d) (hy : 1 ≤ y)
    (hy' : y ≤ 1 + d / log p⁻¹ + 1 / x)
    (hv : 2 * (1 - p * y) * (z - log (2 * y)) ≤ x * (y - 1) ^ 2)
    (hs : c * (1 + log p⁻¹ / x / η) ^ 2 ≤ 2 * (1 - p * y) * (1 - log (2 * y) / z)) :
    c * log p⁻¹ ^ 2 * z ≤ x * d ^ 2 := by
  let s := 1 + log p⁻¹ / x / η
  have hs₀ : 0 < s := by unfold s; positivity
  have hm : (y - 1) * log p⁻¹ ≤ d * s := by
    have hh := mul_le_mul_of_nonneg_right hy' hl.le
    rw [add_mul, add_mul, div_mul_cancel₀ _ hl.ne', one_mul, one_div, inv_mul_eq_div] at hh
    have h₁ := mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ log p⁻¹ / x / η)
    rw [mul_div_cancel₀ _ hη.ne'] at h₁
    unfold s
    linarith only [h₁, hh]
  have h₁ := mul_le_mul_of_nonneg_right hs hz.le
  rw [mul_assoc (2 * _), sub_mul, one_mul, div_mul_cancel₀ _ hz.ne'] at h₁
  have h₂ := mul_le_mul_of_nonneg_right (h₁.trans hv) (sq_nonneg (log p⁻¹))
  have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (mul_nonneg (sub_nonneg.mpr hy) hl.le) hm 2) hx.le
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hs₀)
  unfold s at *
  linarith only [h₂, h₃]

/-- **Block cost of a small additive margin.** This version uses
the payload `k`, so it also bounds the necessary physical length.
`D` need not have a limit. -/
theorem probe_cost (h : ∀ᶠ i in l, Layers (K i) (R i) (P i) (Z i))
    (hp : Tendsto P l (𝓝 0)) (hη : 0 < η)
    (hd : ∀ᶠ i in l, η ≤ D i) (hs : Tendsto (fun i => D i / log (P i)⁻¹) l (𝓝 0))
    (hr : ∀ᶠ i in l, R i * log 2 ≤ (K i + (R i : ℝ)) * P i *
      (log (P i)⁻¹ + (1 + log 3 + D i - η))) (hc' : c < 2) :
    ∀ᶠ i in l, c * log (P i)⁻¹ ^ 2 * Z i ≤ K i * P i * (D i) ^ 2 := by
  have ht := h.mono fun _ hi => hi.toLayerTest
  have hl : Tendsto (fun i => log (P i)⁻¹) l atTop :=
    tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hp, ht.mono fun _ hi => hi.positive⟩))
  have hz := tendsto_atTop_mono' l (h.mono fun _ hi => hi.active) hl
  have hl' := hl.eventually (eventually_gt_atTop 0)
  have hb : Tendsto (fun i => (1 + log 3 + D i - η) / log (P i)⁻¹) l (𝓝 0) := by
    simpa only [zero_add, sub_zero, add_div, sub_div] using
      (((hl.const_div_atTop (1 + log 3)).add hs).sub (hl.const_div_atTop η))
  have he : Efficient l K R P := by
    apply Efficient.of_physical ht hp
    intro b h₁
    filter_upwards [h, hr, hl', hb.eventually_lt_const (sub_pos.mpr h₁)] with i hi hu hL hj
    have := hi.positive
    have := hi.payload
    rw [div_lt_iff₀ hL] at hj
    refine hu.trans_lt ?_
    linarith only [mul_lt_mul_of_pos_left hj
      (by positivity : 0 < (K i + (R i : ℝ)) * P i)]
  let Y := fun i => probe (K i) (P i) (D i)
  have hy : Tendsto Y l (𝓝 1) := by
    have h₁ : Tendsto (fun i => 1 + D i / log (P i)⁻¹) l (𝓝 1) := by
      simpa using hs.const_add 1
    have h₂ := h₁.add (he.mean_growth.const_div_atTop 1)
    rw [add_zero] at h₂
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂
    · filter_upwards [h, hl', hd] with i hi hL hD
      exact (probe_bounds hi.payload hi.positive hL (hη.le.trans hD)).1
    filter_upwards [h, hl', hd] with i hi hL hD
    exact (probe_bounds hi.payload hi.positive hL (hη.le.trans hD)).2
  have hq := hp.mul hy
  rw [zero_mul] at hq
  have h₁ := ((((he.many.inv_tendsto_atTop).div_const η).const_add 1).pow 2).const_mul c
  have h₂ := ((hq.const_sub 1).const_mul 2).mul
    ((((hy.const_mul 2).log (by norm_num)).div_atTop hz).const_sub 1)
  simp only [Pi.inv_apply, inv_div, zero_div, sub_zero, add_zero, one_pow, mul_one] at h₁ h₂
  filter_upwards [h, hr, hl', hd, hz.eventually (eventually_gt_atTop 0),
    hq.eventually_lt_const zero_lt_one, hb.eventually_lt_const zero_lt_one,
    (he.loss hy).eventually_lt_const hη, h₁.eventually_lt h₂ hc'] with
      i hi hu hL hD hZ hQ hB hE hS
  have hk := hi.payload
  have hp₀ := hi.positive
  have hx : 0 < K i * P i := by positivity
  have hD₀ := hη.le.trans hD
  obtain ⟨hy₁, hy₂⟩ := probe_bounds hk hp₀ hL hD₀
  have hy₀ : 1 ≤ Y i := le_trans (le_add_of_nonneg_right (by positivity)) hy₁
  have hy' : D i ≤ log (P i)⁻¹ * (Y i - 1) := by
    rw [mul_comm, ← div_le_iff₀ hL]
    exact le_sub_iff_add_le'.mpr hy₁
  have ht' : (⌈K i * P i * (1 + D i / log (P i)⁻¹)⌉₊ : ℝ) =
      K i * P i * Y i := (mul_div_cancel₀ _ hx.ne').symm
  have hw := hi.crowded hy₀ hQ ht' hy' ((div_lt_one hL).mp hB).le hE.le hu
  exact length hx hL hZ hη hD hy₀ hy₂ (hi.deviation hy₀ hQ ht' hw) hS.le

end Layers

end StabCode.Memory
