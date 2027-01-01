/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Memory.BlockSize.RateBand

/-!
# Counting beyond the mean at a given check budget

A finite converse near the minimum check fraction. Probe at the
first integer above `kp (1 + d/log(1/p))`, with `k` the payload.
A single entropy test shows that the number of Pauli words reaches
twice the syndrome count. The *lower* half of the sharp count
sandwich then implies a necessary block length. Both the rounding
loss and the extra bit are retained.
-/

open Filter Real Topology IsLocalStochastic.Count QHBCrude BernoulliShift

noncomputable section

namespace StabCode.Memory

variable {k r m t : ℕ} {p ε z y d η : ℝ}

/-- An all-layer test with the actual logarithmic risk budget `z`.
It applies to arbitrary joint decoders and encodes no restriction
on the size of the syndrome measurement list. -/
structure Layers (k r : ℕ) (p z : ℝ) : Prop extends LayerTest k r p where
  active : log p⁻¹ ≤ z
  tail : ∀ t ≤ k, 2 ^ (r + 1) ≤ w t k → sharp k t p ≤ 2 * exp (-z)

theorem Reliable.layers {ι κ J B : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype J] [DecidableEq J] [Nonempty J] [DecidableEq B]
    {S : StabCode ι} {M : κ → Pauli ι} {block : J → B}
    (hr : Reliable S M block p ε) (hM : S.IsGeneratedBy M) (hk : 0 < S.numLogical)
    (hp : 0 < p) (hp' : p ≤ 1) (he₀ : 0 < ε) (he : ε < 1)
    (ha : ε < Fintype.card J * p) :
    Layers S.numLogical S.rank p (log (Fintype.card J / ε)) := by
  refine ⟨hr.layerTest hM hk hp hp' he ha, log_le_log (by positivity) ?_, fun t ht hw => ?_⟩
  · rw [← one_div, div_le_div_iff₀ hp he₀, one_mul]
    exact ha.le
  have hh := hr.layer_packing hM hp.le hp' he he₀.le ht
  rw [pow_succ] at hw
  have hc : (2 : ℝ) ^ S.rank * 2 ≤ w t S.numLogical := by exact_mod_cast hw
  have hv : 0 ≤ sharp S.numLogical t p := bound_nonneg hp.le
  have hw' : (0 : ℝ) < w t S.numLogical := by exact_mod_cast QCode.Sphere.w_pos ht
  rw [exp_neg, exp_log (by positivity), inv_div, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ hw'
  linarith only [hh, mul_le_mul_of_nonneg_left hc
    (by positivity : 0 ≤ Fintype.card J * sharp S.numLogical t p)]

namespace Layers

/-- A necessary deviation on any crowded layer above the mean. -/
theorem deviation (h : Layers k r p z) (hy : 1 ≤ y) (hq : p * y < 1)
    (ht : (t : ℝ) = k * p * y) (hw : 2 ^ (r + 1) ≤ w t k) :
    2 * (1 - p * y) * (z - log (2 * y)) ≤ k * p * (y - 1) ^ 2 := by
  have hp := h.positive
  have hk := h.payload
  have hy₀ := zero_lt_one.trans_le hy
  have hk' : (0 : ℝ) < k := by positivity
  have ht' : (0 : ℝ) < t := by rw [ht]; positivity
  have ht₁ : 0 < t := by exact_mod_cast ht'
  have ht₂ : t < k := by
    apply Nat.cast_lt (α := ℝ) |>.mp
    rw [ht, mul_assoc]
    exact mul_lt_of_lt_one_right hk' hq
  have hb := (entropy_sandwich ht₁ ht₂ hp
    (by rw [ht]; exact le_mul_of_one_le_right (by positivity) hy)).1.trans (h.tail t ht₂.le hw)
  have hl := log_le_log (by positivity) hb
  rw [log_mul (by positivity) (by positivity), log_exp, log_mul (by positivity) (by positivity),
    log_exp, ht, show k * p / (k * p * y) = y⁻¹ by field_simp, log_inv,
    mul_assoc (k : ℝ) p y, mul_div_cancel_left₀ _ hk'.ne'] at hl
  have hh : z - log (2 * y) ≤ k * divergence p (p * y) := by
    rw [log_mul (by positivity) hy₀.ne']
    linarith only [hl]
  have hu := divergence_le hp (le_mul_of_one_le_right hp.le hy) hq
  refine (mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_left hu hk'.le))
    (by have := sub_pos.mpr hq; positivity)).trans_eq ?_
  have := sub_pos.mpr hq
  field_simp

/-- All terms below are negligible per expected payload fault
when `y → 1` and the leading check cost is attained. -/
def loss (k r : ℕ) (p y : ℝ) :=
  (2 * log 2 + log (k * p) + log p⁻¹) / (k * p) +
    2 * (r * log p⁻¹ / k) + y * (log y + p * y)

/-- An entropy test at any radius `t=kp·y`. The factor 2 in front
of the syndrome count lets us charge half the exact layer mass. -/
theorem crowded (h : Layers k r p z) (hy : 1 ≤ y) (hq : p * y < 1)
    (ht : (t : ℝ) = k * p * y) (hd : d ≤ log p⁻¹ * (y - 1))
    (hb : 1 + log 3 + d - η ≤ log p⁻¹) (he : loss k r p y ≤ η)
    (hr : r * log 2 ≤ (k + (r : ℝ)) * p * (log p⁻¹ + (1 + log 3 + d - η))) :
    2 ^ (r + 1) ≤ w t k := by
  have hp := h.positive
  have hk := h.payload
  have hy₀ := zero_lt_one.trans_le hy
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hx : 0 < k * p := by positivity
  have ht' : (0 : ℝ) < t := by rw [ht]; positivity
  have ht₁ : 0 < t := by exact_mod_cast ht'
  have ht₂ : t ≤ k := by
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [ht, mul_assoc]
    exact mul_le_of_le_one_right (by positivity) hq.le
  have hw : (0 : ℝ) < w t k := by exact_mod_cast QCode.Sphere.w_pos ht₂
  have hl := log_sphere_lower (k := k) ht₁ (by positivity) hq
    (by rw [ht, mul_assoc])
  rw [ht, mul_inv, log_mul (by positivity)
    (by positivity), log_inv y] at hl
  have hc := log_le_log (by positivity) (by linarith : (k + 1 : ℝ) ≤ 2 * k)
  rw [log_mul (by positivity) (by positivity)] at hc
  have he' := mul_le_mul_of_nonneg_right he hx.le
  rw [loss, add_mul, add_mul, div_mul_cancel₀ _ hx.ne', mul_assoc (2 : ℝ),
    show r * log p⁻¹ / k * (k * p) = r * p * log p⁻¹ by field_simp,
    log_mul (by positivity) hp.ne', log_inv p] at he'
  rw [log_inv p] at hd hb hr hl
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_pow, Nat.cast_ofNat, ← log_le_log_iff (by positivity) hw, log_pow,
    Nat.cast_add, Nat.cast_one]
  linarith only [hr, he', hl, hc, mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ r * p),
    mul_le_mul_of_nonneg_left hd hx.le, mul_le_mul_of_nonneg_left hy
      (by positivity : 0 ≤ k * p * (1 + log 3))]

end Layers

end StabCode.Memory
