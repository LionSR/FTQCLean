/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Erasure.Optimum

/-!
# Scaling of the finite erasure bounds

The loss probability may vary with the block length. After centering
at `2np` and dividing by `√(np(1-p)l)`, both margins tend to
`2√(2 log 2)` when `l → ∞` and `l = o(np(1-p))`.
-/

open Filter Real IsLocalStochastic
open scoped Topology

namespace Capacity.Erasure

noncomputable section

variable {ι : Type*} {f : Filter ι} {N L : ι → ℕ} {P : ι → ℝ}

/-- Square root of variance times the number of requested error bits. -/
def scale (n l : ℕ) (p : ℝ) : ℝ := √(countVariance n p * l)

/-- Moderate deviations, including falling erasure probabilities. -/
structure Moderate (f : Filter ι) (N L : ι → ℕ) (P : ι → ℝ) : Prop where
  valid : ∀ᶠ i in f, 0 < N i ∧ 0 < P i ∧ P i < 1
  growth : Tendsto L f atTop
  small : Tendsto (fun i => L i / countVariance (N i) (P i)) f (𝓝 0)

namespace Moderate

variable (h : Moderate f N L P)
include h

theorem positive : ∀ᶠ i in f,
    0 < countVariance (N i) (P i) ∧ 0 < (L i : ℝ) ∧ 0 < scale (N i) (L i) (P i) := by
  filter_upwards [h.valid,h.growth.eventually (eventually_gt_atTop 0)] with i hi hl
  have hv : 0 < countVariance (N i) (P i) :=
    mul_pos (mul_pos (Nat.cast_pos.mpr hi.1) hi.2.1) (sub_pos.mpr hi.2.2)
  exact ⟨hv,by positivity,by unfold scale; positivity⟩

theorem inv_length : Tendsto (fun i => 1 / (L i : ℝ)) f (𝓝 0) :=
  (tendsto_natCast_atTop_atTop.comp h.growth).const_div_atTop 1

theorem small_scale :
    Tendsto (fun i => scale (N i) (L i) (P i) / countVariance (N i) (P i)) f (𝓝 0) := by
  have hh := h.small.sqrt
  rw [sqrt_zero] at hh
  refine hh.congr' ?_
  filter_upwards [h.positive] with i hi
  have hv := hi.1
  rw [scale,sqrt_div (by positivity),sqrt_mul hv.le]
  have hp := sqrt_pos_of_pos hv
  field_simp
  rw [sq_sqrt hv.le]

theorem small_bits :
    Tendsto (fun i => L i / scale (N i) (L i) (P i)) f (𝓝 0) := by
  refine h.small_scale.congr' ?_
  filter_upwards [h.positive] with i hi
  have hv := hi.1
  have hl := hi.2.1
  have hs := hi.2.2
  field_simp
  rw [scale,sq_sqrt (by positivity)]

theorem inv_scale : Tendsto (fun i => 1 / scale (N i) (L i) (P i)) f (𝓝 0) := by
  have ht := h.inv_length.mul h.small_bits
  rw [zero_mul] at ht
  refine ht.congr' ?_
  filter_upwards [h.positive] with i hi
  have hl := hi.2.1
  field_simp

theorem demand :
    Tendsto (fun i => logDemand (L i) / L i) f (𝓝 (log 2)) := by
  have ht := tendsto_const_nhds (x := log 2) |>.sub (h.inv_length.const_mul (log 8))
  rw [mul_zero,sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [h.positive] with i hi
  have hl := hi.2.1
  unfold logDemand
  field_simp

theorem budget :
    Tendsto (fun i => logBudget (L i) / L i) f (𝓝 (log 2)) := by
  have ht := tendsto_const_nhds (x := log 2) |>.add (h.inv_length.const_mul (log 2))
  rw [mul_zero,add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [h.positive] with i hi
  have hl := hi.2.1
  unfold logBudget
  push_cast
  field_simp

theorem log_small {X : ι → ℝ} {c : ℝ} (hx : Tendsto (fun i => X i / L i) f (𝓝 c)) :
    Tendsto (fun i => X i / scale (N i) (L i) (P i)) f (𝓝 0) := by
  have ht := hx.mul h.small_bits
  rw [mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [h.positive] with i hi
  have hl := hi.2.1
  field_simp

theorem root {X : ι → ℝ} (hx : Tendsto (fun i => X i / L i) f (𝓝 (log 2)))
    (hp : ∀ᶠ i in f, 0 < X i) :
    Tendsto (fun i => √(2 * N i * P i * (1 - P i) * X i) /
      scale (N i) (L i) (P i)) f (𝓝 (√(2 * log 2))) := by
  refine (hx.const_mul 2).sqrt.congr' ?_
  filter_upwards [h.positive,h.valid,hp] with i hi hv hx
  have hv' := hi.1
  have hh := hv.2.1
  have hh' := sub_pos.mpr hv.2.2
  have hl := hi.2.1
  rw [scale,← sqrt_div (by positivity)]
  congr 1
  rw [show 2 * N i * P i * (1 - P i) * X i =
    2 * countVariance (N i) (P i) * X i by unfold countVariance; ring]
  field_simp

theorem demand_positive : ∀ᶠ i in f, 0 < logDemand (L i) :=
  (h.growth.eventually (eventually_ge_atTop 4)).mono fun _ hi => logDemand_pos hi

theorem radius_small :
    Tendsto (fun i => tiltRadius (N i) (L i) (P i) / scale (N i) (L i) (P i)) f (𝓝 0) := by
  have ht := (h.inv_length.add ((h.root h.demand h.demand_positive).mul h.inv_scale)).sqrt
  have hu := ht.const_mul 2
  rw [mul_zero,add_zero,sqrt_zero,mul_zero] at hu
  refine hu.congr' ?_
  filter_upwards [h.positive] with i hi
  have hv := hi.1
  have hl := hi.2.1
  have hs := hi.2.2
  rw [tiltRadius,mul_div_assoc]
  rw [show ∀ x : ℝ, √(countVariance (N i) (P i) + √x) / scale (N i) (L i) (P i) =
      √((countVariance (N i) (P i) + √x) / scale (N i) (L i) (P i)^2) by
    intro x
    rw [sqrt_div (by positivity),sqrt_sq hs.le]]
  congr 2
  rw [add_div]
  congr 1
  · rw [scale,sq_sqrt (by positivity)]
    field_simp
  field_simp

theorem margin_limit :
    Tendsto (fun i => (erasureMargin (N i) (L i) (P i) + 1 - 2 * N i * P i) /
      scale (N i) (L i) (P i)) f (𝓝 (2 * √(2 * log 2))) := by
  have hu := (h.root h.budget (Eventually.of_forall fun _ => logBudget_pos _)).const_mul 2
  have ht := ((hu.add (h.log_small h.budget)).add h.small_bits).add (h.inv_scale.const_mul 2)
  simp only [mul_zero,add_zero] at ht
  refine ht.congr' <| Eventually.of_forall fun i => ?_
  unfold erasureMargin varianceAllowance
  push_cast
  ring

theorem necessary_limit :
    Tendsto (fun i => (erasureNecessary (N i) (L i) (P i) - 2 * N i * P i) /
      scale (N i) (L i) (P i)) f (𝓝 (2 * √(2 * log 2))) := by
  have hj : Tendsto (fun i => P i * (logDemand (L i) / scale (N i) (L i) (P i))) f
      (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (h.log_small h.demand) ?_ ?_
    · filter_upwards [h.valid,h.demand_positive] with i hi hl
      exact mul_nonneg hi.2.1.le (div_nonneg hl.le (sqrt_nonneg _))
    filter_upwards [h.valid,h.demand_positive] with i hi hl
    exact mul_le_of_le_one_left (div_nonneg hl.le (sqrt_nonneg _)) hi.2.2.le
  have hu := (h.root h.demand h.demand_positive).const_mul 2
  have ht := (hu.sub (h.radius_small.const_mul 4)).sub (hj.const_mul 2)
  simp only [mul_zero,sub_zero] at ht
  refine ht.congr' <| Eventually.of_forall fun i => ?_
  unfold erasureNecessary
  ring

theorem fits {c : ℝ} (hc : c < 1 / 2) (hp : ∀ᶠ i in f, P i ≤ c) :
    ∀ᶠ i in f, erasureMargin (N i) (L i) (P i) + 1 ≤ N i := by
  have ht := h.margin_limit.mul h.small_scale
  rw [mul_zero] at ht
  have hs := ht.eventually (gt_mem_nhds (by linarith : 0 < 1 - 2 * c))
  filter_upwards [hs,h.positive,hp,h.valid] with i hi hv hq hw
  have hb : countVariance (N i) (P i) ≤ N i :=
    (mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg _) hw.2.1.le)
      (sub_le_self _ hw.2.1.le)).trans (mul_le_of_le_one_right (Nat.cast_nonneg _) hw.2.2.le)
  rw [div_mul_div_cancel₀ hv.2.2.ne'] at hi
  have hu := (div_lt_iff₀ hv.1).mp hi
  have hh := mul_le_mul_of_nonneg_left hb (by linarith : 0 ≤ 1 - 2 * c)
  linarith only [hu,hh,mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg (α := ℝ) (N i))]

/-- **Sharp moderate deviation law for arbitrary quantum codes.** The
redundancy is the optimum over all encoders and decoders. The erasure
rate may fall to zero, with `L=o(n p(1-p))` and `L→∞`. -/
theorem optimal {c : ℝ} (hc : c < 1 / 2) (hp : ∀ᶠ i in f, P i ≤ c) :
    Tendsto (fun i => (redundancy (N i) (L i) (P i) - 2 * N i * P i) /
      scale (N i) (L i) (P i)) f (𝓝 (2 * √(2 * log 2))) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h.necessary_limit h.margin_limit ?_ ?_
  · filter_upwards [h.valid,h.growth.eventually (eventually_ge_atTop 4),h.fits hc hp]
      with i hi hl hf
    exact div_le_div_of_nonneg_right
      (sub_le_sub_right (lower hi.1 hl hi.2.1 hi.2.2 hf) _) (sqrt_nonneg _)
  filter_upwards [h.valid,h.growth.eventually (eventually_gt_atTop 0)] with i hi hl
  exact div_le_div_of_nonneg_right (sub_le_sub_right
    (upper (N i) hl hi.2.1 hi.2.2).le _) (sqrt_nonneg _)

end Moderate

end

end Capacity.Erasure
