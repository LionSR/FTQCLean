/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Erasure.Width

/-!
# Excess physical qubits away from half erasure

If the erasure rate stays strictly below one half, the leading
excess over the capacity budget is
`2√(2 k p (1-p) l log(2) / (1-2p)³)`. This also applies to falling
erasure rates when the precision is small relative to the variance.
-/

open Filter Real
open scoped Topology

namespace Capacity.Erasure

noncomputable section

variable {ι : Type*} {f : Filter ι} {N K L : ι → ℕ} {P : ι → ℝ} {c : ℝ}

/-- The physical fluctuation scale in input parameters. -/
def widthScale (k l : ℕ) (p : ℝ) :=
  scale k l p / ((1 - 2*p) * √(1 - 2*p))

private theorem base (h : Moderate f N L P)
    (hc : c < 1 / 2) (hp : ∀ᶠ i in f, P i ≤ c)
    (hg : Tendsto (fun i => gap (N i) (K i) (L i) (P i)) f (𝓝 (2 * √(2 * log 2)))) :
    Tendsto (fun i => (K i : ℝ) / (N i * (1 - 2 * P i))) f (𝓝 1) := by
  have hs : Tendsto (fun i => scale (N i) (L i) (P i) / (N i * (1 - 2 * P i))) f
      (𝓝 0) := by
    have hc' : 0 < 1 - 2*c := by linarith
    have ht := h.small_scale.div_const (1 - 2*c)
    rw [zero_div] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
    · filter_upwards [hp] with i hi
      have : 0 < 1 - 2 * P i := by linarith
      exact div_nonneg (sqrt_nonneg _) (by positivity)
    filter_upwards [h.valid,h.positive,hp] with i hi hv hq
    have hb : countVariance (N i) (P i) ≤ N i :=
      (mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg _) hi.2.1.le)
        (sub_le_self _ hi.2.1.le)).trans (mul_le_of_le_one_right (Nat.cast_nonneg _) hi.2.2.le)
    have hv' := hv.1
    rw [div_div]
    exact div_le_div_of_nonneg_left (sqrt_nonneg _) (by positivity)
      (mul_le_mul hb (by linarith) hc'.le (by positivity))
  have ht := (hg.mul hs).const_sub 1
  rw [mul_zero,sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [h.valid,h.positive,hp] with i hi hv hq
  have he : 0 < 1 - 2 * P i := by linarith
  have hn := hi.1
  have hx := hv.2.2
  unfold gap
  field_simp
  ring

private theorem invert (h : Moderate f N L P) (hk : ∀ᶠ i in f, 0 < K i)
    (hc : c < 1 / 2) (hp : ∀ᶠ i in f, P i ≤ c)
    (hg : Tendsto (fun i => gap (N i) (K i) (L i) (P i)) f (𝓝 (2 * √(2 * log 2)))) :
    Tendsto (fun i => excess (N i) (K i) (P i) / widthScale (K i) (L i) (P i))
      f (𝓝 (2 * √(2 * log 2))) := by
  have ht := hg.div (base h hc hp hg).sqrt (by simp)
  rw [sqrt_one,div_one] at ht
  refine ht.congr' ?_
  filter_upwards [h.valid,h.positive,hp,hk] with i hi hv hq hj
  have he : 0 < 1 - 2 * P i := by linarith
  have hn := hi.1
  have hl := hv.2.1
  have h₁ := hi.2.1
  have h₂ := sub_pos.mpr hi.2.2
  have h (m : ℕ) : scale m (L i) (P i) =
      √m * √(P i * (1 - P i)) * √(L i : ℝ) := by
    rw [scale,countVariance,mul_assoc (m : ℝ) (P i),sqrt_mul (by positivity),
      sqrt_mul (by positivity)]
  simp only [Pi.div_apply]
  rw [gap,widthScale,excess,h,h,sqrt_div (by positivity),sqrt_mul (x := (N i : ℝ))
    (by positivity)]
  field_simp
  ring

/-- **Minimum and sufficient physical overhead, with the sharp constant.** -/
theorem physical_scaling (h : Moderate f K L P) (hc : c < 1 / 2) (hp : ∀ᶠ i in f, P i ≤ c) :
    Tendsto (fun i => excess (minimum (K i) (L i) (P i)) (K i) (P i) /
      widthScale (K i) (L i) (P i)) f (𝓝 (2 * √(2 * log 2))) ∧
    Tendsto (fun i => excess (provision (K i) (L i) (P i)) (K i) (P i) /
      widthScale (K i) (L i) (P i)) f (𝓝 (2 * √(2 * log 2))) := by
  have hq := hp.mono fun _ hi => hi.trans_lt hc
  have hk := h.valid.mono fun _ hi => hi.1
  have hm := h.minimum hq
  obtain ⟨ha,hb⟩ := width_limits hm hq hk
  refine ⟨invert hm hk hc hp ha,invert (hm.increase ?_) hk hc hp hb⟩
  filter_upwards [h.valid,hq] with i hi hj
  exact minimum_le_provision _ _ hi.2.1 hj

end

end Capacity.Erasure
