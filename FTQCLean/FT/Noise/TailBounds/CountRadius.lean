/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.TailBounds.CountDeviation
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Inverting the count exponent

When the allowed probability is `exp(-x)` and the mean budget is
`m = nq`, the transition is at `y ≥ m` solving `F(m,y) = x`.
This file bounds the unique solution explicitly, including the regime
`x ≫ m` in which only a small number of very rare events matter.
-/

open Real Filter Topology

namespace IsLocalStochastic.Count

noncomputable section

variable {m x y z : ℝ}

theorem deviation_strict (hm : 0 < m) :
    StrictMonoOn (deviation m) (Set.Ici m) := by
  intro y hy z _ hz
  have h₁ : m ≤ y := hy
  have h₂ := hm.trans_le h₁
  have h₃ := h₂.trans hz
  have hh := deviation_incr hm h₂ hz.le
  have hp : 0 < z-y := sub_pos.mpr hz
  have ha := mul_nonneg hp.le (log_nonneg ((one_le_div hm).mpr h₁))
  have hb : 0 < (z-y)^2 / (z+y) := by positivity
  linarith only [hh,ha,hb]

theorem deviation_self (hm : 0 < m) : deviation m m = 0 := by
  simp [deviation, hm.ne']

theorem deviation_large (hm : 0 < m) (hx : 0 ≤ x) :
    x ≤ deviation m (m + √(2*m*x) + x) := by
  let r := √(2*m*x)
  have hr : 0 ≤ r := sqrt_nonneg _
  have he : r^2 = 2*m*x := sq_sqrt (by positivity)
  have hz : m ≤ m+r+x := by linarith
  have h := deviation_incr hm hm hz
  rw [deviation_self hm, div_self hm.ne', log_one, mul_zero, add_zero, zero_add] at h
  refine le_trans ?_ h
  rw [le_div_iff₀ (by positivity)]
  nlinarith only [he,mul_nonneg hx hr]

theorem existsUnique_radius (hm : 0 < m) (hx : 0 ≤ x) :
    ∃! y, m ≤ y ∧ deviation m y = x := by
  let z := m + √(2*m*x) + x
  have hz : m ≤ z := by unfold z; linarith [sqrt_nonneg (2*m*x)]
  have hc : ContinuousOn (deviation m) (Set.Icc m z) := by
    have h : ∀ y ∈ Set.Icc m z, y/m ≠ 0 := fun y hy => (div_pos (hm.trans_le hy.1) hm).ne'
    unfold deviation
    exact ((continuousOn_id.mul ((continuousOn_id.div_const m).log h)).sub
      continuousOn_id).add continuousOn_const
  obtain ⟨y,hy,he⟩ := intermediate_value_Icc hz hc (show x ∈
      Set.Icc (deviation m m) (deviation m z) from
        ⟨(deviation_self hm).trans_le hx,deviation_large hm hx⟩)
  refine ⟨y,⟨hy.1,he⟩,?_⟩
  exact fun u hu => (deviation_strict hm).injOn hu.1 hy.1 (hu.2.trans he.symm)

/-- Sizing parameter at mean budget `m` and natural-log precision `x`.
Its value outside `m > 0` and `x ≥ 0` is immaterial. -/
def radius (m x : ℝ) : ℝ :=
  if h : 0 < m ∧ 0 ≤ x then (existsUnique_radius h.1 h.2).choose else 0

theorem radius_spec (hm : 0 < m) (hx : 0 ≤ x) :
    m ≤ radius m x ∧ deviation m (radius m x) = x := by
  rw [radius, dite_eq_left ⟨hm,hx⟩]
  exact (existsUnique_radius hm hx).choose_spec.1

theorem radius_le_iff (hm : 0 < m) (hx : 0 ≤ x) (hy : m ≤ y) :
    radius m x ≤ y ↔ x ≤ deviation m y := by
  have h := radius_spec hm hx
  exact ((deviation_strict hm).le_iff_le h.1 hy).symm.trans (by rw [h.2])

theorem radius_upper (hm : 0 < m) (hx : 0 ≤ x) :
    radius m x ≤ m + √(2*m*x) + x :=
  (radius_le_iff hm hx (by linarith [sqrt_nonneg (2*m*x)])).mpr (deviation_large hm hx)

/-- Rare-report estimates. The relative gap is of order
`log log(x/m) / log(x/m)` when the ratio `x/m` is large. -/
theorem radius_rare (hm : 0 < m) (hx : 0 < x) (hl : 2 ≤ log (x / m)) :
    x / log (x / m) ≤ radius m x ∧
      radius m x * (log (x / m) - log (log (x / m)) - 1) ≤ x := by
  have h₁ : 0 < log (x/m) := by linarith
  have h₂ : m ≤ x := (one_le_div hm).mp ((log_pos_iff (by positivity)).mp h₁).le
  have h₃ : radius m x ≤ x := by
    apply (radius_le_iff hm hx.le h₂).mpr
    unfold deviation
    nlinarith only [hm, mul_le_mul_of_nonneg_left hl hx.le]
  obtain ⟨ha,hb⟩ := radius_spec hm hx.le
  have hc := hm.trans_le ha
  unfold deviation at hb
  have ht : x / log (x/m) ≤ radius m x := by
    rw [div_le_iff₀ h₁]
    have hh := log_le_log (div_pos hc hm) (div_le_div_of_nonneg_right h₃ hm.le)
    linarith only [hb,ha,mul_le_mul_of_nonneg_left hh hc.le]
  refine ⟨ht,?_⟩
  have hh := log_le_log (div_pos (div_pos hx h₁) hm) (div_le_div_of_nonneg_right ht hm.le)
  rw [div_right_comm, log_div (by positivity) h₁.ne'] at hh
  linarith only [hm,hb,mul_le_mul_of_nonneg_left hh hc.le]

variable {ι : Type*} {l : Filter ι} {M X : ι → ℝ}

/-- Relative fluctuations vanish when precision is small compared with the mean. -/
theorem tendsto_radius_mean (hm : ∀ᶠ i in l, 0 < M i)
    (hx : ∀ᶠ i in l, 0 ≤ X i) (hr : Tendsto (fun i => X i / M i) l (𝓝 0)) :
    Tendsto (fun i => radius (M i) (X i) / M i) l (𝓝 1) := by
  have hu : Tendsto (fun i => 1 + √(2*(X i/M i)) + X i/M i) l (𝓝 1) := by
    simpa using (((hr.const_mul 2).sqrt.const_add 1).add hr)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [hm,hx] with i hi hj
    exact (one_le_div hi).mpr (radius_spec hi hj).1
  filter_upwards [hm,hx] with i hi hj
  refine (div_le_div_of_nonneg_right (radius_upper hi hj) hi.le).trans_eq ?_
  rw [add_div, add_div, div_self hi.ne']
  have he : √(2*M i*X i) / M i = √(2*(X i/M i)) := by
    rw [← Real.sqrt_sq hi.le, ← Real.sqrt_div (by positivity)]
    congr 1
    rw [Real.sqrt_sq hi.le]
    field_simp
  rw [he]

/-- Uniform rare regime, with a possibly vanishing mean. -/
theorem tendsto_radius_rare (hm : ∀ᶠ i in l, 0 < M i)
    (hr : Tendsto (fun i => X i / M i) l atTop) :
    Tendsto (fun i => radius (M i) (X i) / (X i / log (X i / M i))) l (𝓝 1) := by
  let L (i : ι) := log (X i / M i)
  have hl : Tendsto L l atTop := tendsto_log_atTop.comp hr
  have ha : Tendsto (fun i => log (L i) / L i) l (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hl
  have hb : Tendsto (fun i => 1 - log (L i) / L i - 1 / L i) l (𝓝 1) := by
    simpa using (ha.const_sub 1).sub (hl.const_div_atTop 1)
  have hc : Tendsto (fun i => 1 / (1 - log (L i) / L i - 1 / L i)) l (𝓝 1) := by
    simpa only [one_div, inv_one] using hb.inv₀ one_ne_zero
  have hp : ∀ᶠ i in l, 0 < X i := by
    filter_upwards [hm,hr.eventually (eventually_gt_atTop 0)] with i hi hj
    simpa using (lt_div_iff₀ hi).mp hj
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc ?_ ?_
  · filter_upwards [hm,hp,hl.eventually (eventually_ge_atTop 2)] with i hi hj hk
    exact (one_le_div (div_pos hj (show 0 < L i by linarith))).mpr (radius_rare hi hj hk).1
  filter_upwards [hm,hp,hl.eventually (eventually_ge_atTop 2),hb.eventually
    (lt_mem_nhds zero_lt_one)] with i hi hj hk hh
  have hl' : 0 < L i := by linarith
  rw [le_div_iff₀ hh]
  calc
    _ = radius (M i) (X i) * (L i - log (L i) - 1) / X i := by
      change radius (M i) (X i) / (X i / L i) * _ = _
      field_simp
    _ ≤ 1 := (div_le_one hj).mpr (radius_rare hi hj hk).2

end

end IsLocalStochastic.Count
