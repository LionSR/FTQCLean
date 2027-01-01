/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Memory.BlockSize.Steps

/-!
# Matching block-size estimates for long runs

Both finite certificates are compared with the same real-valued
size. The lower estimate is asymptotic to this size. The explicit
construction has ratio `max 1 (2β)`, where `β` measures the size of
the load exponent relative to the log inverse noise. This includes
integer rounding in the sufficient length.
-/

open Filter Topology Real

namespace StabCode.Memory

/-- Logarithmic demand from the number of stages and the risk. -/
noncomputable def demand (m : ℕ) (ε : ℝ) := log (m / ε)

/-- The leading size in the high-rate storage law. -/
noncomputable def leadingSize (a m : ℕ) (p ε : ℝ) :=
  unitSites a * (demand m ε / penalty (load a p))

/-- The real-valued necessary bound from `AtDensity.entropy_cost`. -/
noncomputable def lowerSize (a m : ℕ) (p ε : ℝ) :=
  let w := Nat.log 2 a
  let g := lowerStep a w
  (a : ℝ) * lowerBudget w *
    ((demand m ε + 2 * log (g * p) - log 8) / margin g p)

/-- Sufficient integer length from `collision_plan_works`, at
the canonical choice of the bit parameter. -/
noncomputable def roundedSize (a m : ℕ) (p ε : ℝ) := collisionPlan a (Nat.log 2 a) m p ε

variable {α : Type*} {l : Filter α} {A M : α → ℕ} {P E : α → ℝ} {β : ℝ}

/-- A growing number of nominal steps makes integer rounding negligible.
One block-round already suffices if the risk budget is small enough. -/
structure LongRun (l : Filter α) (A M : α → ℕ) (P E : α → ℝ) : Prop extends HighRate l A P where
  valid : ∀ᶠ i in l, 0 < E i ∧ E i < 1 / 2 ∧ 2 * E i < M i * P i
  many : Tendsto (fun i => demand (M i) (E i) / penalty (load (A i) (P i))) l atTop

theorem HighRate.precision_of_budget (h : HighRate l A P)
    (he : ∀ᶠ i in l, 0 < E i ∧ 2 * E i < M i * P i) :
    Tendsto (fun i => demand (M i) (E i)) l atTop := by
  refine tendsto_atTop_mono' l ?_ h.noise_log
  filter_upwards [he,h.positive] with i hi hp
  have he := hi.1
  apply log_le_log (by positivity)
  rw [le_div_iff₀ he,inv_mul_eq_div,div_le_iff₀ hp]
  linarith [hi.2]

namespace LongRun

variable (h : LongRun l A M P E)

include h

theorem precision : Tendsto (fun i => demand (M i) (E i)) l atTop :=
  h.precision_of_budget (h.valid.mono fun _ hi => ⟨hi.1,hi.2.2⟩)

theorem eventual : ∀ᶠ i in l, 1 ≤ M i ∧ 8 * E i < (M i : ℝ) ∧
    0 < P i ∧ P i ≤ 1 ∧ 0 < penalty (load (A i) (P i)) ∧ 0 < demand (M i) (E i) := by
  filter_upwards [h.valid,h.positive,h.load_range,
    (tendsto_nhds_of_tendsto_nhdsWithin h.noise).eventually_lt_const (by norm_num :
      (0 : ℝ) < 1 / 4),h.precision.eventually (eventually_gt_atTop 0)] with i hi hp hu ht hz
  have hm : 8 * E i < (M i : ℝ) := by
    linarith only [hi.2.2,mul_le_mul_of_nonneg_left ht.le (Nat.cast_nonneg (α := ℝ) (M i))]
  have hM : (0 : ℝ) < M i := by linarith [hi.1]
  exact ⟨by exact_mod_cast (show (0 : ℝ) < M i from hM),hm,hp,by linarith,
    penalty_pos hu.1 hu.2,hz⟩

theorem size_pos : ∀ᶠ i in l, 0 < leadingSize (A i) (M i) (P i) (E i) := by
  filter_upwards [h.eventual,h.sites.eventually (eventually_gt_atTop 0)] with i hi hs
  exact mul_pos (by positivity) (div_pos hi.2.2.2.2.2 hi.2.2.2.2.1)

private theorem log_lower {G : α → ℕ} (hg : ∀ᶠ i in l, InBand (A i) (G i)) :
    Tendsto (fun i => log (G i * P i) / demand (M i) (E i)) l (𝓝 0) := by
  have hd : Tendsto (fun i => margin (G i) (P i) / demand (M i) (E i)) l (𝓝 0) := by
    refine ((h.margin_ratio hg).div_atTop h.many).congr' ?_
    filter_upwards [h.eventual] with i hi
    have hc := hi.2.2.2.2.1
    field_simp
  have ht := (hd.add (h.precision.const_div_atTop 1)).neg
  rw [add_zero,neg_zero] at ht
  refine ht.squeeze' tendsto_const_nhds ?_ ?_
  · filter_upwards [h.eventual,h.step_noise hg] with i hi hs
    have hb := margin_lower hs.1 hs.2.1 (hs.2.2.trans (inv_lt_one_of_one_lt₀
      (by exact_mod_cast hs.1 : (1 : ℝ) < G i)))
    have h₁ := hs.2.1
    have h₂ := hi.2.2.2.2.2
    rw [penalty] at hb
    simp only [← add_div,← neg_div]
    exact div_le_div_of_nonneg_right (by linarith [show (0 : ℝ) ≤ G i * P i by positivity])
      h₂.le
  filter_upwards [h.below hg,h.eventual] with i hu hi
  exact div_nonpos_of_nonpos_of_nonneg (log_nonpos hu.1.le hu.2.le) hi.2.2.2.2.2.le

/-- Asymptotic lower bound. The bound is uniform over all memories
and all assignments of stages to blocks. -/
theorem lower_limit : Tendsto (fun i => lowerSize (A i) (M i) (P i) (E i) /
    leadingSize (A i) (M i) (P i) (E i)) l (𝓝 1) := by
  have h₁ := h.step_ratio h.lower_size
  have h₂ := (((h.log_lower h.lower).const_mul 2).const_add 1).sub
    (h.precision.const_div_atTop (log 8))
  have h₃ := (h.margin_ratio h.lower).inv₀ one_ne_zero
  have hh := (h₁.mul h₂).mul h₃
  norm_num only [mul_zero,add_zero,sub_zero,mul_one,inv_one] at hh
  refine hh.congr' ?_
  filter_upwards [h.eventual] with i hi
  have hz := hi.2.2.2.2.2
  simp only [Nat.cast_mul,inv_div,lowerSize,leadingSize]
  field_simp

private theorem raised :
    Tendsto (fun i => log (2 * (M i : ℝ) / E i) / demand (M i) (E i)) l (𝓝 1) := by
  have ht := (h.precision.const_div_atTop (log 2)).const_add 1
  rw [add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [h.valid,h.eventual] with i hi hv
  have he := hi.1
  have hm := hv.1
  have hz := hv.2.2.2.2.2
  rw [mul_div_assoc,log_mul (by norm_num) (by positivity),add_div,add_comm,
    show log (M i / E i) = demand (M i) (E i) from rfl,div_self hz.ne']

/-- Ratio for the unrounded sufficient step count. -/
private theorem ratio {G : α → ℕ} (hg : ∀ᶠ i in l, InBand (A i) (G i))
    (hb : Tendsto (fun i => penalty (load (A i) (P i)) / log ((P i)⁻¹)) l (𝓝 β)) :
    Tendsto (fun i => (log (2 * (M i : ℝ) / E i) / gain (G i) (P i)) /
      (demand (M i) (E i) / penalty (load (A i) (P i)))) l (𝓝 (max 1 (2 * β))) := by
  have h₁ := h.raised.mul (h.gain_ratio hg hb)
  rw [one_mul] at h₁
  refine h₁.congr' (Eventually.of_forall fun i => ?_)
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

/-- The explicit stabilizer length has ratio `max(1,2β)`. -/
theorem rounded_limit
    (hb : Tendsto (fun i => penalty (load (A i) (P i)) / log ((P i)⁻¹)) l (𝓝 β)) :
    Tendsto (fun i => (roundedSize (A i) (M i) (P i) (E i) : ℝ) /
      leadingSize (A i) (M i) (P i) (E i)) l (𝓝 (max 1 (2 * β))) := by
  have hu := h.ratio h.upper hb
  have ht := h.many.atTop_mul_pos (by positivity) hu
  let t (i : α) := log (2 * (M i : ℝ) / E i) / gain (upperStep (A i) (Nat.log 2 (A i))) (P i)
  have hh : Tendsto t l atTop := by
    refine ht.congr' ?_
    filter_upwards [h.many.eventually (eventually_gt_atTop 0)] with i hi
    exact mul_div_cancel₀ (t i) hi.ne'
  have hr := ((h.step_ratio h.upper).mul (tendsto_nat_ceil_div_atTop.comp hh)).mul hu
  rw [one_mul,one_mul] at hr
  refine hr.congr' ?_
  filter_upwards [hh.eventually (eventually_gt_atTop 0)] with i hi
  simp only [Function.comp_apply,roundedSize,collisionPlan,Nat.cast_mul,leadingSize]
  change _ * ((⌈t i⌉₊ : ℝ) / t i) * (t i / _) = _ * (⌈t i⌉₊ : ℝ) / _
  rw [mul_assoc,div_mul_div_cancel₀ hi.ne',div_mul_div_comm]

end LongRun

end StabCode.Memory
