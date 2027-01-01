/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Memory.BlockSize.Margin
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Stability of the local-stochastic block exponent

The critical regime requires relative error control as the exponent
tends to zero. A change in step size of relative order `o(1-load)`
does not affect the leading cost. This also covers loads tending to
zero arbitrarily fast, when the exponent tends to infinity.
-/

open Real Filter Topology

namespace StabCode.Memory

variable {a b : ℝ}

/-- The quadratic cost near unit load has coefficient one half. -/
theorem penalty_quadratic (ha : 0 < a) (ha' : a ≤ 1) :
    (1 - a)^2 / 2 ≤ penalty a ∧ penalty a ≤ (1 - a)^2 / (2 * a) := by
  refine ⟨(div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)).trans
    (penalty_lower ha ha'),?_⟩
  let f (x : ℝ) := (x⁻¹ - x) / 2 + log x
  have hd (x : ℝ) (hx : x ∈ Set.Icc a 1) :
      HasDerivAt f (-((1 - x)^2) / (2 * x^2)) x := by
    have hp := ha.trans_le hx.1
    have h := ((((hasDerivAt_id' x).inv hp.ne').sub
      (hasDerivAt_id' x)).div_const 2).add (hasDerivAt_log hp.ne')
    apply h.congr_deriv
    field_simp
    ring
  have hh : AntitoneOn f (Set.Icc a 1) := antitoneOn_of_hasDerivWithinAt_nonpos
    (convex_Icc _ _) (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt)
    (fun _ _ => div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  have h := hh (Set.left_mem_Icc.mpr ha') (Set.right_mem_Icc.mpr ha') ha'
  have he : (1 - a)^2 / (2 * a) = (a⁻¹ - a) / 2 - 1 + a := by field_simp; ring
  rw [he,penalty]
  simp only [f,inv_one,sub_self,zero_div,log_one,add_zero] at h
  linarith

theorem penalty_mul (ha : 0 < a) (hb : 0 < b) :
    penalty (a * b) = penalty a + penalty b - (1 - a) * (b - 1) := by
  simp only [penalty,log_mul ha.ne' hb.ne']
  ring

/-- A relative bound with no dependence on the size of the exponent. -/
theorem penalty_change (ha : 0 < a) (ha' : a < 1) (hb : 0 < b) :
    let d := (b - 1) / (1 - a)
    |penalty (a * b) / penalty a - 1| ≤ 2 * (d^2 / b + |d|) := by
  intro d
  have h₁ := sub_pos.mpr ha'
  have h₂ := penalty_pos ha ha'
  have h₃ : 0 ≤ penalty b := by unfold penalty; linarith [log_le_sub_one_of_pos hb]
  have hd : b - 1 = (1 - a) * d := by unfold d; field_simp
  rw [div_sub_one h₂.ne',abs_div,abs_of_pos h₂,div_le_iff₀ h₂,penalty_mul ha hb,
    sub_right_comm,add_sub_cancel_left]
  have hp : 0 ≤ d^2 / b + |d| := by positivity
  refine (abs_sub _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (penalty_quadratic ha ha'.le).1
      (mul_nonneg (by norm_num) hp)))
  rw [abs_of_nonneg h₃,hd,abs_mul,abs_mul,abs_of_pos h₁]
  have h₄ := penalty_upper hb
  rw [sub_sq_comm,hd] at h₄
  exact (add_le_add_left h₄ _).trans_eq (by ring)

variable {α : Type*} {l : Filter α} {u v : α → ℝ} {g : α → ℕ}

/-- The load may approach either endpoint. Only the perturbation
relative to the remaining distance from one must vanish. -/
theorem penalty_stable (hu : ∀ᶠ i in l, 0 < u i ∧ u i < 1)
    (hv : Tendsto v l (𝓝 1))
    (hd : Tendsto (fun i => (v i - 1) / (1 - u i)) l (𝓝 0)) :
    Tendsto (fun i => penalty (u i * v i) / penalty (u i)) l (𝓝 1) := by
  let d (i : α) := (v i - 1) / (1 - u i)
  have hz : Tendsto (fun i => 2 * (d i ^ 2 / v i + |d i|)) l (𝓝 0) := by
    simpa [d] using ((((hd.pow 2).div hv one_ne_zero).add hd.abs).const_mul 2)
  have h := (hu.and (hv.eventually_const_lt (by norm_num : (0 : ℝ) < 1))).mono
    (fun i hi => abs_le.mp (penalty_change hi.1.1 hi.1.2 hi.2))
  refine Tendsto.squeeze' (by simpa using hz.const_sub 1)
    (by simpa using hz.const_add 1) ?_ ?_
  · exact h.mono fun i hi => by unfold d; linarith [hi.1]
  exact h.mono fun i hi => by unfold d; linarith [hi.2]

/-- Exact coefficient of the divergence of storage cost as load
approaches one. -/
theorem penalty_at_one (hu : Tendsto u l (𝓝[<] 1)) :
    Tendsto (fun i => penalty (u i) / (1 - u i)^2) l (𝓝 (1 / 2)) := by
  have ht := tendsto_nhds_of_tendsto_nhdsWithin hu
  have hh : Tendsto (fun i => 1 / (2 * u i)) l (𝓝 (1 / 2)) := by
    simpa only [Pi.div_def,mul_one] using
      (tendsto_const_nhds (x := (1 : ℝ))).div (ht.const_mul 2) (by norm_num)
  have h : ∀ᶠ i in l, 1 / 2 ≤ penalty (u i) / (1 - u i)^2 ∧
      penalty (u i) / (1 - u i)^2 ≤ 1 / (2 * u i) := by
    filter_upwards [hu.eventually self_mem_nhdsWithin,ht.eventually_const_lt zero_lt_one]
      with i hi hp
    change u i < 1 at hi
    have hh₁ := pow_pos (sub_pos.mpr hi) 2
    rw [le_div_iff₀ hh₁,div_le_iff₀ hh₁,one_div,inv_mul_eq_div,one_div,inv_mul_eq_div]
    exact penalty_quadratic hp hi.le
  exact tendsto_const_nhds.squeeze' hh (h.mono fun _ h => h.1) (h.mono fun _ h => h.2)

/-- Multiplicative form of the finite-length correction to the
Poisson exponent. -/
theorem margin_stable (hg : Tendsto g l atTop)
    (hp : ∀ᶠ i in l, 0 < u i ∧ (g i : ℝ) * u i < 1) :
    Tendsto (fun i => margin (g i) (u i) / penalty (g i * u i)) l (𝓝 1) := by
  have hg' : Tendsto (fun i => (g i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hg
  have hi : Tendsto (fun i => 1 + 2 / ((g i : ℝ) - 1)) l (𝓝 1) := by
    have hx : Tendsto (fun i => (g i : ℝ) - 1) l atTop := by
      refine tendsto_atTop.2 fun b => ?_
      filter_upwards [hg'.eventually (eventually_ge_atTop (b + 1))] with i hi using by linarith
    simpa using (hx.const_div_atTop 2).const_add 1
  have h : ∀ᶠ i in l, 1 ≤ margin (g i) (u i) / penalty (g i * u i) ∧
      margin (g i) (u i) / penalty (g i * u i) ≤ 1 + 2 / ((g i : ℝ) - 1) := by
    filter_upwards [hp,hg.eventually (eventually_gt_atTop 1)] with i hi hv
    have h₁ := hi.1
    have h₂ := penalty_pos (by positivity) hi.2
    rw [le_div_iff₀ h₂,div_le_iff₀ h₂,one_mul]
    exact margin_bounds hv h₁ hi.2.le
  exact tendsto_const_nhds.squeeze' hi (h.mono fun _ h => h.1) (h.mono fun _ h => h.2)

end StabCode.Memory
