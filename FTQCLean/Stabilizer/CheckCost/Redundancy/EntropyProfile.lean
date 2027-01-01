/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.PairLayer.LayerScale
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Logarithmic redundancy with a prescribed constant multiplier

Fix `0 < p < 1/2`. Allow about `log n / H(p)` checks with natural
logarithms throughout. The sharp syndrome weight scale is then `pr`.
Every multiplier strictly above one on `log₂ n` occurs this way.
-/

open Filter Real Topology

namespace StabCode

variable {α : Type*} {l : Filter α} {N R : α → ℕ} {X : α → ℝ} {p : ℝ}

namespace LayerScale

/-- Infer the crossing from a limiting entropy profile. This also
applies when the fraction of set syndrome bits tends to zero. -/
theorem of_profile (h : SmallChecks l N R) (hg : Tendsto X l atTop)
    (ht : Tendsto (fun i => X i / R i) l (𝓝 p)) (hp : 0 ≤ p) (hp' : p < 1 / 2)
    (F : ℝ → ℝ)
    (hf : ∀ a, 0 < a → a * p < 1 / 2 →
      Tendsto (fun i => R i * binEntropy (a * X i / R i) / log (N i)) l (𝓝 (F a)))
    (hlo : ∀ a, 0 < a → a < 1 → F a < 1)
    (hhi : ∀ a, 1 < a → a * p < 1 / 2 → 1 < F a) :
    LayerScale l N R X := by
  have room (a : ℝ) (ha : a * p < 1 / 2) : ∀ᶠ i in l, 2 * (a * X i + 2) < R i := by
    have hi := (ht.const_mul a).add (h.checks.const_div_atTop 2)
    rw [add_zero] at hi
    filter_upwards [hi.eventually (gt_mem_nhds ha),
      h.checks.eventually (eventually_gt_atTop 0)] with i hx hr
    rw [← mul_div_assoc, ← add_div, div_lt_iff₀ hr] at hx
    linarith
  apply of_crossing h hg
  · intro a ha ha'
    have hx : a * p < 1 / 2 := by nlinarith
    filter_upwards [room a hx, (hf a ha hx).eventually (gt_mem_nhds (hlo a ha ha')),
      h.bits.eventually (eventually_gt_atTop 0)] with i hi hu hn
    exact ⟨by linarith, ((div_lt_one hn).mp hu).le⟩
  intro b hb
  let c := 1 + min (b - 1) (1 / 2 - p)
  have hc : 1 < c := lt_add_of_pos_right _ (lt_min (by linarith) (by linarith))
  have hc' : c ≤ b := by unfold c; linarith [min_le_left (b - 1) (1 / 2 - p)]
  have hc'' : c * p < 1 / 2 := by
    have hh : c - 1 ≤ 1 / 2 - p := by unfold c; rw [add_sub_cancel_left]; exact min_le_right _ _
    nlinarith
  obtain ⟨d, hd, hd'⟩ := exists_between (hhi c hc hc'')
  refine ⟨c, d, hc, hc', hd, ?_⟩
  filter_upwards [room c hc'', (hf c (by linarith) hc'').eventually (lt_mem_nhds hd'),
    h.bits.eventually (eventually_gt_atTop 0)] with i hi hu hn
  exact ⟨hi.le, ((lt_div_iff₀ hn).mp hu).le⟩

/-- Positive finite limit of the natural log length per check
already implies all the growth hypotheses on `N` and `R`. -/
theorem small_of_log {c : ℝ} (hn : Tendsto N l atTop) (hc : 0 < c)
    (hr : Tendsto (fun i => log (N i) / R i) l (𝓝 c)) :
    SmallChecks l N R := by
  have h₀ := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)
  have h₂ : Tendsto (fun i => (R i : ℝ)) l atTop := by
    refine ((hr.inv₀ hc.ne').pos_mul_atTop (inv_pos.mpr hc) h₀).congr' ?_
    filter_upwards [h₀.eventually (eventually_gt_atTop 0)] with i hx
    change (log (N i) / R i)⁻¹ * log (N i) = (R i : ℝ)
    change 0 < log (N i) at hx
    rw [inv_div, div_mul_cancel₀ _ hx.ne']
  refine ⟨hn, tendsto_natCast_atTop_iff.mp h₂, ?_⟩
  have h₃ : Tendsto (fun i => log (R i) / R i) l (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp h₂
  have hh := h₃.div hr hc.ne'
  rw [zero_div] at hh
  refine hh.congr' ?_
  filter_upwards [h₂.eventually (eventually_gt_atTop 0)] with i hi
  rw [Pi.div_apply, div_div_div_cancel_right₀ hi.ne']

/-- **Sharp scale at every strictly super-Hamming constant.**
Only convergence of `log n/r` is assumed in addition to `n → ∞`. -/
theorem logarithmic (hn : Tendsto N l atTop) (hp : 0 < p) (hp' : p < 1 / 2)
    (hr : Tendsto (fun i => log (N i) / R i) l (𝓝 (binEntropy p))) :
    LayerScale l N R (fun i => p * R i) := by
  have he := binEntropy_pos hp (by linarith)
  have h := small_of_log hn he hr
  have hg := h.checks.const_mul_atTop hp
  have ht : Tendsto (fun i => p * R i / R i) l (𝓝 p) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h.checks.eventually (eventually_gt_atTop 0)] with i hi
    rw [mul_div_cancel_right₀ _ hi.ne']
  refine of_profile h hg ht hp.le hp' (fun a => binEntropy (a * p) / binEntropy p) ?_ ?_ ?_
  · intro a _ _
    refine (tendsto_const_nhds.div hr he.ne').congr' ?_
    filter_upwards [h.checks.eventually (eventually_gt_atTop 0)] with i hi
    rw [Pi.div_apply, ← mul_assoc a, mul_div_cancel_right₀ _ hi.ne', div_div_eq_mul_div,
      mul_comm _ (R i : ℝ)]
  · intro a ha ha'
    apply (div_lt_one he).mpr
    exact binEntropy_strictMonoOn ⟨by positivity, by norm_num; nlinarith⟩
      ⟨hp.le, by norm_num; linarith⟩ (by nlinarith)
  intro a ha ha'
  apply (one_lt_div he).mpr
  exact binEntropy_strictMonoOn ⟨hp.le, by norm_num; linarith⟩
    ⟨by have : 0 < a := by linarith
        positivity, by norm_num; linarith⟩ (by nlinarith)

/-- Every multiplier `a > 1` on `log₂ n` determines a unique set-bit
fraction in the lower half of the entropy curve. -/
theorem fraction {a : ℝ} (ha : 1 < a) :
    ∃! p : ℝ, 0 < p ∧ p < 1 / 2 ∧ binEntropy p = log 2 / a := by
  have h : 0 < log 2 / a := div_pos (log_pos (by norm_num)) (by linarith)
  have h' : log 2 / a < log 2 := div_lt_self (log_pos (by norm_num)) ha
  obtain ⟨p, hp, he⟩ := intermediate_value_Icc (f := binEntropy) (a := (0 : ℝ)) (b := 2⁻¹)
    (by norm_num) binEntropy_continuous.continuousOn
    (show log 2 / a ∈ Set.Icc (binEntropy 0) (binEntropy 2⁻¹) by
      simpa only [binEntropy_zero, binEntropy_two_inv, Set.mem_Icc] using And.intro h.le h'.le)
  refine ⟨p, ⟨?_, ?_, he⟩, ?_⟩
  · exact hp.1.lt_of_ne fun hh => by rw [← hh, binEntropy_zero] at he; linarith
  · rw [one_div]
    exact hp.2.lt_of_ne fun hh => by rw [hh, binEntropy_two_inv] at he; linarith
  rintro q ⟨hq, hq', he'⟩
  exact binEntropy_strictMonoOn.injOn ⟨hq.le, by rw [← one_div]; exact hq'.le⟩
    hp (he'.trans he.symm)

end LayerScale
end StabCode
