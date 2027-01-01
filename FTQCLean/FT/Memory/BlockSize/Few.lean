/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Memory.CheckBudget.GridScale

/-!
# Integer steps in the minimum high-rate memory size

The number of correctable errors need not grow. When the logarithmic
demand measured in units of log inverse load lies strictly between `s`
and `s+1`, the converse costs at least `s` nominal steps to leading
order. An aligned grid costs exactly the number of paid moments. In
the one-error window this pins down the optimum to leading order.
-/

open Filter Real Topology QCode.PowerChecks

namespace StabCode.Memory

variable {α : Type*} {l : Filter α} {A M : α → ℕ} {P E : α → ℝ} {s : ℕ} {τ γ : ℝ}

theorem HighRate.depth_limit (h : HighRate l A P)
    (hu : Tendsto (fun i => load (A i) (P i)) l (𝓝 0)) :
    Tendsto (fun i => depth (A i) (P i)) l atTop :=
  tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hu,h.load_range.mono fun _ hi => hi.1⟩))

private theorem step_window (h : HighRate l A P)
    (hu : Tendsto (fun i => load (A i) (P i)) l (𝓝 0))
    (hz : Tendsto (fun i => demand (M i) (E i) / depth (A i) (P i)) l (𝓝 τ))
    (hl : (s : ℝ) < τ) (hh : τ < (s : ℝ) + 1) :
    ∀ᶠ i in l, dimension 2 s ≤ Nat.log 2 (A i) ∧ RateGrid.extra s ≤ Nat.log 2 (A i) ∧
      log 2 + s * (depth (A i) (P i) + log 8) < demand (M i) (E i) ∧
      demand (M i) (E i) ≤ (s + (1 : ℝ)) * (depth (A i) (P i) - log 12) := by
  have hd := h.depth_limit hu
  have h₁ := (hd.const_div_atTop (log 2 + s * log 8)).const_add (s : ℝ)
  have h₂ := (hd.const_div_atTop ((s + (1 : ℝ)) * log 12)).const_sub (s + (1 : ℝ))
  rw [add_zero] at h₁
  rw [sub_zero] at h₂
  filter_upwards [(bit_growth h.growth).eventually (eventually_ge_atTop (dimension 2 s)),
    (bit_growth h.growth).eventually (eventually_ge_atTop (RateGrid.extra s)),
    hd.eventually (eventually_gt_atTop 0),h₁.eventually_lt hz hl,hz.eventually_lt h₂ hh]
    with i hd hx hp h₃ h₄
  rw [lt_div_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne'] at h₃
  rw [div_lt_iff₀ hp,sub_mul,div_mul_cancel₀ _ hp.ne'] at h₄
  exact ⟨hd,hx,by linarith only [h₃],by linarith only [h₄]⟩

variable {I D : α → Type*} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  [∀ i, Nonempty (I i)] [∀ i, DecidableEq (D i)]

/-- **Bounded-radius interval.** The leading constants of its two
endpoints are `s` and `count 2 2 s = ⌊3s/2⌋`. -/
theorem HighRate.few (h : HighRate l A P) (schedule : ∀ i, I i → D i) (hs : 1 ≤ s)
    (hu : Tendsto (fun i => load (A i) (P i)) l (𝓝 0))
    (he : ∀ᶠ i in l, 0 < E i ∧ E i < 1 / 2 ∧ 2 * E i < Fintype.card (I i) * P i)
    (hz : Tendsto (fun i => demand (Fintype.card (I i)) (E i) / depth (A i) (P i)) l (𝓝 τ))
    (hl : (s : ℝ) < τ) (hh : τ < (s : ℝ) + 1) :
    ∀ᶠ i in l,
      let n := minimumBlock (A i) (schedule i) (P i) (E i)
      AtDensity n (A i) (schedule i) (P i) (E i) ∧
      AtDensity (RateGrid.plan (A i) s) (A i) (schedule i) (P i) (E i) ∧
      A i * lowerBudget (Nat.log 2 (A i)) * s ≤ n ∧ n ≤ RateGrid.plan (A i) s := by
  filter_upwards [h.growth.eventually (eventually_ge_atTop 16),h.positive,h.load_range,
    (tendsto_nhds_of_tendsto_nhdsWithin h.noise).eventually_lt_const zero_lt_one,he,
    step_window h hu hz hl hh] with i ha hp hρ hp' hi hw
  exact sparse_interval (schedule i) ha hp hp'.le hρ.1 hρ.2.le hi.1 hi.2.1 hi.2.2 hs
    hw.1 hw.2.1 hw.2.2.1 hw.2.2.2

/-- On the first step the check budget is necessary by single-error
packing alone, and a grid attains it to leading order. -/
theorem HighRate.one_step (h : HighRate l A P) (schedule : ∀ i, I i → D i)
    (hu : Tendsto (fun i => load (A i) (P i)) l (𝓝 0))
    (he : ∀ᶠ i in l, 0 < E i ∧ E i < 1 / 2 ∧ 2 * E i < Fintype.card (I i) * P i)
    (hz : Tendsto (fun i => demand (Fintype.card (I i)) (E i) / depth (A i) (P i)) l (𝓝 τ))
    (hl : 1 < τ) (hh : τ < 2) :
    Tendsto (fun i => (minimumBlock (A i) (schedule i) (P i) (E i) : ℝ) / unitSites (A i))
      l (𝓝 1) := by
  have ht := h.few schedule (le_refl 1) hu he hz (by simpa) (by norm_num; exact hh)
  have h₁ := RateGrid.fixed_cost h.growth (le_refl 1)
  rw [show count 2 2 1 = 1 by decide,Nat.cast_one] at h₁
  refine (h.step_ratio h.lower_size).squeeze' h₁ ?_ ?_
  · filter_upwards [ht] with i hi
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (by simpa using hi.2.2.1))
      (Nat.cast_nonneg _)
  filter_upwards [ht] with i hi
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hi.2.2.2) (Nat.cast_nonneg _)

/-- In particular, noise of log exponent `γ>2` and per-stage risk
of the same log exponent require just one nominal step. -/
theorem PowerNoise.one_step (h : PowerNoise l A P γ) (schedule : ∀ i, I i → D i)
    (hg : 2 < γ)
    (he : ∀ᶠ i in l, 0 < E i ∧ E i < 1 / 2 ∧ 2 * E i < Fintype.card (I i) * P i)
    (hz : Tendsto (fun i => demand (Fintype.card (I i)) (E i) / log (A i)) l (𝓝 γ)) :
    Tendsto (fun i => (minimumBlock (A i) (schedule i) (P i) (E i) : ℝ) / unitSites (A i))
      l (𝓝 1) := by
  have hg' := sub_pos.mpr h.superlinear
  refine h.high.one_step schedule h.load_zero he (τ := γ / (γ - 1)) ?_ ?_ ?_
  · refine (hz.div h.load_log hg'.ne').congr' ?_
    filter_upwards [(log_growth h.growth).eventually (eventually_gt_atTop 0)] with i hi
    exact div_div_div_cancel_right₀ hi.ne' _ _
  · rw [lt_div_iff₀ hg']; linarith
  rw [div_lt_iff₀ hg']; linarith

end StabCode.Memory
