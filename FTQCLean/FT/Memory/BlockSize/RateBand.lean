/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Memory.BlockSize.Additive
import FTQCLean.FT.Memory.CheckBudget.Tilt
import FTQCLean.FT.Memory.CheckBudget.Fraction

/-!
# A narrower additive band for the minimum check fraction

Measure the price in nats per expected fault. After subtracting
`log(1/p)`, the lower endpoint is `1 + log 3` and the upper endpoint
is `2(1 + log 3)`, up to vanishing errors. The estimates are uniform
in the number of stages and the risk budget in the active regime
`0 < ε < min(1,mp)`. The upper bound gives an explicit block length.
-/

open Filter Real Topology

noncomputable section

namespace StabCode.Memory

namespace Tilt

variable {c p u : ℝ}

/-- The price above `log(1/p)` supplied by the pair bound. -/
def offset : ℝ := 2 * (1 + log 3)

/-- Spend at most an additional `c` nats per expected fault. -/
def slack (c p : ℝ) := c / (log p⁻¹ + 2 * log 3 + 1)

theorem slack_pos (hc : 0 < c) (hp : 0 < p) (hp' : p ≤ 1) : 0 < slack c p := by
  have h₀ : 0 ≤ log p⁻¹ := log_nonneg (by rw [← one_div]; exact (one_le_div hp).mpr hp')
  unfold slack
  positivity

theorem gain_le (hu : 0 < u) : gain u ≤ u := by
  rw [gain, div_le_iff₀ (by positivity)]
  linarith

theorem cost_slack (hc : 0 < c) (hp : 0 < p) (hp' : p ≤ 1) :
    cost p (slack c p) ≤ log p⁻¹ + (offset + c) := by
  have hu := slack_pos hc hp hp'
  have h₀ : 0 ≤ log p⁻¹ := log_nonneg (by rw [← one_div]; exact (one_le_div hp).mpr hp')
  have he : slack c p * (log p⁻¹ + 2 * log 3 + 1) = c := div_mul_cancel₀ _ (by positivity)
  unfold cost offset
  linarith only [gain_le hu, he]

theorem valid (hc : 0 < c) :
    ∀ᶠ p in 𝓝[>] (0 : ℝ), 0 < p ∧ p ≤ 1 ∧
      p * (1 + slack c p) < 1 ∧ p * (log p⁻¹ + (offset + c)) < log 2 := by
  have h₀ : Tendsto (fun p : ℝ => p) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h₁ : ∀ᶠ p in 𝓝[>] (0 : ℝ), 0 < p := self_mem_nhdsWithin
  have hl := tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  have hh := (noise_log_pow h₀ h₁ 1).add (h₀.mul_const (offset + c))
  simp only [pow_one, zero_mul, add_zero, ← mul_add] at hh
  filter_upwards [h₁, h₀.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2),
    hl.eventually (eventually_ge_atTop c), hh.eventually_lt_const
      (log_pos (by norm_num : (1 : ℝ) < 2))] with p hp hp' hl' hv
  have h₃ : 0 < log 3 := by positivity
  have hs : slack c p ≤ 1 := by
    change c ≤ log p⁻¹ at hl'
    rw [slack, div_le_one (by linarith)]
    linarith
  exact ⟨hp, by linarith, by nlinarith, hv⟩

/-- **Finite construction.** The block length is `plan` with the
displayed explicit margin. Code existence uses averaging. -/
theorem fraction_witness {J B : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    [DecidableEq B] (block : J → B) {ε : ℝ} (he : 0 < ε) (he' : ε < 1)
    (hc : 0 < c) (hp : 0 < p) (hp' : p ≤ 1) (hx : p * (1 + slack c p) < 1)
    (hr : p * (log p⁻¹ + (offset + c)) < log 2) :
    let n := plan (Fintype.card J) p (slack c p) ε
    ∃ (S : StabCode (Fin n)) (M : Fin S.rank → Pauli (Fin n)),
      S.IsBasis M ∧ 1 ≤ S.numLogical ∧ Reliable S M block p ε ∧
      (S.rank : ℝ) / n ≤ p * (log p⁻¹ + (offset + c)) / log 2 := by
  intro n
  have hl := mul_le_mul_of_nonneg_left (cost_slack hc hp hp') hp.le
  obtain ⟨hs, ⟨S, M, hM, hk, h⟩, hw⟩ :=
    plan_works block hp (slack_pos hc hp hp') hx (hl.trans_lt hr) he he'
  have hn := S.rank_add_numLogical
  rw [Fintype.card_fin] at hn
  have hr' : S.rank ≤ rows n p (slack c p) := by
    unfold n
    omega
  refine ⟨S, M, hM, Nat.succ_le_of_lt (hs.trans_le hk), h, ?_⟩
  exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr hr') (Nat.cast_nonneg n)).trans
    (hw.trans (div_le_div_of_nonneg_right hl (by positivity)))

end Tilt

/-- **Two-sided, uniform additive bounds.** The width of the band
in bits per physical qubit is arbitrarily close to `p log₂(3e)`.
The endpoints themselves need not be achievable. -/
theorem fraction_band {a b : ℝ} (ha : a < 1 + log 3) (hb : 2 * (1 + log 3) < b) :
    ∀ᶠ p in 𝓝[>] (0 : ℝ), ∀ {J B : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
      [DecidableEq B] (block : J → B) (ε : ℝ), 0 < ε → ε < 1 → ε < Fintype.card J * p →
        p * (log p⁻¹ + a) / log 2 ≤ leastFraction block p ε ∧
        leastFraction block p ε ≤ p * (log p⁻¹ + b) / log 2 := by
  have hc : 0 < b - Tilt.offset := sub_pos.mpr hb
  filter_upwards [LayerTest.uniform_additive ha, Tilt.valid hc] with p hl hu
  intro J B _ _ _ _ block ε he he' hact
  obtain ⟨hp, hp', hx, hr⟩ := hu
  have hbd : p * (log p⁻¹ + a) / log 2 ∈ lowerBounds (fractions block p ε) := by
    rintro y ⟨n, S, M, hM, hk, h, rfl⟩
    have hh := hl _ _ (h.layerTest hM.isGeneratedBy hk hp hp' he' hact)
    have hn := S.rank_add_numLogical
    rw [Fintype.card_fin] at hn
    have hn' : 0 < n := by omega
    rw [← Nat.cast_add, add_comm S.numLogical, hn] at hh
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hh]
  obtain ⟨S, M, hM, hk, h, hs⟩ := Tilt.fraction_witness block he he' hc hp hp' hx hr
  rw [add_sub_cancel] at hs
  have hm : (S.rank : ℝ) / Tilt.plan (Fintype.card J) p (Tilt.slack (b - Tilt.offset) p) ε ∈
      fractions block p ε := ⟨_, S, M, hM, hk, h, rfl⟩
  exact ⟨le_csInf ⟨_, hm⟩ hbd, (csInf_le ⟨_, hbd⟩ hm).trans hs⟩

end StabCode.Memory
