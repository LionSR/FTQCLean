/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Rubinstein's alternating-offers bargaining

Two players split a unit pie, alternating offers; player `i` discounts the future by
`δᵢ ∈ [0, 1)`. In the stationary subgame-perfect equilibrium the proposer `i` keeps `xᵢ`
and the responder accepts exactly the offers worth at least the discounted value of proposing
next period:

  `x₁ = 1 - δ₂ x₂`,  `x₂ = 1 - δ₁ x₁`, so `x₁ = (1 - δ₂) / (1 - δ₁ δ₂)`.

* `Rubinstein.share_spec`: the shares solve the indifference equations;
* `Rubinstein.squeeze`: **uniqueness** (Shaked–Sutton). If `Mᵢ, mᵢ` are the supremum and
  infimum of player `i`'s subgame-perfect payoffs as proposer, subgame perfection gives
  `mᵢ ≥ 1 - δⱼ Mⱼ` and `Mᵢ ≤ 1 - δⱼ mⱼ`; these force `mᵢ = Mᵢ = xᵢ`;
* `Rubinstein.first_mover`: with equal patience the proposer gets `1 / (1 + δ) > 1 / 2`;
* `Rubinstein.tendsto_half`: as `δ → 1` the split tends to `1 / 2`, the Nash bargaining
  solution.
-/

open Filter Topology

namespace Rubinstein

/-- The proposer's share for player 1. -/
noncomputable def share (δ₁ δ₂ : ℝ) : ℝ := (1 - δ₂) / (1 - δ₁ * δ₂)

theorem one_sub_pos {δ₁ δ₂ : ℝ} (h1 : 0 ≤ δ₁) (h1' : δ₁ < 1) (h2' : δ₂ < 1) :
    0 < 1 - δ₁ * δ₂ := by nlinarith

/-- The stationary shares solve the indifference equations. -/
theorem share_spec {δ₁ δ₂ : ℝ} (h1 : 0 ≤ δ₁) (h1' : δ₁ < 1) (h2' : δ₂ < 1) :
    share δ₁ δ₂ = 1 - δ₂ * share δ₂ δ₁ ∧ share δ₂ δ₁ = 1 - δ₁ * share δ₁ δ₂ := by
  have h := one_sub_pos h1 h1' h2'
  have h' : 0 < 1 - δ₂ * δ₁ := by rw [mul_comm]; exact h
  unfold share
  constructor <;> field_simp <;> ring

/-- **Shaked–Sutton**: the bounds from subgame perfection pin down the payoffs. -/
theorem squeeze {δ₁ δ₂ M₁ m₁ M₂ m₂ : ℝ} (h1 : 0 ≤ δ₁) (h1' : δ₁ < 1) (h2 : 0 ≤ δ₂)
    (h2' : δ₂ < 1) (hm₁ : 1 - δ₂ * M₂ ≤ m₁) (hM₁ : M₁ ≤ 1 - δ₂ * m₂)
    (hm₂ : 1 - δ₁ * M₁ ≤ m₂) (hM₂ : M₂ ≤ 1 - δ₁ * m₁) (h₁ : m₁ ≤ M₁) :
    m₁ = share δ₁ δ₂ ∧ M₁ = share δ₁ δ₂ := by
  have h := one_sub_pos h1 h1' h2'
  -- `M₁ ≤ 1 - δ₂ (1 - δ₁ M₁)` and `m₁ ≥ 1 - δ₂ (1 - δ₁ m₁)`
  have hup : M₁ * (1 - δ₁ * δ₂) ≤ 1 - δ₂ := by nlinarith [mul_le_mul_of_nonneg_left hm₂ h2]
  have hlo : 1 - δ₂ ≤ m₁ * (1 - δ₁ * δ₂) := by nlinarith [mul_le_mul_of_nonneg_left hM₂ h2]
  have a : M₁ ≤ share δ₁ δ₂ := by rw [share, le_div_iff₀ h]; exact hup
  have b : share δ₁ δ₂ ≤ m₁ := by rw [share, div_le_iff₀ h]; exact hlo
  exact ⟨le_antisymm (h₁.trans a) b, le_antisymm a (b.trans h₁)⟩

/-- With equal patience the proposer keeps `1 / (1 + δ)`. -/
theorem share_symm {δ : ℝ} (h1 : δ < 1) : share δ δ = 1 / (1 + δ) := by
  have : 1 - δ * δ = (1 - δ) * (1 + δ) := by ring
  unfold share
  rw [this, div_mul_cancel_left₀ (by linarith)]
  rw [one_div]

/-- **First-mover advantage.** -/
theorem first_mover {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) : 1 / 2 < share δ δ := by
  rw [share_symm h1, div_lt_div_iff₀ (by norm_num) (by linarith)]
  linarith

/-- **Patience is power**: a more patient player 1 gets a larger share. -/
theorem share_mono {δ₁ δ₁' δ₂ : ℝ} (h0 : 0 ≤ δ₁) (hle : δ₁ ≤ δ₁') (h1 : δ₁' < 1) (h2 : 0 ≤ δ₂)
    (h2' : δ₂ < 1) : share δ₁ δ₂ ≤ share δ₁' δ₂ := by
  have a := one_sub_pos h0 (hle.trans_lt h1) h2'
  have b := one_sub_pos (h0.trans hle) h1 h2'
  unfold share
  rw [div_le_div_iff₀ a b]
  nlinarith [mul_le_mul_of_nonneg_left hle h2]

/-- As the players become patient, the split tends to `1 / 2`. -/
theorem tendsto_half :
    Tendsto (fun δ : ℝ => 1 / (1 + δ)) (𝓝[<] 1) (𝓝 (1 / 2)) := by
  have : Tendsto (fun δ : ℝ => 1 / (1 + δ)) (𝓝 1) (𝓝 (1 / (1 + 1))) := by
    refine Tendsto.div tendsto_const_nhds (tendsto_const_nhds.add tendsto_id) (by norm_num)
  rw [show (1 : ℝ) / (1 + 1) = 1 / 2 by norm_num] at this
  exact this.mono_left nhdsWithin_le_nhds

end Rubinstein
