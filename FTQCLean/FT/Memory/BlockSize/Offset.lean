/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Memory.BlockSize.Probe

/-!
# The shortest block with a real check budget

The rate parameter `a` is an additive allowance in nats per expected
physical fault, on top of `log(1/p)`. This avoids rounding a target
rate to an integer number of sites per check. The optimization still
ranges over integer lengths and actual codes with a nonzero payload.
-/

open Filter Real Topology

noncomputable section

namespace StabCode.Memory

variable {J B : Type*} [Fintype J] [DecidableEq J] [DecidableEq B]
  {n : ℕ} {a p ε : ℝ} {block : J → B}

/-- Allow a redundant fraction `p(log(1/p)+a)/log 2`. -/
def AtOffset (n : ℕ) (a : ℝ) (block : J → B) (p ε : ℝ) : Prop :=
  ∃ (S : StabCode (Fin n)) (M : Fin S.rank → Pauli (Fin n)),
    S.IsBasis M ∧ 1 ≤ S.numLogical ∧ Reliable S M block p ε ∧
    S.rank * log 2 ≤ n * p * (log p⁻¹ + a)

/-- Minimum feasible length. Use `leastAtOffset_spec` with any
witness to exclude an empty infimum. -/
def leastAtOffset (a : ℝ) (block : J → B) (p ε : ℝ) :=
  sInf {n : ℕ | AtOffset n a block p ε}

theorem leastAtOffset_spec (h : AtOffset n a block p ε) :
    AtOffset (leastAtOffset a block p ε) a block p ε ∧ leastAtOffset a block p ε ≤ n :=
  ⟨Nat.sInf_mem (s := {n | AtOffset n a block p ε}) ⟨_, h⟩, Nat.sInf_le h⟩

theorem AtOffset.layers [Nonempty J] (h : AtOffset n a block p ε) (hp : 0 < p) (hp' : p ≤ 1)
    (he : 0 < ε) (he' : ε < 1) (ha : ε < Fintype.card J * p) :
    ∃ k r : ℕ, k + r = n ∧ Layers k r p (log (Fintype.card J / ε)) ∧
      r * log 2 ≤ (k + (r : ℝ)) * p * (log p⁻¹ + a) := by
  obtain ⟨S, M, hM, hk, hr, hb⟩ := h
  have hn := S.rank_add_numLogical
  rw [Fintype.card_fin, add_comm] at hn
  refine ⟨_, _, hn, hr.layers hM.isGeneratedBy hk hp hp' he he' ha, ?_⟩
  rwa [← Nat.cast_add, hn]

theorem Tilt.atOffset [Nonempty J] (block : J → B) (he : 0 < ε) (he' : ε < 1)
    (ha : 0 < a) (hp : 0 < p) (hp' : p ≤ 1) (hx : p * (1 + slack a p) < 1)
    (hr : p * (log p⁻¹ + (offset + a)) < log 2) :
    AtOffset (plan (Fintype.card J) p (slack a p) ε) (offset + a) block p ε := by
  obtain ⟨S, M, hM, hk, h, hc⟩ := fraction_witness block he he' ha hp hp' hx hr
  have hn := (plan_bounds (Fintype.card_pos (α := J)) hp (slack_pos ha hp hp') he he').1
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at hc
  exact ⟨S, M, hM, hk, h, by linarith only [hc]⟩

variable {α : Type*} {l : Filter α} {M N : α → ℕ} {P E C : α → ℝ} {η b : ℝ}

/-- Nontrivial whole-run budgets at vanishing physical noise.
`M` counts the block-rounds. -/
structure Active (l : Filter α) (M : α → ℕ) (P E : α → ℝ) : Prop where
  noise : Tendsto P l (𝓝[>] 0)
  budget : ∀ᶠ i in l, 0 < E i ∧ E i < 1 ∧ E i < M i * P i

namespace Active

theorem log_growth (h : Active l M P E) : Tendsto (fun i => log (P i)⁻¹) l atTop :=
  tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp h.noise)

theorem risk_growth (h : Active l M P E) : Tendsto (fun i => log (M i / E i)) l atTop := by
  refine tendsto_atTop_mono' l ?_ h.log_growth
  filter_upwards [h.budget, h.noise.eventually self_mem_nhdsWithin] with i hi hp
  change 0 < P i at hp
  apply log_le_log (by positivity)
  rw [← one_div, div_le_div_iff₀ hp hi.1, one_mul]
  exact hi.2.2.le

theorem small (h : Active l M P E) : ∀ᶠ i in l, 0 < P i ∧ P i ≤ 1 := by
  obtain ⟨hp, hp'⟩ := tendsto_nhdsWithin_iff.mp h.noise
  exact hp'.and ((hp.eventually_lt_const zero_lt_one).mono fun _ hi => hi.le)

theorem slack_zero (h : Active l M P E)
    (hs : Tendsto (fun i => C i / log (P i)⁻¹) l (𝓝 0)) :
    Tendsto (fun i => Tilt.slack (C i) (P i)) l (𝓝 0) := by
  have hl := h.log_growth
  have hh := hs.div ((hl.const_div_atTop (2 * log 3 + 1)).const_add 1)
    (by norm_num : (1 : ℝ) + 0 ≠ 0)
  rw [zero_div] at hh
  refine hh.congr' ?_
  filter_upwards [hl.eventually (eventually_gt_atTop 0)] with i hi
  rw [Pi.div_apply, Tilt.slack]
  generalize log (P i)⁻¹ = L at hi ⊢
  field_simp
  ring

/-- A variable margin may even shrink to zero on the construction side. -/
theorem valid (h : Active l M P E) (hs : Tendsto (fun i => C i / log (P i)⁻¹) l (𝓝 0)) :
    ∀ᶠ i in l, P i * (1 + Tilt.slack (C i) (P i)) < 1 ∧
      P i * (log (P i)⁻¹ + (Tilt.offset + C i)) < log 2 := by
  have hp := (tendsto_nhdsWithin_iff.mp h.noise).1
  have h₁ := hp.mul ((h.slack_zero hs).const_add 1)
  have hx := noise_log_pow hp (h.small.mono fun _ hi => hi.1) 1
  have h₂ := hx.add ((hp.mul_const Tilt.offset).add (hx.mul hs))
  simp only [zero_mul, mul_zero, pow_one, add_zero] at h₁ h₂
  filter_upwards [h₁.eventually_lt_const zero_lt_one, h₂.eventually_lt_const
    (log_pos (by norm_num : (1 : ℝ) < 2)), h.log_growth.eventually (eventually_gt_atTop 0)]
    with i hi hu hl
  rw [mul_assoc (P i) (log _), mul_div_cancel₀ _ hl.ne'] at hu
  exact ⟨hi, by simpa only [mul_add] using hu⟩

/-- **Cost of the finite plan.** The ceiling contributes less than
one site, a negligible relative cost uniformly in the risk. -/
theorem plan_cost (h : Active l M P E) (hc : ∀ᶠ i in l, 0 < C i)
    (hs : Tendsto (fun i => C i / log (P i)⁻¹) l (𝓝 0)) (hb : 2 < b) :
    ∀ᶠ i in l, Tilt.plan (M i) (P i) (Tilt.slack (C i) (P i)) (E i) * P i * (C i) ^ 2 ≤
      b * log (P i)⁻¹ ^ 2 * log (M i / E i) := by
  have hz := h.risk_growth
  have hl := h.log_growth
  have hp := (tendsto_nhdsWithin_iff.mp h.noise).1
  have h₁ := (hz.const_div_atTop (log 2)).const_add 1
  have h₂ := (h.slack_zero hs).const_add 2
  have h₃ := ((hl.const_div_atTop (2 * log 3 + 1)).const_add 1).pow 2
  have h₄ := (hp.mul (hs.pow 2)).div_atTop hz
  have hh := (((h₁.mul h₂).mul h₃).add h₄)
  simp only [add_zero, one_mul, one_pow, mul_one] at hh
  filter_upwards [hh.eventually_lt_const hb, h.small, h.budget, hc,
    hz.eventually (eventually_gt_atTop 0), hl.eventually (eventually_gt_atTop 0)]
    with i hi hP he hC hZ hL
  have hP₀ := hP.1
  have hM : 0 < M i := by
    by_contra! hbad
    have hm : M i = 0 := by omega
    have := he.2.2
    simp [hm] at this
    exact this.not_ge he.1.le
  have hu := Tilt.slack_pos hC hP₀ hP.2
  have ht := (Tilt.plan_bounds hM hP₀ hu he.1 he.2.1).2.1
  rw [mul_div_assoc, log_mul (by positivity) (by have := he.1; positivity)] at ht
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht.le hP₀.le)
    (sq_nonneg _)).trans ?_
  refine le_trans (le_of_eq ?_)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hi.le (sq_nonneg _)) hZ.le)
  unfold Tilt.gain Tilt.slack
  generalize log (P i)⁻¹ = L at hL ⊢
  generalize log (M i / E i) = Z at hZ ⊢
  field_simp
  ring

end Active

end StabCode.Memory
