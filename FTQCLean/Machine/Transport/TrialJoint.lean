/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.TrialSparse

/-!
# A finite gate–pulse tradeoff uniform in the number of outputs

A grid large enough to discount the uniform gate charges costs more
locally per pulse. Balancing those two costs, including the entire
description volume, leaves a geometric mean of the gate and pulse
budgets. The result also covers the regime where no refinement is
useful and histories with no matching pulse at all.
-/

open Real Finset AtomArray.Transport.PhaseNoise.Feedback

namespace AtomArray.Transport.PhaseNoise

/-- Spatial charge including the bit penalty for an adaptive
description. This is in the same units as the crossing demand. -/
noncomputable def spatialCharge (params : Params) (D m : ℝ) : ℝ :=
  4 * Feedback.transportRange params D + m / (4 * log 2)

theorem spatialCharge_pos (params : Params) {D m : ℝ} (hD : 0 ≤ D) (hm : 0 < m) :
    0 < spatialCharge params D m :=
  add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) (range_nonneg params hD))
    (div_pos hm (mul_pos (by norm_num) (log_pos (by norm_num))))

namespace Trial

variable {A Ω δ : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ]
  {params : Params} {κ : SiteLaw A} {ν : Conf A → PhaseNoise A}
  {K : κ.Split ν params} {u d L M : ℕ} {H : ℕ → ℕ} {V : Ω → ℝ}
  {c : Conf A} {P : LeafRule A Ω} {v X D T₂ m b y : ℝ} {f : Ω → δ ↪ A}

/-- **Adaptive gate–pulse bound.** `M` counts the two endpoints of
each gate. A pulse bound alone follows by taking `M = N L`. There is
no cost for selecting the output outside the geometric mean. -/
theorem joint (h : Trial K u H V c P v)
    (hV : ∀ ω, 0 ≤ V ω) (hk : κ.OnMovers T₂) (hu : 0 < u) (hH : ∀ i j, H i + H j ≤ H (i + j))
    (hD : ∀ j : ℕ, H j * exp (-(j / T₂)) ≤ u * D) (hD' : 0 ≤ D)
    (hp : Function.Injective c.pos) (hsep : 0 < params.minSep) (hd : 2 ≤ d)
    (hcost : ∀ ω σ R, P ω σ R → 0 < V ω →
      (∃ tr, Schedule.run (Machine params A) c σ = some tr) →
      2 * (σ.map czCount).sum ≤ M ∧ (σ.map pulsing).sum ≤ L)
    (hm : 4 ≤ m) (hb : 0 < b) (hc : Demands params c P V f d X b m)
    (hy : 0 < y)
    (hcap : 144 * (spatialCharge params D m) ^ 2 * M * L *
      ((Fintype.card δ / d : ℕ) : ℝ) ≤ y ^ 2) :
    exp ((X - y) / m * log 2) * v ≤ b := by
  let s := Fintype.card δ / d
  let Q := spatialCharge params D m
  have hm' : 0 < m := by linarith
  have hq : 0 < Q := spatialCharge_pos params hD' hm'
  have hlog : 0 < log 2 := log_pos (by norm_num)
  have hv := h.nonneg hV
  by_cases hsmall : (M : ℝ) ≤ y / Q ∨ L = 0
  · let B := if L = 0 then 0 else M
    have hB (ω σ R) (hω : P ω σ R) (hv' : 0 < V ω)
        (hr : ∃ tr, Schedule.run (Machine params A) c σ = some tr) :
        (σ.map czCount).sum ≤ B := by
      obtain ⟨hM, hL⟩ := hcost ω σ R hω hv' hr
      unfold B
      split
      · rename_i hz
        have hg := gate_count_le_pulses hr.choose_spec
        rw [show (σ.map pulsing).sum = 0 by omega, mul_zero] at hg
        omega
      omega
    have hY : 4 * transportRange params D * B / (1 : ℕ) ≤ y := by
      unfold B
      split
      · simpa using hy.le
      rename_i hn
      have hb' := (le_div_iff₀ hq).mp (hsmall.resolve_right hn)
      have hs : 4 * transportRange params D ≤ Q :=
        le_add_of_nonneg_right (by positivity)
      simpa only [Nat.cast_one, div_one] using
        (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) M)).trans
          ((mul_comm Q _).le.trans hb')
    refine le_trans ?_ (h.gates hk hu hH hD hD' hp hsep (by decide : 0 < 1)
      (by omega : 1 ^ 2 < d) hB (by linarith : 2 ≤ m) hb hc)
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (sub_le_sub_left hY _) hm'.le) hlog.le)) hv
  push Not at hsmall
  have hh : 9 * (M : ℝ) * (32 * L * s) ≤ 2 * (y / Q) ^ 2 := by
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    unfold Q s
    linarith only [hcap]
  obtain ⟨t, ht, _⟩ := balance_large (div_pos hy hq) hsmall.1 hh
  let W := centerWork t M L s
  have hY : W * Q ≤ y := by
    apply (le_div_iff₀ hq).mp
    unfold W centerWork
    rw [div_eq_mul_inv]
    linarith only [ht]
  have hx := (h.sparse hk hu hH hD hD' hp hsep hd hcost hm hb hc t).trans
    (mul_le_mul_of_nonneg_left (center_entropy t M s (Nat.pos_of_ne_zero hsmall.2)) hb.le)
  rw [← div_le_iff₀ (exp_pos _), div_eq_inv_mul, ← mul_assoc, ← exp_neg, ← exp_add] at hx
  refine le_trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) hv) hx
  change (X - y) / m * log 2 ≤ -(W / 4) + (X - 4 * transportRange params D * W) / m * log 2
  refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (sub_le_sub_left hY X) hm'.le) hlog.le).trans_eq ?_
  unfold Q spatialCharge
  field_simp
  ring

end Trial

end AtomArray.Transport.PhaseNoise
