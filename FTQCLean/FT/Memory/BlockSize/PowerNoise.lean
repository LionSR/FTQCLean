/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Memory.BlockSize.Scale
import FTQCLean.FT.Noise.Reports.BinaryRate

/-!
# Cancellation of the logarithmic cost for power-law noise

Let `a` be the requested number of physical sites per check. If the
physical rate is `a^(-γ+o(1))` with `1 < γ ≤ 2`, and the logarithm
of the inverse per-stage risk is superlogarithmic in `a`, the smallest
reliable block has size asymptotic to `a log₂(m/ε) / (γ-1)`.
-/

open Filter Real Topology

namespace StabCode.Memory

variable {α : Type*} {l : Filter α} {A M : α → ℕ} {P E : α → ℝ} {γ : ℝ}

theorem log_growth (ha : Tendsto A l atTop) :
    Tendsto (fun i => log (A i)) l atTop :=
  tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp ha)

theorem bit_ratio (ha : Tendsto A l atTop) :
    Tendsto (fun i => (Nat.log 2 (A i) : ℝ) / log (A i)) l (𝓝 (1 / log 2)) := by
  have hl := ((log_growth ha).const_div_atTop 1).const_sub (1 / log 2)
  rw [sub_zero] at hl
  have h : ∀ᶠ i in l, 1 / log 2 - 1 / log (A i) ≤ (Nat.log 2 (A i) : ℝ) / log (A i) ∧
      (Nat.log 2 (A i) : ℝ) / log (A i) ≤ 1 / log 2 := by
    filter_upwards [ha.eventually (eventually_gt_atTop 1)] with i hi
    have hp : (1 : ℝ) < A i := by exact_mod_cast hi
    have h₀ := log_pos hp
    have h₁ := log_pos (by norm_num : (1 : ℝ) < 2)
    have hx : (2 : ℝ) ^ Nat.log 2 (A i) ≤ A i := by
      exact_mod_cast Nat.pow_log_le_self (2 : ℕ) (by omega : A i ≠ 0)
    have hy : (A i : ℝ) < 2 ^ (Nat.log 2 (A i) + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) (A i)
    have h₂ := log_le_log (by positivity) hx
    have h₃ := log_lt_log (by positivity) hy
    rw [log_pow] at h₂ h₃
    push_cast at h₃
    rw [le_div_iff₀ h₀,div_le_iff₀ h₀,sub_mul,div_mul_cancel₀ _ h₀.ne',
      one_div,inv_mul_eq_div,sub_le_iff_le_add,div_le_iff₀ h₁,le_div_iff₀ h₁]
    exact ⟨h₃.le,h₂⟩
  exact hl.squeeze' tendsto_const_nhds (h.mono fun _ hi => hi.1) (h.mono fun _ hi => hi.2)

theorem checks_ratio (ha : Tendsto A l atTop) :
    Tendsto (fun i => (unitChecks (A i) : ℝ) / log (A i)) l (𝓝 (1 / log 2)) := by
  let w (i : α) := Nat.log 2 (A i)
  have hw : Tendsto w l atTop := bit_growth ha
  have h₁ : Tendsto (fun i => (Nat.clog 2 (w i) : ℝ) / w i) l (𝓝 0) := by
    refine tendsto_const_nhds.squeeze' (BinaryRate.clog_negligible.comp hw)
      (Eventually.of_forall fun _ => by positivity) ?_
    exact Eventually.of_forall fun i => div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Nat.clog_mono_right 2 (Nat.le_succ (w i)))) (Nat.cast_nonneg _)
  have h := (h₁.const_add 1).mul (bit_ratio ha)
  rw [add_zero,one_mul] at h
  refine h.congr' ?_
  filter_upwards [hw.eventually (eventually_gt_atTop 0)] with i hi
  change (1 + _ / (w i : ℝ)) * ((w i : ℝ) / _) = (↑(w i + Nat.clog 2 (w i)) : ℝ) / _
  rw [Nat.cast_add,add_mul,one_mul,div_mul_div_cancel₀ (by positivity),add_div]

theorem log_sites_ratio (ha : Tendsto A l atTop) :
    Tendsto (fun i => log (unitSites (A i)) / log (A i)) l (𝓝 1) := by
  have ht : Tendsto (fun i => log (unitChecks (A i)) / unitChecks (A i)) l (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp (unitChecks_tendsto ha)
  have h := (ht.mul (checks_ratio ha)).const_add 1
  rw [zero_mul,add_zero] at h
  refine h.congr' ?_
  filter_upwards [ha.eventually (eventually_gt_atTop 1),
    (unitChecks_tendsto ha).eventually (eventually_gt_atTop 0),
    (log_growth ha).eventually (eventually_gt_atTop 0)] with i hi hp hl
  rw [unitSites,Nat.cast_mul,log_mul (by positivity) hp.ne',add_div,div_self hl.ne',
    div_mul_div_cancel₀ hp.ne']

/-- Regular variation only on a log scale. Slowly varying factors
in the physical fault rate are allowed. -/
structure PowerNoise (l : Filter α) (A : α → ℕ) (P : α → ℝ) (γ : ℝ) : Prop where
  growth : Tendsto A l atTop
  positive : ∀ᶠ i in l, 0 < P i
  exponent : Tendsto (fun i => log ((P i)⁻¹) / log (A i)) l (𝓝 γ)
  superlinear : 1 < γ

namespace PowerNoise

variable (h : PowerNoise l A P γ)

include h

theorem load_log : Tendsto (fun i => log ((load (A i) (P i))⁻¹) / log (A i)) l
    (𝓝 (γ - 1)) := by
  refine (h.exponent.sub (log_sites_ratio h.growth)).congr' ?_
  filter_upwards [h.positive,h.growth.eventually (eventually_ge_atTop 16)] with i hp ha
  have hc := (unitChecks_range ha).1
  rw [load,log_inv,log_inv,log_mul (by unfold unitSites; positivity) hp.ne']
  ring

theorem load_zero : Tendsto (fun i => load (A i) (P i)) l (𝓝 0) := by
  have hl := log_growth h.growth
  have ht := hl.atTop_mul_pos (sub_pos.mpr h.superlinear) h.load_log
  refine (tendsto_exp_neg_atTop_nhds_zero.comp ht).congr' ?_
  filter_upwards [h.positive,h.growth.eventually (eventually_ge_atTop 16),
    hl.eventually (eventually_gt_atTop 0)] with i hp ha hh
  have hc := (unitChecks_range ha).1
  simp only [Function.comp_apply,mul_div_cancel₀ _ hh.ne',log_inv,neg_neg]
  exact exp_log (by unfold load unitSites; positivity)

theorem high : HighRate l A P := by
  have hs := h.load_zero.const_sub 1
  rw [sub_zero] at hs
  exact ⟨h.growth,h.positive,(unitChecks_tendsto h.growth).atTop_mul_pos zero_lt_one hs⟩

theorem penalty_ratio : Tendsto (fun i => penalty (load (A i) (P i)) / log (A i)) l
    (𝓝 (γ - 1)) := by
  have hl := log_growth h.growth
  have ht := h.load_log.add ((h.load_zero.sub_const 1).div_atTop hl)
  rw [add_zero] at ht
  exact ht.congr' (Eventually.of_forall fun i => by simp only [penalty,log_inv]; ring)

theorem crossing : Tendsto (fun i => penalty (load (A i) (P i)) / log ((P i)⁻¹)) l
    (𝓝 ((γ - 1) / γ)) := by
  have hγ := h.superlinear
  refine (h.penalty_ratio.div h.exponent (by linarith)).congr' ?_
  filter_upwards [(log_growth h.growth).eventually (eventually_gt_atTop 0)] with i hi
  exact div_div_div_cancel_right₀ hi.ne' _ _

/-- Superlogarithmic demand already excludes the trivial uncoded
solution for every polynomial physical rate. -/
theorem active (he : ∀ᶠ i in l, 0 < E i ∧ E i < 1 / 2)
    (hz : Tendsto (fun i => demand (M i) (E i) / log (A i)) l atTop) :
    ∀ᶠ i in l, 0 < E i ∧ E i < 1 / 2 ∧ 2 * E i < M i * P i := by
  have hl := log_growth h.growth
  have h₁ := h.exponent.add (hl.const_div_atTop (log 2))
  rw [add_zero] at h₁
  filter_upwards [he,h.positive,hl.eventually (eventually_gt_atTop 0),
    h₁.eventually_lt_const (lt_add_one γ),hz.eventually (eventually_gt_atTop (γ + 1))]
    with i hi hp ha hb hd
  refine ⟨hi.1,hi.2,?_⟩
  have ht := hb.trans hd
  rw [← add_div,div_lt_div_iff_of_pos_right ha,← log_mul (by positivity) (by norm_num)] at ht
  have hm : 0 < M i := by
    by_contra! hn
    have := h.superlinear
    simp [Nat.eq_zero_of_le_zero hn,demand] at hd
    linarith
  have he' := hi.1
  rw [demand,log_lt_log_iff (by positivity) (by positivity),inv_mul_eq_div,
    div_lt_div_iff₀ hp he'] at ht
  exact ht

theorem long (he : ∀ᶠ i in l, 0 < E i ∧ E i < 1 / 2)
    (hz : Tendsto (fun i => demand (M i) (E i) / log (A i)) l atTop) :
    LongRun l A M P E := by
  have hγ := sub_pos.mpr h.superlinear
  have ht := hz.atTop_mul_pos (inv_pos.mpr hγ) (h.penalty_ratio.inv₀ hγ.ne')
  refine ⟨h.high,h.active he hz,ht.congr' ?_⟩
  filter_upwards [(log_growth h.growth).eventually (eventually_gt_atTop 0)] with i hi
  rw [inv_div,div_mul_div_cancel₀ hi.ne']

variable {I D : α → Type*} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  [∀ i, Nonempty (I i)] [∀ i, DecidableEq (D i)]

/-- **Power-law scaling.** The two logarithms of the inverse check
fraction cancel. The remaining leading factor is explicit. -/
theorem optimal (schedule : ∀ i, I i → D i) (hγ : γ ≤ 2)
    (he : ∀ᶠ i in l, 0 < E i ∧ E i < 1 / 2)
    (hz : Tendsto (fun i => demand (Fintype.card (I i)) (E i) / log (A i)) l atTop) :
    Tendsto (fun i => (minimumBlock (A i) (schedule i) (P i) (E i) : ℝ) /
      (A i * demand (Fintype.card (I i)) (E i))) l (𝓝 (1 / ((γ - 1) * log 2))) := by
  have h₁ := h.superlinear
  have hg := sub_pos.mpr h₁
  have h₂ : 2 * ((γ - 1) / γ) ≤ 1 := by
    rw [← mul_div_assoc,div_le_iff₀ (by linarith)]
    linarith
  have h₃ := ((h.long he hz).optimal schedule h.crossing h₂).1
  have h₄ := h₃.mul ((checks_ratio h.growth).div h.penalty_ratio hg.ne')
  rw [one_mul,div_div,mul_comm (log 2)] at h₄
  refine h₄.congr' ?_
  filter_upwards [h.high.load_range,
    (log_growth h.growth).eventually (eventually_gt_atTop 0),
    (unitChecks_tendsto h.growth).eventually (eventually_gt_atTop 0)] with i hu hi hc
  have hp := penalty_pos hu.1 hu.2
  simp only [Pi.div_apply,leadingSize,unitSites,Nat.cast_mul]
  field_simp

end PowerNoise

end StabCode.Memory
