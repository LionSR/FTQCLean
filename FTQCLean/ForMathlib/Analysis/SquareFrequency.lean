/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Nat.Count
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Frequencies from counts between consecutive squares

A bound on each complete square interval gives a prefix
bound including one final partial interval. Individual
intervals may have different accepted offsets.
-/

open Filter Topology Finset Real

namespace SquareFrequency

variable {p E : ℝ} {t M N : ℕ} {P : ℕ → Prop}

private theorem trivial_bound (P : ℕ → Prop) [DecidablePred P] (n : ℕ) (hl : 0 ≤ p) (hu : p ≤ 1) :
    |(Nat.count P n : ℝ) - p * n| ≤ n := by
  have hm : (Nat.count P n : ℝ) ≤ n := Nat.cast_le.mpr (Nat.count_le _)
  rw [abs_le]
  constructor <;> linarith only [hm, Nat.cast_nonneg (α := ℝ) (Nat.count P n),
    mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg n), mul_nonneg hl (Nat.cast_nonneg n)]

private theorem square [DecidablePred P] (hl : 0 ≤ p) (hu : p ≤ 1) (he : 0 ≤ E)
    (h : ∀ t, M ≤ t → t < N.sqrt →
      |(Nat.count (fun v => P (t ^ 2 + v)) (2 * t + 1) : ℝ) - p * (2 * t + 1)| ≤ E + 1)
    (ht : t ≤ N.sqrt) :
    |(Nat.count P (t ^ 2) : ℝ) - p * (t : ℝ) ^ 2| ≤ (M : ℝ) ^ 2 + t * (E + 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    by_cases hm : M ≤ t
    · have hh := h t hm ht
      have ha := ih (by omega)
      rw [show (t + 1) ^ 2 = t ^ 2 + (2 * t + 1) by ring, Nat.count_add, abs_le]
      rw [abs_le] at hh ha
      push_cast
      constructor <;> linarith only [hh, ha]
    have hh := trivial_bound P ((t + 1) ^ 2) hl hu
    rw [Nat.cast_pow] at hh
    apply hh.trans
    have hm' : ((t + 1 : ℕ) : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := by
      exact_mod_cast Nat.pow_le_pow_left (show t + 1 ≤ M by omega) 2
    exact hm'.trans (le_add_of_nonneg_right (by positivity))

theorem count_bound [DecidablePred P] (hl : 0 ≤ p) (hu : p ≤ 1) (he : 0 ≤ E)
    (h : ∀ t, M ≤ t → t < N.sqrt →
      |(Nat.count (fun v => P (t ^ 2 + v)) (2 * t + 1) : ℝ) - p * (2 * t + 1)| ≤ E + 1) :
    |(Nat.count P N : ℝ) - p * N| ≤ (M : ℝ) ^ 2 + N.sqrt * (E + 3) + 1 := by
  have ha := square hl hu he h le_rfl
  obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le (Nat.sqrt_le' N)
  have hw : v ≤ 2 * N.sqrt := by nlinarith only [Nat.lt_succ_sqrt' N, hv]
  have hb := trivial_bound (fun v => P (N.sqrt ^ 2 + v)) v hl hu
  have hc : (v : ℝ) ≤ 2 * N.sqrt := by exact_mod_cast hw
  have hd : (N : ℝ) = (N.sqrt : ℝ) ^ 2 + v := by exact_mod_cast hv
  have hn : Nat.count P N = Nat.count P (N.sqrt ^ 2) +
      Nat.count (fun v => P (N.sqrt ^ 2 + v)) v :=
    (congrArg (Nat.count P) hv).trans (Nat.count_add _ _ _)
  rw [hn, Nat.cast_add, abs_le]
  rw [abs_le] at ha hb
  constructor <;> linarith only [ha, hb, hc, congrArg (p * ·) hd]

theorem density [DecidablePred P] (hl : 0 ≤ p) (hu : p ≤ 1) (he : 0 ≤ E)
    (h : ∀ t, M ≤ t →
      |(Nat.count (fun v => P (t ^ 2 + v)) (2 * t + 1) : ℝ) - p * (2 * t + 1)| ≤ E + 1) :
    Tendsto (fun n => (Nat.count P n : ℝ) / n) atTop (𝓝 p) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ht := (hn.const_div_atTop ((M : ℝ) ^ 2 + 1)).add
    ((Real.tendsto_sqrt_atTop.comp hn).const_div_atTop (E + 3))
  rw [add_zero] at ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by positivity
  have hh := count_bound (N := n) hl hu he (fun t hm _ => h t hm)
  have hs : (E + 3) / √(n : ℝ) * n = (E + 3) * √(n : ℝ) := by
    rw [div_mul_eq_mul_div, div_eq_iff (by positivity), mul_assoc, Real.mul_self_sqrt hn'.le]
  dsimp only [Function.comp_apply]
  rw [Real.norm_eq_abs, div_sub' hn'.ne', mul_comm (n : ℝ) p, abs_div, abs_of_pos hn',
    div_le_iff₀ hn', add_mul, div_mul_cancel₀ _ hn'.ne', hs]
  linarith only [hh, mul_le_mul_of_nonneg_right (Real.nat_sqrt_le_real_sqrt (a := n))
    (show 0 ≤ E + 3 by positivity)]

variable {Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q]

private theorem compare (h : ∀ᶠ k in atTop, P k → Q k) :
    ∃ m : ℕ, ∀ n, Nat.count P n ≤ Nat.count Q n + m := by
  obtain ⟨m, hm⟩ := eventually_atTop.1 h
  refine ⟨m, fun n => ?_⟩
  by_cases hn : m ≤ n
  · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hh : Nat.count (fun k => P (m + k)) a ≤ Nat.count (fun k => Q (m + k)) a := by
      rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
      apply card_le_card
      intro k hk
      obtain ⟨ha, hp⟩ := mem_filter.mp hk
      exact mem_filter.mpr ⟨ha, hm (m + k) (by omega) hp⟩
    rw [Nat.count_add, Nat.count_add]
    have := Nat.count_le P (n := m)
    omega
  have := Nat.count_le P (n := n)
  omega

theorem eventual_lower (h : ∀ᶠ k in atTop, P k → Q k)
    (hf : Tendsto (fun n => (Nat.count P n : ℝ) / n) atTop (𝓝 p)) {a : ℝ} (ha : a < p) :
    ∀ᶠ n in atTop, a < (Nat.count Q n : ℝ) / n := by
  obtain ⟨m, hm⟩ := compare h
  have ht := hf.sub (tendsto_natCast_atTop_atTop.const_div_atTop (m : ℝ))
  rw [sub_zero] at ht
  filter_upwards [ht.eventually_const_lt ha] with n hn
  rw [← sub_div] at hn
  exact hn.trans_le (div_le_div_of_nonneg_right
    (sub_le_iff_le_add.mpr (by exact_mod_cast hm n)) (by positivity))

theorem eventual_upper (h : ∀ᶠ k in atTop, P k → Q k)
    (hf : Tendsto (fun n => (Nat.count Q n : ℝ) / n) atTop (𝓝 p)) {a : ℝ} (ha : p < a) :
    ∀ᶠ n in atTop, (Nat.count P n : ℝ) / n < a := by
  obtain ⟨m, hm⟩ := compare h
  have ht := hf.add (tendsto_natCast_atTop_atTop.const_div_atTop (m : ℝ))
  rw [add_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds ha)] with n hn
  rw [← add_div] at hn
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right (by exact_mod_cast hm n) (by positivity)) hn

end SquareFrequency
