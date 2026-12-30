/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Data.Nat.Count

/-!
# The mean from frequencies on a uniform grid

If values lie asymptotically in `[0,1]` and the fraction below
each threshold `x` in this interval tends to `x`, their Cesàro
mean tends to `1/2`. The finite initial segment is unrestricted.
-/

open Filter Finset Topology

namespace UniformMean

noncomputable def avg (f : ℕ → ℝ) (n : ℕ) := (n : ℝ)⁻¹ * ∑ i ∈ range n, f i

variable {f g : ℕ → ℝ} {a b : ℝ} {m : ℕ}

theorem add (f g : ℕ → ℝ) (n : ℕ) :
    avg (fun k => f k + g k) n = avg f n + avg g n := by
  rw [avg, sum_add_distrib, mul_add]
  rfl

theorem shift (h : Tendsto (avg f) atTop (𝓝 a)) (b : ℝ) :
    Tendsto (avg (fun k => f k + b)) atTop (𝓝 (a + b)) :=
  (h.add (tendsto_const_nhds (x := b)).cesaro).congr fun n => (add _ _ n).symm

private theorem trim (h : ∀ᶠ k in atTop, f k ≤ g k) :
    Tendsto (avg (fun k => max (f k - g k) 0)) atTop (𝓝 0) := by
  apply Tendsto.cesaro
  apply tendsto_const_nhds.congr'
  filter_upwards [h] with k hk
  exact (max_eq_right (sub_nonpos.mpr hk)).symm

private theorem le (f g : ℕ → ℝ) (n : ℕ) :
    avg f n ≤ avg g n + avg (fun k => max (f k - g k) 0) n := by
  rw [← add]
  apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ (n : ℝ)⁻¹)
  exact sum_le_sum fun k _ => by linarith only [le_max_left (f k - g k) 0]

theorem lower (h : ∀ᶠ k in atTop, g k ≤ f k) (hg : Tendsto (avg g) atTop (𝓝 a)) (hb : b < a) :
    ∀ᶠ n in atTop, b < avg f n := by
  have ht := hg.sub (trim h)
  rw [sub_zero] at ht
  filter_upwards [ht.eventually_const_lt hb] with n hn
  exact hn.trans_le (sub_le_iff_le_add.mpr (le g f n))

theorem upper (h : ∀ᶠ k in atTop, f k ≤ g k) (hg : Tendsto (avg g) atTop (𝓝 a)) (hb : a < b) :
    ∀ᶠ n in atTop, avg f n < b := by
  have ht := hg.add (trim h)
  rw [add_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hb)] with n hn
  exact lt_of_le_of_lt (le f g n) hn

private noncomputable def step (m : ℕ) (x : ℝ) :=
  1 - (m : ℝ)⁻¹ * ∑ i ∈ range m, if x < ((i : ℝ) + 1) / m then (1 : ℝ) else 0

private theorem tally (hm : 0 < m) (x : ℝ) :
    step m x = (min m ⌊x * m⌋₊ : ℕ) / (m : ℝ) := by
  let P (i : ℕ) := x < ((i : ℝ) + 1) / m
  have he : (range m).filter (fun i => ¬ P i) = range (min m ⌊x * m⌋₊) := by
    ext i
    simp only [mem_filter, mem_range, lt_min_iff, P, not_lt, div_le_iff₀ (by positivity :
      0 < (m : ℝ))]
    rw [show (i : ℝ) + 1 = ((i + 1 : ℕ) : ℝ) by push_cast; rfl]
    constructor
    · rintro ⟨hi, hx⟩
      exact ⟨hi, Nat.le_floor hx⟩
    rintro ⟨hi, hx⟩
    have hh : 0 ≤ x * m := by
      by_contra! hn
      rw [Nat.floor_of_nonpos hn.le] at hx
      omega
    exact ⟨hi, (Nat.le_floor_iff hh).mp hx⟩
  have hh := card_filter_add_card_filter_not (s := range m) P
  rw [he, card_range, card_range, card_filter] at hh
  have hy := congrArg (Nat.cast (R := ℝ)) hh
  push_cast at hy
  rw [step, inv_mul_eq_div, sub_eq_iff_eq_add, ← add_div, eq_div_iff (by positivity), one_mul,
    Nat.cast_min]
  linarith only [hy]

private theorem step_bounds (hm : 0 < m) {x : ℝ} (hl : -(1 / m : ℝ) ≤ x)
    (hu : x ≤ 1 + (1 / m : ℝ)) :
    step m x + -(1 / m : ℝ) ≤ x ∧ x ≤ step m x + 1 / m := by
  rw [tally hm]
  rcases le_total x 0 with hx | hx
  · rw [Nat.floor_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hx (by positivity))]
    simp only [_root_.min_zero, Nat.cast_zero, zero_div, zero_add]
    exact ⟨hl, hx.trans (by positivity)⟩
  rcases le_total 1 x with h | h
  · have he : m ≤ ⌊x * (m : ℝ)⌋₊ := Nat.le_floor (le_mul_of_one_le_left (by positivity) h)
    rw [min_eq_left he, div_self (by positivity)]
    exact ⟨by linarith only [h, show (0 : ℝ) ≤ 1 / m by positivity], hu⟩
  have he : ⌊x * (m : ℝ)⌋₊ ≤ m := by
    exact Nat.cast_le (α := ℝ) |>.mp ((Nat.floor_le (by positivity)).trans
      (mul_le_of_le_one_left (by positivity) h))
  rw [min_eq_right he, ← neg_div, ← add_div, ← add_div, div_le_iff₀ (by positivity),
    le_div_iff₀ (by positivity)]
  constructor <;> linarith only [Nat.floor_le (by positivity : 0 ≤ x * m),
    Nat.lt_floor_add_one (x * (m : ℝ))]

private theorem center (hm : 0 < m) :
    (1 : ℝ) - (m : ℝ)⁻¹ * ∑ i ∈ range m, ((i : ℝ) + 1) / m = 1 / 2 - 1 / (2 * m) := by
  have hh := congrArg (Nat.cast (R := ℝ)) (sum_range_id_mul_two m)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hm, Nat.cast_sum] at hh
  push_cast at hh
  simp only [div_eq_mul_inv, ← sum_mul, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  field_simp
  linarith only [hh]

variable (hf : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
  Tendsto (fun n => (Nat.count (fun i => f i < x) n : ℝ) / n) atTop (𝓝 x))
include hf

private theorem mean_step (hm : 0 < m) :
    Tendsto (avg (fun i => step m (f i))) atTop (𝓝 (1 / 2 - 1 / (2 * m))) := by
  let v (i : ℕ) := ((i : ℝ) + 1) / m
  have ha (i : ℕ) (hi : i ∈ range m) :
      Tendsto (fun n => (Nat.count (fun k => f k < v i) n : ℝ) / n) atTop (𝓝 (v i)) := by
    apply hf (v i) (by unfold v; positivity)
    unfold v
    rw [div_le_one (by positivity)]
    exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hi)
  have ht := ((tendsto_finsetSum (range m) ha).const_mul (m : ℝ)⁻¹).const_sub 1
  rw [← center hm]
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [avg, step, Nat.count_eq_card_filter_range, card_filter, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_zero, Nat.cast_one, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum,
    div_eq_mul_inv, ← sum_mul, v]
  rw [sum_comm]
  field_simp

/-- Threshold frequencies inside the unit interval and vanishing
excursions outside it determine the mean. -/
theorem tendsto (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, -ε ≤ f k ∧ f k ≤ 1 + ε) :
    Tendsto (avg f) atTop (𝓝 (1 / 2)) := by
  have hp : Tendsto (fun m : ℕ => 2 / (m : ℝ)) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop 2
  have hx (m : ℕ) (hm : 0 < m) :
      ∀ᶠ k in atTop, step m (f k) + -(1 / m : ℝ) ≤ f k ∧ f k ≤ step m (f k) + 1 / m :=
    (he _ (by positivity)).mono fun _ hk => step_bounds hm hk.1 hk.2
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨m, hm, hm'⟩ := ((eventually_gt_atTop 0).and
      (hp.eventually (gt_mem_nhds (sub_pos.mpr ha)))).exists
    apply lower ((hx m hm).mono fun _ hk => hk.1) (shift (mean_step hf hm) (-(1 / m : ℝ)))
    field_simp at hm' ⊢
    linarith only [hm']
  intro a ha
  obtain ⟨m, hm, hm'⟩ := ((eventually_gt_atTop 0).and
    (hp.eventually (gt_mem_nhds (sub_pos.mpr ha)))).exists
  apply upper ((hx m hm).mono fun _ hk => hk.2) (shift (mean_step hf hm) (1 / m : ℝ))
  field_simp at hm' ⊢
  linarith only [hm']

end UniformMean
