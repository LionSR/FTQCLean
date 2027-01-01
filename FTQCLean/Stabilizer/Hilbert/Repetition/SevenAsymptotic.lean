/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.Repetition.SevenExcess

/-!
# Uniform asymptotic lower bound under check weight seven

The excess from marking at most nine other sites near a high-degree
column survives normalization by the central binomial coefficient.
Its contribution improves the asymptotic lower bound on the prefactor
from one to at least `769/768`. There is no exchange of a code-family
limit and a noise limit here. Each leading coefficient already refers
to fixed block length.
-/

open Matrix CSSCode Filter
open scoped Topology

namespace HGP.RepBasis

private theorem slope (a b : ℕ) (ha : 1 ≤ a) :
    Tendsto (fun t : ℕ => ((a * t - b : ℕ) : ℝ) / (t : ℝ)) atTop (𝓝 (a : ℝ)) := by
  have hh : Tendsto (fun t : ℕ => (b : ℝ) / (t : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have he := (tendsto_const_nhds (x := (a : ℝ))).sub hh
  rw [sub_zero] at he
  refine he.congr' ?_
  filter_upwards [eventually_ge_atTop (b + 1)] with t ht
  have hb : b ≤ a * t := le_trans (by omega : b ≤ t) (Nat.le_mul_of_pos_left _ ha)
  have hn : (t : ℝ) ≠ 0 := by exact_mod_cast (by omega : t ≠ 0)
  rw [Nat.cast_sub hb, Nat.cast_mul, sub_div, mul_div_cancel_right₀ _ hn]

private theorem slope_ratio (a b c : ℕ) (ha : 1 ≤ a) :
    Tendsto (fun t : ℕ => ((a * t - b : ℕ) : ℝ) / ((2 * t - c : ℕ) : ℝ))
      atTop (𝓝 ((a : ℝ) / 2)) := by
  have hh := (slope a b ha).div (slope 2 c (by decide)) (by norm_num)
  rw [Nat.cast_ofNat] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with t ht
  have hn : (t : ℝ) ≠ 0 := by exact_mod_cast (by omega : t ≠ 0)
  simp only [Pi.div_apply, div_div_div_cancel_right₀ hn]

private theorem choose_decrement {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    ((n - 1).choose (k - 1) : ℝ) = (k : ℝ) / n * n.choose k := by
  rw [div_mul_eq_mul_div, eq_div_iff (by exact_mod_cast hn.ne' : (n : ℝ) ≠ 0)]
  norm_cast
  have he := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
  rw [Nat.sub_add_cancel hn, Nat.sub_add_cancel hk] at he
  exact (mul_comm _ _).trans (he.trans (mul_comm _ _))

private theorem choose_ratio (s : ℕ) :
    Tendsto (fun t : ℕ =>
      ((2 * t - (s + 2)).choose (t - s) : ℝ) / (2 * t - 1).choose t)
      atTop (𝓝 ((1 / 2 : ℝ) ^ (s + 1))) := by
  induction s with
  | zero =>
    have h := slope_ratio 1 1 1 (by decide)
    simp only [Nat.cast_one, one_mul] at h
    rw [pow_one]
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with t ht
    have he := choose_decrement (n := 2 * t - 1) (k := t - 1) (by omega) (by omega)
    rw [show 2 * t - 1 - 1 = 2 * t - 2 by omega,
      Nat.choose_symm_of_eq_add (by omega : 2 * t - 2 = t - 1 - 1 + t),
      Nat.choose_symm_of_eq_add (by omega : 2 * t - 1 = t - 1 + t)] at he
    have hn : ((2 * t - 1).choose t : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (by omega : t ≤ 2 * t - 1)).ne'
    rw [Nat.sub_zero, he, mul_div_cancel_right₀ _ hn]
  | succ s ih =>
    have h := slope_ratio 1 s (s + 2) (by decide)
    simp only [Nat.cast_one, one_mul] at h
    rw [pow_succ]
    refine (ih.mul h).congr' ?_
    filter_upwards [eventually_ge_atTop (s + 2)] with t ht
    have he := choose_decrement (n := 2 * t - (s + 2)) (k := t - s) (by omega) (by omega)
    rw [show 2 * t - (s + 2) - 1 = 2 * t - (s + 1 + 2) by omega,
      show t - s - 1 = t - (s + 1) by omega] at he
    rw [he]
    ring

private theorem normalized_limit :
    Tendsto (fun t : ℕ =>
      (((2 * t - 2 : ℕ) : ℝ) / ((2 * t - 1 : ℕ) : ℝ)) *
      (((2 * t - 4 : ℕ) : ℝ) / ((2 * t - 1 : ℕ) : ℝ)) *
      (1 + (4 / 3) * (((2 * t - 11).choose (t - 9) : ℝ) / (2 * t - 1).choose t)))
      atTop (𝓝 (769 / 768 : ℝ)) := by
  have h := ((slope_ratio 2 2 1 (by decide)).mul (slope_ratio 2 4 1 (by decide))).mul
    (((choose_ratio 9).const_mul ((4 : ℝ) / 3)).const_add 1)
  norm_num at h
  exact h

/-- **Uniform asymptotic lower bound.** At odd distance `d`, every
repetition product with quantum check weight at most seven has coefficient
at least `(769/768 - o(1)) d² choose(d, (d+1)/2)`. The size at which the
bound holds depends only on the chosen constant `c`. -/
theorem seven_asymptotic {c : ℝ} (hc : c < 769 / 768) :
    ∀ᶠ t : ℕ in atTop, ∀ {m : ℕ} {H K : Matrix (Fin m) (Fin (m + 1)) F2},
      RepBasis H → RepBasis K → m + 1 = 2 * t - 1 →
      (hgpHX H K).RowWeightLe 7 → (hgpHZ H K).RowWeightLe 7 →
      c * ((m + 1 : ℕ) : ℝ) ^ 2 * (m + 1).choose t ≤ (hgp H K).toStabCode.leadingRisk t := by
  filter_upwards [normalized_limit.eventually_const_lt hc, eventually_ge_atTop 9] with t hr ht
  intro m H K h k hm hx hz
  have he := h.seven_excess k ht hm hx hz
  have hg : 0 < ((m + 1).choose t : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : t ≤ m + 1)
  have hd : 0 < ((m + 1 : ℕ) : ℝ) := by positivity
  rw [show 2 * t - 2 = m by omega, show 2 * t - 4 = m - 2 by omega,
    show 2 * t - 11 = m - 9 by omega, ← hm] at hr
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hr.le (sq_nonneg _)) hg.le) ?_
  let M : ℝ := m
  let D : ℝ := (m + 1 : ℕ)
  let E : ℝ := (m - 2 : ℕ)
  let B : ℝ := (m - 9).choose (t - 9)
  let G : ℝ := (m + 1).choose t
  change M / D * (E / D) * (1 + 4 / 3 * (B / G)) * D ^ 2 * G ≤ _
  have hh : 3 * ((2 * D + M * E) * G) + 4 * M * E * B ≤ 3 * (hgp H K).toStabCode.leadingRisk t := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, D, M, E, G, B] using he
  have hd' : 0 < D := hd
  have hg' : 0 < G := hg
  have hf : M / D * (E / D) * (1 + 4 / 3 * (B / G)) * D ^ 2 * G =
      M * E * G + 4 / 3 * M * E * B := by
    field_simp
  rw [hf]
  linarith only [hh, mul_nonneg hd'.le hg'.le]

end HGP.RepBasis
