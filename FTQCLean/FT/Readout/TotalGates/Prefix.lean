/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Nat.Count
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Counting offsets below a moving boundary

Partition a prefix of the natural numbers into intervals between
consecutive squares. Within a complete interval the decision may
be arbitrary in a strip of radius `E` around the expected cutoff.
The final interval may be incomplete. The error below includes
all offsets in that interval and all payloads before `M²`.
-/

open Real Finset Filter Asymptotics Topology

namespace PauliReadout.Critical

open Classical in
/-- Fraction of `0 ≤ k < N` satisfying `P`. -/
noncomputable def fraction (P : ℕ → Prop) (N : ℕ) := (Nat.count P N : ℝ) / N

namespace Prefix

variable {p E : ℝ} {t M N : ℕ} {P : ℕ → Prop}

/-- Classify every payload farther than `E` from the boundary.
There is no monotonicity assumption on `P`. -/
def Strip (P : ℕ → Prop) (p E : ℝ) (t : ℕ) : Prop :=
  ∀ v : ℕ, v ≤ 2 * t →
    ((v : ℝ) + E < 2 * p * t → P (t ^ 2 + v)) ∧
    (P (t ^ 2 + v) → (v : ℝ) ≤ 2 * p * t + E)

theorem step [DecidablePred P] (hl : 0 ≤ p) (hu : p ≤ 1) (he : 0 ≤ E) (h : Strip P p E t) :
    |(Nat.count (fun v => P (t ^ 2 + v)) (2 * t + 1) : ℝ) - p * (2 * t + 1)| ≤ E + 1 := by
  rw [Nat.count_eq_card_filter_range, abs_le]
  let S := (range (2 * t + 1)).filter fun v => P (t ^ 2 + v)
  have ha : range ⌈2 * p * t - E⌉₊ ⊆ S := by
    intro v hv
    have hx := Nat.lt_ceil.mp (mem_range.mp hv)
    have ht : (v : ℝ) ≤ 2 * t := by
      linarith only [hx, he, mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg t)]
    have hw : v ≤ 2 * t := by exact_mod_cast ht
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hw), (h v hw).1 (by linarith)⟩
  have hb : S ⊆ range (⌊2 * p * t + E⌋₊ + 1) := by
    intro v hv
    obtain ⟨ht, hv⟩ := mem_filter.mp hv
    exact mem_range.mpr (Nat.lt_succ_of_le
      (Nat.le_floor ((h v (Nat.le_of_lt_succ (mem_range.mp ht))).2 hv)))
  have ha' := card_le_card ha
  have hb' := card_le_card hb
  rw [card_range] at ha' hb'
  have hx := (Nat.le_ceil _).trans (Nat.cast_le.mpr ha')
  have hy : (#S : ℝ) ≤ (⌊2 * p * t + E⌋₊ : ℝ) + 1 := by exact_mod_cast hb'
  change _ ≤ (#S : ℝ) - _ ∧ (#S : ℝ) - _ ≤ _
  constructor <;> linarith only [hx, hy, hl, hu, Nat.floor_le (by positivity : 0 ≤ 2 * p * t + E)]

private theorem trivial_bound (P : ℕ → Prop) [DecidablePred P] (n : ℕ) (hl : 0 ≤ p) (hu : p ≤ 1) :
    |(Nat.count P n : ℝ) - p * n| ≤ n := by
  have hm : (Nat.count P n : ℝ) ≤ n := Nat.cast_le.mpr (Nat.count_le _)
  rw [abs_le]
  constructor <;> linarith only [hm, Nat.cast_nonneg (α := ℝ) (Nat.count P n),
    mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg n), mul_nonneg hl (Nat.cast_nonneg n)]

private theorem square [DecidablePred P] (hl : 0 ≤ p) (hu : p ≤ 1) (he : 0 ≤ E)
    (h : ∀ t, M ≤ t → t < N.sqrt → Strip P p E t) (ht : t ≤ N.sqrt) :
    |(Nat.count P (t ^ 2) : ℝ) - p * (t : ℝ) ^ 2| ≤ (M : ℝ) ^ 2 + t * (E + 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    by_cases hm : M ≤ t
    · have hh := step hl hu he (h t hm ht)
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
    (h : ∀ t, M ≤ t → t < N.sqrt → Strip P p E t) :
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

variable {C : ℝ}

/-- A strip of width `O(N^(9/32))` in each of `O(√N)`
square intervals gives a fractional error of order `N^(-7/32)`. -/
theorem fraction_bound (hn : 1 ≤ N) (hl : 0 ≤ p) (hu : p ≤ 1) (hc : 0 ≤ C)
    (h : ∀ t, M ≤ t → t < N.sqrt → Strip P p (C * (N : ℝ) ^ (9 / 32 : ℝ)) t) :
    |fraction P N - p| ≤ ((M : ℝ) ^ 2 + 1) / N + 3 / √(N : ℝ) +
      C * (N : ℝ) ^ (-7 / 32 : ℝ) := by
  classical
  have hp : (0 : ℝ) < N := by positivity
  have he : 0 ≤ C * (N : ℝ) ^ (9 / 32 : ℝ) := by positivity
  have hh := count_bound hl hu he h
  have hy := mul_le_mul_of_nonneg_right (Real.nat_sqrt_le_real_sqrt (a := N))
    (add_nonneg he (by norm_num : (0 : ℝ) ≤ 3))
  have hs : 3 / √(N : ℝ) * N = 3 * √(N : ℝ) := by
    rw [div_mul_eq_mul_div, div_eq_iff (by positivity), mul_assoc, Real.mul_self_sqrt hp.le]
  have hw : (N : ℝ) ^ (-7 / 32 : ℝ) * N = √(N : ℝ) * (N : ℝ) ^ (9 / 32 : ℝ) := by
    rw [← Real.rpow_add_one hp.ne', Real.sqrt_eq_rpow, ← Real.rpow_add hp]
    norm_num
  rw [fraction, div_sub' hp.ne', mul_comm (N : ℝ) p, abs_div, abs_of_pos hp,
    div_le_iff₀ hp, add_mul, add_mul, div_mul_cancel₀ _ hp.ne', hs, mul_assoc C, hw]
  apply hh.trans
  linarith only [hy]

/-- An explicit coefficient, including the initial exceptional interval. -/
theorem rate (hl : 0 ≤ p) (hu : p ≤ 1) (hc : 0 ≤ C)
    (h : ∀ N : ℕ, 1 ≤ N → ∀ t, M ≤ t → t < N.sqrt →
      Strip P p (C * (N : ℝ) ^ (9 / 32 : ℝ)) t) :
    (fun N => fraction P N - p) =O[atTop] (fun N : ℕ => (N : ℝ) ^ (-7 / 32 : ℝ)) := by
  refine IsBigO.of_bound ((M : ℝ) ^ 2 + 4 + C) ?_
  filter_upwards [eventually_ge_atTop 1] with N hn
  have hh := fraction_bound hn hl hu hc (h N hn)
  have hp : 1 ≤ (N : ℝ) := by exact_mod_cast hn
  have ha : (N : ℝ)⁻¹ ≤ (N : ℝ) ^ (-7 / 32 : ℝ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hp (by norm_num)
  have hb : (√(N : ℝ))⁻¹ ≤ (N : ℝ) ^ (-7 / 32 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le hp (by norm_num)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  apply hh.trans
  rw [div_eq_mul_inv, div_eq_mul_inv]
  linarith only [mul_le_mul_of_nonneg_left ha
    (by positivity : 0 ≤ (M : ℝ) ^ 2 + 1), hb]

theorem density_of_rate {f : ℕ → ℝ}
    (h : (fun N => f N - p) =O[atTop] (fun N : ℕ => (N : ℝ) ^ (-7 / 32 : ℝ))) :
    Tendsto f atTop (𝓝 p) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ht : Tendsto (fun N : ℕ => (N : ℝ) ^ (-7 / 32 : ℝ)) atTop (𝓝 0) := by
    convert (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 7 / 32)).comp
      tendsto_natCast_atTop_atTop using 1
    simp [Function.comp_def, neg_div]
  simpa using (h.trans_tendsto ht).norm

end Prefix

end PauliReadout.Critical
