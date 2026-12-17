/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Coding.ShannonEntropy
import FTQCLean.ForMathlib.Learning.Welford
import Mathlib.Tactic.LinearCombination

/-!
# Proper scoring rules and the Murphy decomposition of the Brier score

A forecast `q` of a categorical outcome is scored, after the outcome `y` is seen, by the
**Brier score** `B(q, y) = ∑ᵢ (qᵢ - [i = y])²` or the **log score** `-log q_y`.

* `ScoringRules.expected_brier`: under the true distribution `p`,
  `E_p B(q) = ∑ᵢ (qᵢ - pᵢ)² + ∑ᵢ pᵢ (1 - pᵢ)`, so the Brier score is **strictly proper**: honest
  forecasting `q = p` is the unique minimizer (`ScoringRules.brier_proper`).
* `ScoringRules.log_proper`: the log score is proper, `E_p[-log p_y] ≤ E_p[-log q_y]` (Gibbs).
* `ScoringRules.murphy` (**Murphy's decomposition**): for binary outcomes `oⱼ ∈ {0, 1}` and
  forecasts `fⱼ` taking values `v` with counts `n_v` and conditional frequencies `ō_v`,
  `∑ⱼ (fⱼ - oⱼ)² = ∑_v n_v (v - ō_v)² - ∑_v n_v (ō_v - ō)² + n ō (1 - ō)`:
  Brier score = reliability - resolution + uncertainty.

## References

* G. W. Brier, *Verification of forecasts expressed in terms of probability*, Mon. Weather Rev.
  78 (1950), 1–3.
* A. H. Murphy, *A new vector partition of the probability score*, J. Appl. Meteor. 12 (1973),
  595–600.
* T. Gneiting, A. E. Raftery, *Strictly proper scoring rules, prediction, and estimation*,
  J. Amer. Statist. Assoc. 102 (2007), 359–378.
-/

open Finset Real

namespace ScoringRules

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- The Brier score of the forecast `q` on the outcome `y`. -/
def brier (q : K → ℝ) (y : K) : ℝ := ∑ i, (q i - if i = y then 1 else 0) ^ 2

/-- **The expected Brier score.** -/
theorem expected_brier {p : K → ℝ} (hp1 : ∑ i, p i = 1) (q : K → ℝ) :
    ∑ y, p y * brier q y = ∑ i, (q i - p i) ^ 2 + ∑ i, p i * (1 - p i) := by
  have hb : ∀ y, brier q y = ∑ i, q i ^ 2 - 2 * q y + 1 := fun y => by
    have : ∀ i, (q i - if i = y then 1 else 0) ^ 2 =
        q i ^ 2 - 2 * (if i = y then q i else 0) + (if i = y then 1 else 0) := fun i => by
      split_ifs <;> ring
    simp only [brier, this, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_ite_eq', mem_univ,
      ite_true]
  have L : ∑ y, p y * brier q y = ∑ i, q i ^ 2 - 2 * ∑ i, p i * q i + 1 := by
    simp only [hb, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, ← sum_mul, hp1, one_mul,
      mul_one]
    congr 2
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  have R : ∑ i, (q i - p i) ^ 2 + ∑ i, p i * (1 - p i) =
      ∑ i, q i ^ 2 - 2 * ∑ i, p i * q i + 1 := by
    have : ∀ i, (q i - p i) ^ 2 + p i * (1 - p i) = q i ^ 2 - 2 * (p i * q i) + p i :=
      fun i => by ring
    rw [← sum_add_distrib, sum_congr rfl fun i _ => this i, sum_add_distrib, sum_sub_distrib,
      hp1, mul_sum]
  rw [L, R]

/-- **The Brier score is strictly proper.** -/
theorem brier_proper {p : K → ℝ} (hp1 : ∑ i, p i = 1) (q : K → ℝ) :
    ∑ y, p y * brier p y + ∑ i, (q i - p i) ^ 2 = ∑ y, p y * brier q y := by
  rw [expected_brier hp1, expected_brier hp1]
  have : ∑ i, (p i - p i) ^ 2 = 0 := by simp
  rw [this]
  ring

theorem brier_proper_eq {p : K → ℝ} (hp1 : ∑ i, p i = 1) {q : K → ℝ}
    (h : ∑ y, p y * brier q y ≤ ∑ y, p y * brier p y) : q = p := by
  rw [← brier_proper hp1 q] at h
  have h0 : ∑ i, (q i - p i) ^ 2 = 0 :=
    le_antisymm (by linarith) (sum_nonneg fun i _ => sq_nonneg _)
  funext i
  have := (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (q i - p i)).1 h0 i (mem_univ _)
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)

omit [DecidableEq K] in
/-- **The log score is proper** (Gibbs' inequality). -/
theorem log_proper {p q : K → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (hq0 : ∀ i, 0 ≤ q i)
    (hq1 : ∑ i, q i ≤ 1) (hpq : ∀ i, 0 < p i → 0 < q i) :
    ∑ y, p y * -log (p y) ≤ ∑ y, p y * -log (q y) := by
  have := DiscreteEntropy.gibbs hp0 hp1 hq0 hq1 hpq
  rw [DiscreteEntropy.H_eq_sum_mul_neg_log] at this
  simpa [mul_neg, sum_neg_distrib] using this

section Murphy

variable {ι : Type*} [Fintype ι]

/-- The number of forecasts equal to `v`. -/
noncomputable def cnt (f : ι → ℝ) (v : ℝ) : ℝ := #{j | f j = v}

/-- The observed frequency among forecasts equal to `v`. -/
noncomputable def obar (f o : ι → ℝ) (v : ℝ) : ℝ := (∑ j ∈ univ.filter (f · = v), o j) / cnt f v

theorem cnt_mul_obar (f o : ι → ℝ) {v : ℝ} (hv : v ∈ univ.image f) :
    cnt f v * obar f o v = ∑ j ∈ univ.filter (f · = v), o j := by
  obtain ⟨j, -, rfl⟩ := mem_image.1 hv
  have : cnt f (f j) ≠ 0 := by
    simp only [cnt, Nat.cast_ne_zero, ← pos_iff_ne_zero, card_pos]
    exact ⟨j, mem_filter.2 ⟨mem_univ _, rfl⟩⟩
  rw [obar, mul_div_cancel₀ _ this]

/-- **Murphy's decomposition**: Brier = reliability - resolution + uncertainty. -/
theorem murphy [Nonempty ι] (f o : ι → ℝ) (ho : ∀ j, o j = 0 ∨ o j = 1) :
    let n : ℝ := Fintype.card ι
    let ō := (∑ j, o j) / n
    ∑ j, (f j - o j) ^ 2 =
      ∑ v ∈ univ.image f, cnt f v * (v - obar f o v) ^ 2 -
        ∑ v ∈ univ.image f, cnt f v * (obar f o v - ō) ^ 2 + n * ō * (1 - ō) := by
  intro n ō
  set V := univ.image f
  have hn : n ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hmaps : ∀ j ∈ (univ : Finset ι), f j ∈ V := fun j _ => mem_image_of_mem f (mem_univ j)
  -- regroup by forecast value
  have hA : ∀ g : ι → ℝ, ∑ j, g j = ∑ v ∈ V, ∑ j ∈ univ.filter (f · = v), g j := fun g =>
    (sum_fiberwise_of_maps_to hmaps g).symm
  have hcnt : ∑ v ∈ V, cnt f v = n := by
    have := hA fun _ => 1
    simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at this
    exact this.symm
  have hS1 : ∑ v ∈ V, cnt f v * obar f o v = n * ō := by
    rw [sum_congr rfl fun v hv => cnt_mul_obar f o hv, ← hA, mul_div_cancel₀ _ hn]
  have hsq : ∀ j, o j ^ 2 = o j := fun j => by rcases ho j with h | h <;> simp [h]
  -- within one group
  have hB : ∀ v ∈ V, ∑ j ∈ univ.filter (f · = v), (f j - o j) ^ 2 =
      cnt f v * (v - obar f o v) ^ 2 + (cnt f v * obar f o v - cnt f v * obar f o v ^ 2) := by
    intro v hv
    have hc := cnt_mul_obar f o hv
    have e : ∀ j ∈ univ.filter (f · = v), (f j - o j) ^ 2 =
        o j - 2 * v * o j + v ^ 2 := fun j hj => by
      rw [(mem_filter.1 hj).2]; linear_combination hsq j
    rw [sum_congr rfl e, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← hc, sum_const,
      nsmul_eq_mul]
    simp only [cnt]
    ring
  rw [hA, sum_congr rfl hB, sum_add_distrib, sum_sub_distrib]
  have hR : ∑ v ∈ V, cnt f v * (obar f o v - ō) ^ 2 =
      ∑ v ∈ V, cnt f v * obar f o v ^ 2 - 2 * ō * (n * ō) + ō ^ 2 * n := by
    rw [← hS1, ← hcnt, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun v _ => by ring
  rw [hR, hS1]
  ring

end Murphy

end ScoringRules
