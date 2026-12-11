/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Learning.RankCorrelation

/-!
# Binary classification metrics: F₁ and the Matthews correlation coefficient

For labels `y` and predictions `ŷ` on `n` examples, let `TP, FP, FN, TN` be the entries of the
confusion matrix, precision `P = TP / (TP + FP)` and recall `R = TP / (TP + FN)`.

* `ClassificationMetrics.f1_eq`: the F₁ score, the harmonic mean of `P` and `R`, equals
  `2 TP / (2 TP + FP + FN)`; it lies between `min(P, R)` and the arithmetic mean
  (`ClassificationMetrics.f1_le_mean`, `ClassificationMetrics.min_le_f1`).
* `ClassificationMetrics.mcc_eq` (**Matthews**): the Pearson correlation of the 0/1 indicator
  vectors of `ŷ` and `y` is
  `MCC = (TP · TN - FP · FN) / √((TP + FP)(TP + FN)(TN + FP)(TN + FN))`.

## References

* C. J. van Rijsbergen, *Information Retrieval*, Butterworths (1979), Ch. 7.
* B. W. Matthews, *Comparison of the predicted and observed secondary structure of T4 phage
  lysozyme*, Biochim. Biophys. Acta 405 (1975), 442–451.
-/

open Finset Real

namespace ClassificationMetrics

/-- The harmonic mean of precision and recall. -/
noncomputable def f1 (P R : ℝ) : ℝ := 2 * P * R / (P + R)

/-- **F₁ in confusion-matrix form.** -/
theorem f1_eq {tp fp fn : ℝ} (htp : 0 < tp) (hfp : 0 ≤ fp) (hfn : 0 ≤ fn) :
    f1 (tp / (tp + fp)) (tp / (tp + fn)) = 2 * tp / (2 * tp + fp + fn) := by
  have h1 : 0 < tp + fp := by linarith
  have h2 : 0 < tp + fn := by linarith
  rw [f1]
  field_simp
  ring

theorem f1_le_mean {P R : ℝ} (h : 0 < P + R) :
    f1 P R ≤ (P + R) / 2 := by
  rw [f1, div_le_div_iff₀ h two_pos]
  nlinarith [sq_nonneg (P - R)]

theorem min_le_f1 {P R : ℝ} (hP : 0 ≤ P) (hR : 0 ≤ R) (h : 0 < P + R) :
    min P R ≤ f1 P R := by
  rw [f1, le_div_iff₀ h]
  rcases le_total P R with hle | hle
  · rw [min_eq_left hle]; nlinarith
  · rw [min_eq_right hle]; nlinarith

variable {n : ℕ}

/-- The `0/1` indicator. -/
def ind (b : Bool) : ℝ := if b then 1 else 0

/-- The confusion-matrix entries. -/
def TP (y yh : Fin n → Bool) : ℕ := #{i | yh i = true ∧ y i = true}
def FP (y yh : Fin n → Bool) : ℕ := #{i | yh i = true ∧ y i = false}
def FN (y yh : Fin n → Bool) : ℕ := #{i | yh i = false ∧ y i = true}
def TN (y yh : Fin n → Bool) : ℕ := #{i | yh i = false ∧ y i = false}

theorem sum_ind_mul (y yh : Fin n → Bool) :
    ∑ i, ind (yh i) * ind (y i) = TP y yh := by
  rw [TP, ← sum_boole]
  exact sum_congr rfl fun i _ => by cases yh i <;> cases y i <;> simp [ind]

theorem sum_ind_pred (y yh : Fin n → Bool) : ∑ i, ind (yh i) = TP y yh + FP y yh := by
  rw [TP, FP, ← sum_boole, ← sum_boole, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by cases yh i <;> cases y i <;> simp [ind]

theorem sum_ind_label (y yh : Fin n → Bool) : ∑ i, ind (y i) = TP y yh + FN y yh := by
  rw [TP, FN, ← sum_boole, ← sum_boole, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by cases yh i <;> cases y i <;> simp [ind]

theorem card_eq (y yh : Fin n → Bool) :
    (n : ℝ) = TP y yh + FP y yh + FN y yh + TN y yh := by
  have : ∑ _i : Fin n, (1 : ℝ) = TP y yh + FP y yh + FN y yh + TN y yh := by
    simp only [TP, FP, FN, TN, ← sum_boole]
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by cases yh i <;> cases y i <;> simp
  simpa using this

theorem ind_sq (b : Bool) : ind b * ind b = ind b := by cases b <;> simp [ind]

/-- **The Matthews correlation coefficient is the Pearson correlation of the indicators.** -/
theorem mcc_eq (hn : 0 < n) (y yh : Fin n → Bool) :
    RankCorrelation.corr (fun i => ind (yh i)) (fun i => ind (y i)) =
      ((TP y yh : ℝ) * TN y yh - FP y yh * FN y yh) /
        √(((TP y yh : ℝ) + FP y yh) * (TP y yh + FN y yh) * (TN y yh + FP y yh) *
          (TN y yh + FN y yh)) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hn0 : (0 : ℝ) < n := by positivity
  rw [RankCorrelation.corr, RankCorrelation.cov_eq _ _ hn', RankCorrelation.cov_eq _ _ hn',
    RankCorrelation.cov_eq _ _ hn']
  simp only [ind_sq, sum_ind_mul]
  rw [sum_ind_pred y yh, sum_ind_label y yh]
  set a : ℝ := (TP y yh : ℝ)
  set b : ℝ := (FP y yh : ℝ)
  set c : ℝ := (FN y yh : ℝ)
  set d : ℝ := (TN y yh : ℝ)
  have hN : (n : ℝ) = a + b + c + d := card_eq y yh
  have hA : a + b - (a + b) * (a + b) / n = (a + b) * (d + c) / n := by
    rw [sub_eq_iff_eq_add, ← add_div, eq_div_iff hn']
    linear_combination (a + b) * hN
  have hB : a + c - (a + c) * (a + c) / n = (a + c) * (d + b) / n := by
    rw [sub_eq_iff_eq_add, ← add_div, eq_div_iff hn']
    linear_combination (a + c) * hN
  have hC : a - (a + b) * (a + c) / n = (a * d - b * c) / n := by
    rw [sub_eq_iff_eq_add, ← add_div, eq_div_iff hn']
    linear_combination a * hN
  rw [hA, hB, hC]
  have hprod : (a + b) * (d + c) / n * ((a + c) * (d + b) / n) =
      ((a + b) * (a + c) * (d + b) * (d + c)) / n ^ 2 := by ring
  rw [hprod, sqrt_div' _ (by positivity), sqrt_sq hn0.le, div_div_div_cancel_right₀ hn']

end ClassificationMetrics
