/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Analysis.CouplingDecay
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# From finite product sums to the central limit theorem

A bridge from explicit finite weight tables to Mathlib's central
limit theorem. There is no need to supply a probability space or
construct an infinite stream of samples. The proof uses Mathlib's
characteristic-function limit for a centered unit-variance variable.
-/

open MeasureTheory ProbabilityTheory Filter Finset ProductCoupling
open scoped Real ENNReal Topology

namespace FiniteCLT

noncomputable section

variable {A : Type*} [Fintype A] {w : A → ℝ}

section Atomic

/-- The atomic measure of a finite weighted table of real numbers. -/
def atomic (w x : A → ℝ) : Measure ℝ :=
  ∑ a, ENNReal.ofReal (w a) • Measure.dirac (x a)

theorem probability (hw : ∀ a, 0 ≤ w a) (ht : ∑ a, w a = 1) (x : A → ℝ) :
    IsProbabilityMeasure (atomic w x) := by
  constructor
  rw [atomic,sum_apply]
  simp only [smul_apply,measure_univ,smul_eq_mul,mul_one,
    ← ENNReal.ofReal_sum_of_nonneg (fun i _ => hw i),ht,ENNReal.ofReal_one]

theorem expectation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hw : ∀ a, 0 ≤ w a) (x : A → ℝ) (f : ℝ → E) :
    ∫ u, f u ∂atomic w x = ∑ a, w a • f (x a) := by
  unfold atomic
  rw [integral_finsetSum_measure]
  · refine sum_congr rfl fun a _ => ?_
    rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (hw a)]
  exact fun a _ => (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem tail (hw : ∀ a, 0 ≤ w a) (x : A → ℝ) (t : ℝ) :
    (atomic w x).real (Set.Ioi t) = ∑ a with t < x a, w a := by
  rw [Measure.real_def,atomic,sum_apply,← ENNReal.toReal_ofReal
    (show 0 ≤ ∑ a with t < x a, w a from sum_nonneg fun i _ => hw i),
    ENNReal.ofReal_sum_of_nonneg (fun i _ => hw i),sum_filter]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  rw [smul_apply,Measure.dirac_apply' _ measurableSet_Ioi]
  by_cases h : t < x a <;> simp [h]

theorem char (hw : ∀ a, 0 ≤ w a) (x : A → ℝ) (t : ℝ) :
    charFun (atomic w x) t =
      ∑ a, (w a : ℂ) * Complex.exp ((↑(x a * t) : ℂ) * Complex.I) := by
  rw [charFun_apply,expectation hw]
  simp only [Real.inner_apply,Complex.real_smul]

end Atomic

/-- Normalized sum on words of length `n` over the alphabet `A`. -/
def statistic (x : A → ℝ) {n : ℕ} (s : Fin n → A) : ℝ :=
  (√(n : ℝ))⁻¹ * ∑ i, x (s i)

omit [Fintype A] in
theorem word_nonneg (hw : ∀ a, 0 ≤ w a) {n : ℕ} (s : Fin n → A) :
    0 ≤ DiscreteEntropy.iid w s := prod_nonneg fun _ _ => hw _

def sample (hw : ∀ a, 0 ≤ w a) (ht : ∑ a, w a = 1) (x : A → ℝ) (n : ℕ) :
    ProbabilityMeasure ℝ :=
  ⟨atomic (DiscreteEntropy.iid w) (statistic x),probability (word_nonneg hw)
      (DiscreteEntropy.sum_iid (M := Fin n) ht) _⟩

theorem product_char (hw : ∀ a, 0 ≤ w a) (ht : ∑ a, w a = 1) (x : A → ℝ)
    (n : ℕ) (t : ℝ) :
    charFun (sample hw ht x n : Measure ℝ) t =
      charFun (atomic w x) ((√(n : ℝ))⁻¹ * t) ^ n := by
  change charFun (atomic (DiscreteEntropy.iid w) (@statistic A x n)) t = _
  rw [char (word_nonneg hw),char hw,
    show ∀ z : ℂ, z ^ n = ∏ _ : Fin n, z by simp]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [prod_mul_distrib,← Complex.exp_sum,DiscreteEntropy.iid,Complex.ofReal_prod]
  congr 2
  rw [statistic,← sum_mul,← Complex.ofReal_sum,← sum_mul]
  push_cast
  ring

/-- The standard normal probability law. -/
def normal : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1,inferInstance⟩

theorem limit (hw : ∀ a, 0 ≤ w a) (ht : ∑ a, w a = 1) (x : A → ℝ)
    (h₀ : ∑ a, w a * x a = 0) (h₁ : ∑ a, w a * x a ^ 2 = 1) :
    Tendsto (sample hw ht x) atTop (𝓝 normal) := by
  have := probability hw ht x
  have hm : ∫ u, id u ∂atomic w x = 0 := by
    rw [expectation hw]
    exact h₀
  have hs : ∫ u, ((id : ℝ → ℝ) ^ 2) u ∂atomic w x = 1 := by
    rw [expectation hw]
    exact h₁
  refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 fun t => ?_
  have h := tendsto_charFun_inv_sqrt_mul_pow
    (show AEMeasurable id (atomic w x) from aemeasurable_id) hm hs t
  rw [Measure.map_id] at h
  simp_rw [product_char]
  change Tendsto _ _ (𝓝 (charFun (gaussianReal 0 1) _))
  simpa [charFun_gaussianReal,neg_div] using h

end

end FiniteCLT
