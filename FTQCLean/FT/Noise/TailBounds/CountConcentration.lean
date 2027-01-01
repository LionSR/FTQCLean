/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.Models.Majority
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp

/-!
# A small-mean concentration bound for local-stochastic marks

At mean budget `m = nq`, an excess of `√(2mx) + x/2` gives upper
tail at most `exp(-x)`. This is a convenient explicit inversion of
the moment bound with no independence assumption. It retains the
leading square-root coefficient when `x = o(m)`.
-/

open Finset Real

namespace IsLocalStochastic

variable {X : Type*} [Fintype X] [DecidableEq X] {w : Finset X → ℝ}
  {q a x : ℝ}

/-- Exponential moment with base `1+a`. -/
theorem count_moment (hw : IsLocalStochastic w (fun _ => q)) (ha : 0 ≤ a) :
    ∑ S, w S * (1 + a) ^ S.card ≤ (1 + q * a) ^ Fintype.card X := by
  have h := hw.prod_moment_with_subset_le ∅ univ (by simp) ha
  have he (S : Finset X) : (∏ i, (1 + if i ∈ S then a else 0)) = (1 + a) ^ S.card := by
    rw [← prod_const, ← Fintype.prod_ite_mem S]
    exact prod_congr rfl fun i _ => by split <;> simp_all
  simpa [he] using h

/-- Exponential tilt with the full binomial moment. -/
theorem count_chernoff (hw : IsLocalStochastic w (fun _ => q))
    (ha : 0 ≤ a) {r : ℝ} :
    ∑ S with r ≤ (S.card : ℝ), w S ≤
      (1 + q * a) ^ Fintype.card X / exp (r * log (1 + a)) := by
  have ht : 0 ≤ log (1 + a) := log_nonneg (by linarith)
  rw [le_div_iff₀ (exp_pos _), sum_mul]
  calc
    _ ≤ ∑ S, w S * (1 + a) ^ S.card := by
      refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg
        (subset_univ _) (fun S _ _ => mul_nonneg (hw.nonneg S) (by positivity)))
      intro S hs
      apply mul_le_mul_of_nonneg_left _ (hw.nonneg _)
      rw [← exp_log (by positivity : 0 < (1 + a) ^ S.card), log_pow]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (mem_filter.mp hs).2 ht)
    _ ≤ _ := hw.count_moment ha

/-- A finite Chernoff inequality with a free positive tilt parameter. -/
theorem count_exponential (hw : IsLocalStochastic w (fun _ => q))
    (hq : 0 ≤ q) (ha : 0 ≤ a) {r : ℝ} :
    ∑ S with r ≤ (S.card : ℝ), w S ≤
      exp (Fintype.card X * q * a - r * log (1 + a)) := by
  rw [Real.exp_sub]
  refine (hw.count_chernoff ha).trans (div_le_div_of_nonneg_right ?_ (exp_pos _).le)
  rw [mul_assoc, Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (q * a)]) _

/-- A sufficient total count for failure at most `exp(-x)`. -/
noncomputable def allowance (m x : ℝ) := m + Real.sqrt (2 * m * x) + x / 2

/-- Explicit tilt certifying the stated count allowance. -/
theorem allowance_tilt {m : ℝ} (hm : 0 < m) (hx : 0 < x) :
    ∃ a : ℝ, 0 < a ∧ m * a - allowance m x * log (1 + a) ≤ -x := by
  let y := Real.sqrt (2 * m * x)
  have hy : 0 < y := by unfold y; positivity
  have he : y ^ 2 = 2 * m * x := Real.sq_sqrt (by positivity)
  let a := y / m
  have ha : 0 < a := by unfold a; positivity
  have hay : m * a = y := mul_div_cancel₀ _ hm.ne'
  refine ⟨a,ha,?_⟩
  have ht : 0 ≤ allowance m x := by unfold allowance; positivity
  have h : y + x ≤ allowance m x * (2 * a / (a + 2)) := by
    change _ ≤ (m + y + x / 2) * _
    unfold a
    field_simp
    nlinarith only [he]
  linarith only [hay,h,mul_le_mul_of_nonneg_left (le_log_one_add_of_nonneg ha.le) ht]

/-- **Explicit local-stochastic tail.** This form can be used for a
block, a time window, or the entire report stream. -/
theorem count_concentration (hw : IsLocalStochastic w (fun _ => q))
    (hm : 0 < Fintype.card X * q) (hx : 0 < x) :
    ∑ S with allowance (Fintype.card X * q) x ≤ (S.card : ℝ), w S ≤ exp (-x) := by
  obtain ⟨a,ha,he⟩ := allowance_tilt hm hx
  have hq : 0 < q := pos_of_mul_pos_right hm (Nat.cast_nonneg _)
  exact (hw.count_exponential hq.le ha.le).trans (Real.exp_le_exp.mpr he)

end IsLocalStochastic
