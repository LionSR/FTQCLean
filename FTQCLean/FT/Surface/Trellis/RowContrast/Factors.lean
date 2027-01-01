/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Probability.StatDist
import FTQCLean.FT.Surface.Trellis.RowContrast.Product
import FTQCLean.FT.Surface.Trellis.RowContrast.IID

/-!
# Splitting a mark law by its actual readout effect

Draw two independent possible marks, conditional on a visible
binary error being absent or present. A fresh binary choice with
the correct rate returns the original mark law. The other bits of
the mark can be arbitrarily correlated with the visible error.
-/

open Finset

namespace SurfaceComputation.Marked.Disintegration

open ToggleLaw (factor)

variable {A : Type} [Fintype A] (P : A → Prop) [DecidablePred P]
    (μ : A → ℝ) (q : ℝ)

noncomputable def low (x : A) := if P x then 0 else μ x / (1 - q)
noncomputable def high (x : A) := if P x then μ x / q else 0
noncomputable def pair (b : A × A) := low P μ q b.1 * high P μ q b.2

variable {μ q} (hp : 0 < q) (hu : q < 1) (hm : IsProbDist μ)
    (h : ∑ a with P a, μ a = q)

include hp h in
theorem sum_high : ∑ x, high P μ q x = 1 := by
  have e : ∑ x, high P μ q x = (∑ a with P a, μ a) / q := by
    rw [sum_filter, sum_div]
    exact sum_congr rfl fun i _ => by by_cases a : P i <;> simp [high, a]
  rw [e, h, div_self hp.ne']

include hu hm h in
theorem sum_low : ∑ x, low P μ q x = 1 := by
  have n : ∑ a with ¬P a, μ a = 1 - q := by
    have e := sum_filter_add_sum_filter_not univ P μ
    rw [h, hm.sum_eq_one] at e
    linarith
  have e : ∑ x, low P μ q x = (∑ a with ¬P a, μ a) / (1 - q) := by
    rw [sum_filter, sum_div]
    exact sum_congr rfl fun i _ => by by_cases a : P i <;> simp [low, a]
  rw [e, n, div_self (sub_pos.mpr hu).ne']

include hp hu hm h in
theorem law : IsProbDist (pair P μ q) := by
  constructor
  · rintro ⟨x, y⟩
    have k := sub_pos.mpr hu
    unfold pair low high
    split_ifs <;> exact mul_nonneg (by first | exact div_nonneg (hm.nonneg _) k.le | positivity)
      (by first | exact div_nonneg (hm.nonneg _) hp.le | positivity)
  rw [Fintype.sum_prod_type]
  simp only [pair, ← mul_sum, sum_high P hp h, mul_one, sum_low P hu hm h]

omit [Fintype A] in
theorem compatible (b : A × A) (hb : pair P μ q b ≠ 0) : ¬P b.1 ∧ P b.2 := by
  constructor
  · intro e
    simp [pair, low, e] at hb
  by_contra e
  simp [pair, high, e] at hb

end SurfaceComputation.Marked.Disintegration
