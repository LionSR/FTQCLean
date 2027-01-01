/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.RowContrast.Vector

/-!
# Exact expectation and a bound uniform in the other mark bits

The independent background is drawn first. The new Bernoulli
set records the tested bit of each realized physical mark. No
independence between that bit and the other bits is assumed.
-/

open Finset

namespace SurfaceComputation.Marked.Disintegration

open ToggleLaw (weight)

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    (P : A → Prop) [DecidablePred P] {μ : A → ℝ} {q : ℝ}
    (hp : 0 < q) (hu : q < 1) (hm : IsProbDist μ) (h : ∑ a with P a, μ a = q)

include hp hu hm h

theorem expectation (g : (I → A) → ℝ) :
    ∑ z, (∏ i, μ (z i)) * g z =
    ∑ f, background P μ q f * ∑ S, weight q S * g (sample f S) := by
  classical
  have eq (S : Finset I) : ∑ f, background P μ q f * g (sample f S) =
      ∑ z, (∑ f with sample f S = z, background P μ q f) * g z := by
    simp_rw [sum_filter, sum_mul]
    rw [sum_comm (s := (univ : Finset (I → A)))]
    simp [ite_mul]
  conv_rhs =>
    simp only [mul_sum, mul_left_comm (background _ _ _ _) (weight _ _)]
    rw [sum_comm]
  simp_rw [← mul_sum, eq, mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  simp_rw [← mul_assoc, cylinder P z _ hp hu hm h, ite_mul, zero_mul]
  simp

theorem bound (g : (I → A) → ℝ) (c : ℝ)
    (hc : ∀ f : I → A × A, (∀ i, ¬P (f i).1 ∧ P (f i).2) →
      |∑ S, weight q S * g (sample f S)| ≤ c) :
    |∑ z, (∏ i, μ (z i)) * g z| ≤ c := by
  have hv := background_prob (I := I) P hp hu hm h
  rw [expectation P hp hu hm h]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (show
    ∑ f : I → A × A, background P μ q f * c ≤ c by rw [← sum_mul, hv.sum_eq_one, one_mul]))
  refine sum_le_sum fun f _ => ?_
  rw [abs_mul, abs_of_nonneg (hv.nonneg f)]
  by_cases e : background P μ q f = 0
  · rw [e, zero_mul, zero_mul]
  refine mul_le_mul_of_nonneg_left (hc _ (fun i => compatible P (f i)
    (μ := μ) (q := q) (fun a => e (prod_eq_zero (mem_univ i) a)))) (hv.nonneg f)

end SurfaceComputation.Marked.Disintegration
