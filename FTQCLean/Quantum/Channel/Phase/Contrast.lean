/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Phase.Law

/-!
# The classical floor of the dephasing test

Centering the phase test before applying Cauchy–Schwarz keeps the
classical success floor exactly. Equivalently this is the contraction
of the chi-squared divergence under a binary randomized test.
It matters even for transmission of a single logical qubit.
-/

open Finset

namespace KrausFamily.HasTestBudget

variable {I : Type} [Fintype I] [Nonempty I] {d : ℝ} {g : I → ℝ}

/-- If the uniform acceptance is at most `1/d ≤ 1/2`, the advantage
over `1/d` under any law is controlled by its chi-squared divergence
from the uniform law. -/
theorem centered (h : HasTestBudget d (Fintype.card I) g) (hd : 2 ≤ d)
    (p : I → ℝ) (hp : ∑ i, p i = 1) (hs : 1 ≤ d * ∑ i, p i * g i) :
    (d * (∑ i, p i * g i) - 1) ^ 2 ≤
      (d - 1) * (Fintype.card I * (∑ i, p i ^ 2) - 1) := by
  let n : ℝ := Fintype.card I
  have hn : 0 < n := by unfold n; positivity
  let X := fun i => n * p i - 1
  let Y := fun i => d * g i - 1
  have hxy : n * (d * (∑ i, p i * g i) - 1) ≤ ∑ i, X i * Y i := by
    have hi (i : I) : X i * Y i = n * d * (p i * g i) - n * p i - d * g i + 1 := by
      unfold X Y
      ring
    simp only [hi, sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum, hp, sum_const,
      card_univ, nsmul_eq_mul, mul_one]
    unfold n
    linarith only [h.budget]
  have hxx : (∑ i, X i ^ 2) = n * (n * (∑ i, p i ^ 2) - 1) := by
    have hi (i : I) : X i ^ 2 = n ^ 2 * p i ^ 2 - 2 * n * p i + 1 := by
      unfold X
      ring
    simp only [hi, sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum, hp, sum_const,
      card_univ, nsmul_eq_mul]
    unfold n
    ring
  have hyy : (∑ i, Y i ^ 2) ≤ (d - 1) * n := by
    have hi (i : I) : Y i ^ 2 ≤ (d - 2) * d * g i + 1 := by
      have hi' : g i ^ 2 ≤ g i := by
        rw [sq]
        exact mul_le_of_le_one_right (h.nonneg i) (h.le_one i)
      unfold Y
      linarith only [mul_le_mul_of_nonneg_left hi' (sq_nonneg d)]
    refine (sum_le_sum fun i _ => hi i).trans ?_
    rw [sum_add_distrib, ← Finset.mul_sum, sum_const, card_univ, nsmul_eq_mul]
    unfold n
    linarith only [mul_le_mul_of_nonneg_left h.budget (sub_nonneg.mpr hd)]
  apply le_of_mul_le_mul_left _ (pow_pos hn 2)
  rw [← mul_pow]
  refine (pow_le_pow_left₀ (mul_nonneg hn.le (sub_nonneg.mpr hs)) hxy 2).trans
    ((sum_mul_sq_le_sq_mul_sq univ X Y).trans ?_)
  refine (mul_le_mul_of_nonneg_left hyy (sum_nonneg fun i _ => sq_nonneg _)).trans_eq ?_
  rw [hxx]
  unfold n
  ring

end KrausFamily.HasTestBudget

namespace KrausFamily

/-- Information demand in nats for a `d`-dimensional target, used when
`1 / d ≤ η`. At perfect success this is `log d`. -/
noncomputable def phaseDemand (d η : ℝ) : ℝ := Real.log (1 + (d * η - 1) ^ 2 / (d - 1))

theorem phaseDemand_pos {d η : ℝ} (hd : 1 < d) (hη : 1 < d * η) :
    0 < phaseDemand d η :=
  Real.log_pos (lt_add_of_pos_right _ (div_pos (pow_pos (sub_pos.mpr hη) 2) (sub_pos.mpr hd)))

variable {A : Type} [Fintype A] [DecidableEq A] {d η : ℝ} {g : (A → F2) → ℝ}

/-- Additive coherence constraint with the exact classical success floor.
It allows fully protected, partially coherent and completely dephased atoms
in the same cut. -/
theorem HasTestBudget.demand (h : HasTestBudget d (2 ^ Fintype.card A) g)
    (hd : 2 ≤ d) (p : A → ℝ) (hη : 1 ≤ d * η) (hs : η ≤ ∑ x, phaseLaw p x * g x) :
    phaseDemand d η ≤ ∑ i, Real.log (1 + (1 - 2 * p i) ^ 2) := by
  have hh : HasTestBudget d (Fintype.card (A → F2)) g := by
    rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Nat.cast_ofNat]
    exact h
  have hd' : 0 < d - 1 := by linarith
  have hs' := mul_le_mul_of_nonneg_left hs (show 0 ≤ d by linarith)
  have hc := hh.centered hd (phaseLaw p) (sum_phaseLaw p) (hη.trans hs')
  rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Nat.cast_ofNat, collision_phaseLaw] at hc
  rw [phaseDemand, ← Real.log_prod (fun i _ => by positivity)]
  refine Real.log_le_log (by positivity) (le_sub_iff_add_le'.mp ?_)
  exact (div_le_iff₀' hd').mpr ((pow_le_pow_left₀ (sub_nonneg.mpr hη)
    (sub_le_sub_right hs' 1) 2).trans hc)

theorem HasTestBudget.visibility (h : HasTestBudget d (2 ^ Fintype.card A) g)
    (hd : 2 ≤ d) (p : A → ℝ) (hη : 1 ≤ d * η) (hs : η ≤ ∑ x, phaseLaw p x * g x) :
    phaseDemand d η ≤ ∑ i, (1 - 2 * p i) ^ 2 := by
  refine (h.demand hd p hη hs).trans (sum_le_sum fun i _ => ?_)
  exact (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by ring)

end KrausFamily
