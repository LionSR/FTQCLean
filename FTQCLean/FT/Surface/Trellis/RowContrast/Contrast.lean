/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.RowContrast.Exchange

/-!
# Contraction under independent refresh of a readout stream

The single-stream coefficient is exactly the variation distance
of a Bernoulli string from its complement. An antisymmetric test
therefore loses at least this factor under refresh, even with all
other faults fixed. Product noise makes refresh stationary.
-/

open Finset

namespace SurfaceComputation.ToggleLaw

variable {I J : Type} [DecidableEq I] [DecidableEq J] [Fintype J]
    (e : J ↪ I) (p : ℝ) (f : Finset I → ℝ)

noncomputable def weight (p : ℝ) (R : Finset J) := faultWeight (fun _ => p) R

def complement (J : Type) [Fintype J] [DecidableEq J] : Finset J ≃ Finset J where
  toFun R := Rᶜ
  invFun R := Rᶜ
  left_inv := compl_compl
  right_inv := compl_compl

noncomputable def contrast (p : ℝ) (J : Type) [Fintype J] [DecidableEq J] :=
  (∑ R : Finset J, |weight p R - weight p Rᶜ|) / 2

noncomputable def refresh (S : Finset I) :=
  ∑ R : Finset J, weight p R * f (replace e S R)

def OddOn (A : Finset I) (g : Finset I → ℝ) := ∀ S, g (change A S) = - g S

theorem preserved {B : Finset I} (h : Disjoint (region e) B) (a : OddOn B f) :
    OddOn B (refresh e p f) := by
  intro S
  unfold refresh
  simp only [commutes _ _ _ h, a _, mul_neg, sum_neg_distrib]

theorem contracted (S : Finset I) (a : OddOn (region e) f) {b : ℝ}
    (h : ∀ s, |f s| ≤ b) : |refresh e p f S| ≤ contrast p J * b := by
  have eq : 2 * refresh e p f S =
      ∑ R : Finset J, (weight p R - weight p Rᶜ) * f (replace e S R) := by
    rw [two_mul]
    unfold refresh
    conv_lhs => rhs; rw [← (complement J).sum_comp]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun R _ => ?_
    change _ + weight p Rᶜ * f (replace e S Rᶜ) = _
    rw [opposite, a _, mul_neg, sub_mul, sub_eq_add_neg]
  rw [contrast, div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm,
    ← abs_of_pos (by norm_num : (0 : ℝ) < 2), ← abs_mul, eq, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun R _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h _) (abs_nonneg _)

variable [Fintype I]

theorem stationary :
    ∑ S, weight p S * refresh e p f S = ∑ S, weight p S * f S := by
  let g : Finset I × Finset J → ℝ := fun v => weight p v.1 * weight p v.2 * f v.1
  calc
    _ = ∑ z, g (swap e z) := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun S _ => ?_
      rw [refresh, mul_sum]
      refine sum_congr rfl fun R _ => ?_
      change _ = faultWeight (fun _ => p) (replace e S R) *
        faultWeight (fun _ => p) (restrict e S) * f (replace e S R)
      rw [preserve, mul_assoc]
      rfl
    _ = ∑ z, g z := (swap e).sum_comp g
    _ = _ := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun S _ => ?_
      simp only [g, weight, ← sum_mul, ← mul_sum, sum_faultWeight, mul_one]

end SurfaceComputation.ToggleLaw
