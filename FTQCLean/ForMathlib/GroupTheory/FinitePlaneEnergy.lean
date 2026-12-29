/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.GroupTheory.CayleyFamily
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fourier energy of translations in a finite group

For an additive plane acting by right translations on a finite group,
split a real function into its character components. The transform is
unnormalized. All sums of energies carry the same factor `p⁴`. This
is the finite Parseval calculation for the relative spectral gap.
-/

open Finset ZMod
open scoped ComplexConjugate

namespace CayleyFamily

noncomputable section

variable {G : Type*} [Group G] [Fintype G]

/-- Squared displacement under right translation. -/
def movement (w : G → ℝ) (x : G) := ∑ g, (w (g * x) - w g) ^ 2

theorem movement_nonneg (w : G → ℝ) (x : G) : 0 ≤ movement w x :=
  sum_nonneg fun _ _ => sq_nonneg _

@[simp] theorem movement_one (w : G → ℝ) : movement w 1 = 0 := by simp [movement]

theorem movement_inv (w : G → ℝ) (x : G) : movement w x⁻¹ = movement w x := by
  unfold movement
  rw [← Equiv.sum_comp (Equiv.mulRight x) (fun g => (w (g * x⁻¹) - w g) ^ 2)]
  simp only [Equiv.coe_mulRight,mul_inv_cancel_right,sub_sq_comm (w _) (w (_ * x))]

theorem movement_mul_le (w : G → ℝ) (x y : G) :
    movement w (x * y) ≤ 2 * movement w x + 2 * movement w y := by
  unfold movement
  rw [← sum_mul_right_eq (fun g => (w (g * y) - w g)^2) x,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun g _ => ?_
  rw [mul_assoc]
  nlinarith [sq_nonneg (w (g * (x*y)) - 2 * w (g*x) + w g)]

namespace Plane

variable {p : ℕ} [NeZero p]

/-- Fourier transform of one cyclic coordinate. -/
def coeff (f : ZMod p → ℂ) (a : ZMod p) := ∑ u, stdAddChar (a * u) * f u

theorem parseval (f : ZMod p → ℂ) :
    ∑ a, ‖coeff f a‖ ^ 2 = p * ∑ u, ‖f u‖ ^ 2 := by
  have h (a : ZMod p) :
      (↑(‖coeff f a‖ ^ 2) : ℂ) =
        ∑ u, ∑ v, stdAddChar (a * (u - v)) * (f u * conj (f v)) := by
    rw [Complex.sq_norm,← Complex.mul_conj,coeff,map_sum,sum_mul]
    refine sum_congr rfl fun u _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [map_mul (starRingEnd ℂ),← AddChar.map_neg_eq_conj,mul_sub,sub_eq_add_neg,
      AddChar.map_add_eq_mul]
    ring
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_sum]
  simp_rw [h]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  simp only [← sum_mul,AddChar.sum_mulShift _ (isPrimitive_stdAddChar p),sub_eq_zero,
    ZMod.card,Nat.cast_ite,Nat.cast_zero,ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true,
    Complex.mul_conj,Complex.sq_norm]

/-- Fourier coefficient at base point `g`. -/
def packet (τ : ZMod p → ZMod p → G) (w : G → ℝ) (a b : ZMod p) (g : G) :=
  ∑ u, ∑ v, stdAddChar (a * u + b * v) * (w (g * τ u v) : ℂ)

/-- Squared magnitude in a pair of frequencies, summed over every
starting point of the right translations. -/
def mass (τ : ZMod p → ZMod p → G) (w : G → ℝ) (a b : ZMod p) : ℝ :=
  ∑ g, ‖packet τ w a b g‖ ^ 2

theorem mass_nonneg (τ : ZMod p → ZMod p → G) (w : G → ℝ) (a b : ZMod p) :
    0 ≤ mass τ w a b := sum_nonneg fun _ _ => sq_nonneg _

theorem double_parseval (f : ZMod p → ZMod p → ℂ) :
    ∑ a, ∑ b, ‖∑ u, ∑ v, stdAddChar (a * u + b * v) * f u v‖ ^ 2 =
      (p : ℝ) ^ 2 * ∑ u, ∑ v, ‖f u v‖ ^ 2 := by
  have h (a b : ZMod p) :
      ∑ u, ∑ v, stdAddChar (a * u + b * v) * f u v =
        coeff (fun u => coeff (f u) b) a := by
    simp only [coeff,AddChar.map_add_eq_mul,mul_sum,mul_assoc]
  simp_rw [h]
  rw [sum_comm]
  simp_rw [parseval]
  rw [← mul_sum,sum_comm]
  simp_rw [parseval]
  rw [← mul_sum,← mul_assoc,sq]

theorem sum_mass (τ : ZMod p → ZMod p → G) (w : G → ℝ) :
    ∑ a, ∑ b, mass τ w a b = (p : ℝ)^4 * ∑ g, w g ^ 2 := by
  unfold mass packet
  conv_lhs =>
    arg 2
    ext
    rw [sum_comm]
  rw [sum_comm]
  simp_rw [double_parseval (fun u v => (w (_ * τ u v) : ℂ)),Complex.norm_real,
    Real.norm_eq_abs,sq_abs]
  rw [← mul_sum,sum_comm]
  conv_lhs =>
    rhs
    arg 2
    ext
    rw [sum_comm]
  simp_rw [sum_mul_right_eq (fun g => w g ^ 2)]
  simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  ring

end Plane

end

end CayleyFamily
