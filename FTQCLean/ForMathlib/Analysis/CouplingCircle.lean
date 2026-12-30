/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Algebra.PiFinConsSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Linarith

/-!
# Interpolating a finite coupling with independence

For a joint law `J` with both marginals `μ`, form
`μ ⊗ μ + z (J - μ ⊗ μ)`. Even at complex arguments on the unit
circle this kernel defines an ℒ² contraction. The proof rotates the
mean-zero part of one function and then uses the original coupling.
-/

open Finset
open scoped ComplexConjugate

namespace ProductCoupling

variable {A : Type*} [Fintype A] {μ : A → ℝ} {z : ℂ}

/-- A joint law having the specified marginal on each side. -/
structure Joint (μ : A → ℝ) where
  mass : A → A → ℝ
  nonneg : ∀ a b, 0 ≤ mass a b
  left : ∀ a, ∑ b, mass a b = μ a
  right : ∀ b, ∑ a, mass a b = μ b
  total : ∑ a, μ a = 1

noncomputable section

variable (J : Joint μ)

/-- Complex interpolation between independence at `0` and the coupling at `1`. -/
def kernel (z : ℂ) (a b : A) : ℂ :=
  (1 - z) * μ a * μ b + z * J.mass a b

/-- Product weight of a string of length `n`. -/
def weight (μ : A → ℝ) {n : ℕ} (x : Fin n → A) := ∏ i, μ (x i)

/-- Tensor power of the complex kernel. -/
def jointWeight (z : ℂ) {n : ℕ} (x y : Fin n → A) := ∏ i, kernel J z (x i) (y i)

theorem Joint.marginal_nonneg (J : Joint μ) (a : A) : 0 ≤ μ a := by
  rw [← J.left a]
  exact sum_nonneg fun b _ => J.nonneg a b

def mean (μ : A → ℝ) (f : A → ℂ) := ∑ a, (μ a : ℂ) * f a

def rotate (μ : A → ℝ) (z : ℂ) (f : A → ℂ) (a : A) :=
  mean μ f + z * (f a - mean μ f)

theorem mass_complex (ht : ∑ a, μ a = 1) : ∑ a, (μ a : ℂ) = 1 := by
  exact_mod_cast ht

private theorem energy_add {f : A → ℂ} (ht : ∑ a, μ a = 1)
    (hf : mean μ f = 0) (m : ℂ) :
    ∑ a, μ a * ‖m + f a‖^2 = ‖m‖^2 + ∑ a, μ a * ‖f a‖^2 := by
  have hh : ∑ a, μ a * (f a * conj m).re = 0 := by
    have he : (∑ a, (μ a : ℂ) * (f a * conj m)) = 0 := by
      simp_rw [← mul_assoc]
      rw [← sum_mul,show ∑ a, (μ a : ℂ) * f a = 0 from hf,zero_mul]
    simpa [Complex.mul_re] using congrArg Complex.re he
  simp_rw [add_comm m,← Complex.normSq_eq_norm_sq,Complex.normSq_add,mul_add]
  rw [sum_add_distrib,sum_add_distrib,← sum_mul,ht,one_mul]
  simp_rw [mul_left_comm (μ _) (2 : ℝ)]
  rw [← mul_sum,hh]
  ring

theorem rotate_energy (ht : ∑ a, μ a = 1) (hz : ‖z‖ = 1) (f : A → ℂ) :
    ∑ a, μ a * ‖rotate μ z f a‖^2 = ∑ a, μ a * ‖f a‖^2 := by
  let g (a : A) := f a - mean μ f
  have hg : mean μ g = 0 := by
    simp only [g,mean,mul_sub,sum_sub_distrib,← sum_mul,mass_complex ht,one_mul,sub_self]
  have hz' : mean μ (fun a => z * g a) = 0 := by
    unfold mean at *
    simp_rw [mul_left_comm (μ _ : ℂ) z]
    rw [← mul_sum,hg,mul_zero]
  have he := energy_add ht hz' (mean μ f)
  simp only [norm_mul,hz,one_mul] at he
  refine he.trans ((energy_add ht hg (mean μ f)).symm.trans ?_)
  simp [g]

/-- Move the complex interpolation onto the first test function. -/
theorem transfer (z : ℂ) (f : A → ℂ) (b : A) :
    ∑ a, kernel J z a b * f a = ∑ a, (J.mass a b : ℂ) * rotate μ z f a := by
  have h : ∑ a, (J.mass a b : ℂ) = μ b := by exact_mod_cast J.right b
  have h₁ (a : A) : kernel J z a b * f a =
      (1-z) * μ b * ((μ a : ℂ) * f a) + z * ((J.mass a b : ℂ) * f a) := by
    unfold kernel
    ring
  have h₂ (a : A) : (J.mass a b : ℂ) * rotate μ z f a =
      (1-z) * mean μ f * J.mass a b + z * ((J.mass a b : ℂ) * f a) := by
    unfold rotate
    ring
  simp_rw [h₁,h₂,sum_add_distrib,← mul_sum,h]
  unfold mean
  ring

end

end ProductCoupling
