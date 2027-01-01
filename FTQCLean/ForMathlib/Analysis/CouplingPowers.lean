/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Analysis.CouplingCircle

/-!
# Product couplings on the unit circle

Rotate a function on strings one coordinate at a time. Each rotation
preserves the weighted squared norm. In particular the matrix
coefficient of the product kernel for two unit vectors is bounded by
one, uniformly in the length of the strings.
-/

open Finset
open scoped ComplexConjugate

namespace ProductCoupling

noncomputable section

variable {A : Type*} [Fintype A] {μ : A → ℝ} {z : ℂ} {n : ℕ}

omit [Fintype A] in
theorem weight_cons (μ : A → ℝ) (a : A) (x : Fin n → A) :
    DiscreteEntropy.iid μ (Fin.cons a x) = μ a * DiscreteEntropy.iid μ x := by
  simp [DiscreteEntropy.iid,Fin.prod_univ_succ]

/-- Apply the same rotation independently on every coordinate. -/
def turn (μ : A → ℝ) (z : ℂ) : (n : ℕ) → ((Fin n → A) → ℂ) → (Fin n → A) → ℂ
  | 0, f, x => f x
  | n + 1, f, x => rotate μ z (fun a => turn μ z n (fun y => f (Fin.cons a y)) (Fin.tail x)) (x 0)

theorem turn_cons (f : (Fin (n + 1) → A) → ℂ) (a : A) (x : Fin n → A) :
    turn μ z (n + 1) f (Fin.cons a x) =
      rotate μ z (fun b => turn μ z n (fun y => f (Fin.cons b y)) x) a := by
  simp [turn]

theorem turn_energy (ht : ∑ a, μ a = 1) (hz : ‖z‖ = 1) (f : (Fin n → A) → ℂ) :
    ∑ x, DiscreteEntropy.iid μ x * ‖turn μ z n f x‖^2 = ∑ x, DiscreteEntropy.iid μ x * ‖f x‖^2 := by
  induction n with
  | zero => simp [turn]
  | succ n ih =>
    rw [Fin.sum_univ_fun_cons, Fin.sum_univ_fun_cons (fun x => DiscreteEntropy.iid μ x * ‖f x‖^2)]
    simp_rw [weight_cons,turn_cons]
    rw [sum_comm]
    simp_rw [show ∀ (a b c : ℝ), a*b*c = b*(a*c) from fun _ _ _ => by ring,← mul_sum,
      rotate_energy ht hz]
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    simp_rw [mul_left_comm _ (μ a),← mul_sum]
    rw [ih]

variable (J : Joint μ)

/-- Product of the original nonnegative joint masses. -/
def paired {n : ℕ} (x y : Fin n → A) := ∏ i, J.mass (x i) (y i)

theorem paired_nonneg (x y : Fin n → A) : 0 ≤ paired J x y :=
  prod_nonneg fun _ _ => J.nonneg _ _

theorem paired_left (x : Fin n → A) : ∑ y, paired J x y = DiscreteEntropy.iid μ x := by
  unfold paired DiscreteEntropy.iid
  rw [← Fintype.prod_sum (fun i b => J.mass (x i) b)]
  simp_rw [J.left]

theorem paired_right (y : Fin n → A) : ∑ x, paired J x y = DiscreteEntropy.iid μ y := by
  unfold paired DiscreteEntropy.iid
  rw [← Fintype.prod_sum (fun i a => J.mass a (y i))]
  simp_rw [J.right]

theorem paired_cons (a b : A) (x y : Fin n → A) :
    paired J (Fin.cons a x) (Fin.cons b y) = J.mass a b * paired J x y := by
  simp [paired,Fin.prod_univ_succ]

theorem jointWeight_cons (a b : A) (x y : Fin n → A) :
    jointWeight J z (Fin.cons a x) (Fin.cons b y) =
      kernel J z a b * jointWeight J z x y := by
  simp [jointWeight,Fin.prod_univ_succ]

theorem transfer_all (z : ℂ) (f : (Fin n → A) → ℂ) (y : Fin n → A) :
    ∑ x, jointWeight J z x y * f x =
      ∑ x, (paired J x y : ℂ) * turn μ z n f x := by
  induction n with
  | zero => simp [jointWeight,paired,turn]
  | succ n ih =>
    rw [← Fin.cons_self_tail y]
    generalize y 0 = b
    generalize Fin.tail y = y'
    rw [Fin.sum_univ_fun_cons, Fin.sum_univ_fun_cons
      (fun x => (paired J x (Fin.cons b y') : ℂ) * turn μ z (n + 1) f x)]
    simp_rw [jointWeight_cons,paired_cons,turn_cons,Complex.ofReal_mul,mul_assoc,← mul_sum,ih]
    simp_rw [mul_sum]
    rw [sum_comm, sum_comm (f := fun a x => (J.mass a b : ℂ) * _)]
    refine sum_congr rfl fun x _ => ?_
    simp_rw [mul_left_comm _ (paired J x y' : ℂ),← mul_sum,transfer J]

/-- The complex contraction, in a form matched to a Gram matrix entry. -/
theorem quadratic_bound (hz : ‖z‖ = 1) (f : (Fin n → A) → ℂ) :
    ‖∑ x, ∑ y, jointWeight J z x y * (f x * conj (f y))‖ ≤
      ∑ x, DiscreteEntropy.iid μ x * ‖f x‖^2 := by
  rw [sum_comm]
  simp_rw [← mul_assoc, ← sum_mul, transfer_all J, sum_mul]
  have hpoint (x y : Fin n → A) :
      ‖(paired J x y : ℂ) * turn μ z n f x * conj (f y)‖ ≤
        paired J x y * (‖turn μ z n f x‖^2 + ‖f y‖^2) / 2 := by
    rw [norm_mul,norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (paired_nonneg J _ _)]
    linarith only [mul_nonneg (paired_nonneg J x y) (sq_nonneg (‖turn μ z n f x‖ - ‖f y‖))]
  have h₁ : ∑ y, ∑ x, paired J x y * ‖turn μ z n f x‖^2 = ∑ x,
      DiscreteEntropy.iid μ x * ‖f x‖^2 := by
    rw [sum_comm]
    simp_rw [← sum_mul,paired_left,turn_energy J.total hz]
  have h₂ : ∑ y, ∑ x, paired J x y * ‖f y‖^2 = ∑ y, DiscreteEntropy.iid μ y * ‖f y‖^2 := by
    simp_rw [← sum_mul,paired_right]
  refine le_trans (norm_sum_le _ _) (le_trans (sum_le_sum fun y _ =>
    (norm_sum_le _ _).trans (sum_le_sum fun x _ => hpoint x y)) ?_)
  simp_rw [← sum_div,mul_add,sum_add_distrib,h₁,h₂]
  linarith

/-- Matrix of inner products of vectors with coordinates indexed by `I`. -/
def gram {I R : Type*} [Fintype I] (v : R → I → ℂ) (x y : R) :=
  ∑ i, v x i * conj (v y i)

/-- Interpolate the expected Gram entry using the product coupling. -/
def interpolant {I : Type*} [Fintype I] (v : (Fin n → A) → I → ℂ) : Polynomial ℂ :=
  ∑ x, ∑ y, (∏ i, ((1 - Polynomial.X) * Polynomial.C (μ (x i) : ℂ) *
    Polynomial.C (μ (y i) : ℂ) + Polynomial.X * Polynomial.C (J.mass (x i) (y i) : ℂ))) *
      Polynomial.C (gram v x y)

variable {I : Type*} [Fintype I] (v : (Fin n → A) → I → ℂ)

theorem eval_interpolant (z : ℂ) : (interpolant J v).eval z =
    ∑ x, ∑ y, jointWeight J z x y * gram v x y := by
  simp only [interpolant,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_prod,
    Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_one,Polynomial.eval_X,
    Polynomial.eval_C,jointWeight,kernel]

/-- Uniform control on the unit circle, with no dimension or length factor. -/
theorem circle (hz : ‖z‖ = 1) :
    ‖(interpolant J v).eval z‖ ≤ ∑ x, DiscreteEntropy.iid μ x * ∑ i, ‖v x i‖^2 := by
  rw [eval_interpolant]
  simp_rw [gram,mul_sum]
  conv_lhs =>
    arg 1
    arg 2
    ext x
    rw [sum_comm]
  rw [sum_comm,sum_comm (f := fun x i => DiscreteEntropy.iid μ x * ‖v x i‖^2)]
  exact (norm_sum_le _ _).trans (sum_le_sum fun i _ => quadratic_bound J hz (fun x => v x i))

theorem origin : (interpolant J v).eval 0 =
    (↑(∑ i, ‖∑ x, (DiscreteEntropy.iid μ x : ℂ) * v x i‖^2) : ℂ) := by
  have he (x y : Fin n → A) : jointWeight J 0 x y = (DiscreteEntropy.iid μ x : ℂ) *
      DiscreteEntropy.iid μ y := by
    simp [jointWeight,DiscreteEntropy.iid,kernel,prod_mul_distrib]
  rw [eval_interpolant,Complex.ofReal_sum]
  simp_rw [Complex.sq_norm,Complex.normSq_eq_conj_mul_self,map_sum,map_mul,Complex.conj_ofReal,
    sum_mul,mul_sum,he,gram,mul_sum]
  conv_lhs =>
    arg 2
    ext x
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by ring

end

end ProductCoupling
