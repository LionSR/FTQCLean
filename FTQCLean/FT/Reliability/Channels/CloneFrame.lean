/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import QICLean.Analysis.TraceNorm.TraceNormContractivity

/-!
# A positive covariance from a second receiver

Consider a contraction U of a channel dilation V and a family C of Hermitian
observables on the second receiver. A commutator with Uᴴ U compresses to zero.
Its cross term with C is a covariance. We retain the part of the covariance
coming from a tracial summand of the extracted unital map. Matrix coefficients
in the resulting lower bound allow a reference of arbitrary dimension.
-/

open Matrix
open scoped ComplexOrder

namespace Reliability.CloneFrame

noncomputable section

variable {H A B T J L : Type*} [Fintype H] [Fintype B] [Fintype T]

/-- Commutator on the dilation space. No normalization of U is required. -/
def skew (U : Matrix B H ℂ) (C : Matrix H H ℂ) : Matrix H H ℂ :=
  C * (Uᴴ * U) - Uᴴ * U * C

theorem skew_star (U : Matrix B H ℂ) {C : Matrix H H ℂ} (h : C.IsHermitian) :
    (skew U C)ᴴ = -skew U C := by
  simp only [skew, conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose,
    h.eq, neg_sub]

/-- The extra observables give zero expectation for every input. -/
theorem vanishes {U : Matrix B H ℂ} {V : Matrix H A ℂ} {C : Matrix H H ℂ}
    {M : Matrix B B ℂ} (hc : C.IsHermitian) (hm : M.IsHermitian)
    (hu : U * C * V = M * (U * V)) :
    Vᴴ * skew U C * V = 0 := by
  calc
    _ = (U * C * V)ᴴ * (U * V) - (U * V)ᴴ * (U * C * V) := by
      simp only [skew, Matrix.mul_sub, Matrix.sub_mul, conjTranspose_mul, hc.eq, Matrix.mul_assoc]
    _ = 0 := by rw [hu, conjTranspose_mul, hm.eq, Matrix.mul_assoc, sub_self]

/-- Covariance before taking a sum over observables. The second moment
is written in reversed order on the left of the contraction. -/
theorem covariance {U : Matrix B H ℂ} {V : Matrix H A ℂ} {C D : Matrix H H ℂ}
    {M N Q : Matrix B B ℂ} (hc : C.IsHermitian) (hd : D.IsHermitian)
    (hm : U * C * V = M * (U * V)) (hn : U * D * V = N * (U * V))
    (hq : U * D * C * V = Qᴴ * (U * V)) :
    Vᴴ * C * skew U D * V = (U * V)ᴴ * (Q - Mᴴ * N) * (U * V) := by
  calc
    _ = (U * D * C * V)ᴴ * (U * V) - (U * C * V)ᴴ * (U * D * V) := by
      simp only [skew, Matrix.mul_sub, Matrix.sub_mul, conjTranspose_mul, hc.eq, hd.eq,
        Matrix.mul_assoc]
    _ = _ := by
      rw [hm, hn, hq]
      simp only [Matrix.mul_sub, Matrix.sub_mul, conjTranspose_mul, conjTranspose_conjTranspose,
        Matrix.mul_assoc]

variable [DecidableEq B]

private theorem residual (K F G : Matrix T B ℂ) (hk : Kᴴ * K = 1) :
    (F - K * (Kᴴ * F))ᴴ * (G - K * (Kᴴ * G)) = Fᴴ * G - (Kᴴ * F)ᴴ * (Kᴴ * G) := by
  have he : Kᴴ * (G - K * (Kᴴ * G)) = 0 := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc Kᴴ K, hk, Matrix.one_mul, sub_self]
  rw [conjTranspose_sub, Matrix.sub_mul, conjTranspose_mul, Matrix.mul_assoc, he,
    Matrix.mul_zero, sub_zero, Matrix.mul_sub, conjTranspose_mul, conjTranspose_conjTranspose,
    Matrix.mul_assoc]

private theorem mixture (p : ℝ) (K F G : Matrix T B ℂ) (hk : Kᴴ * K = 1)
    (D : Matrix B B ℂ) :
    ((p : ℂ) • D + ((1 - p : ℝ) : ℂ) • (Fᴴ * G)) -
        (((1 - p : ℝ) : ℂ) • (Kᴴ * F))ᴴ * (((1 - p : ℝ) : ℂ) • (Kᴴ * G)) =
      (p : ℂ) • D + ((1 - p : ℝ) : ℂ) •
        ((F - K * (Kᴴ * F))ᴴ * (G - K * (Kᴴ * G))) +
       ((p * (1 - p) : ℝ) : ℂ) • ((Kᴴ * F)ᴴ * (Kᴴ * G)) := by
  rw [residual K F G hk, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_sub]
  have h : ((p * (1 - p) : ℝ) : ℂ) = ((1 - p : ℝ) : ℂ) -
      ((1 - p : ℝ) : ℂ) * ((1 - p : ℝ) : ℂ) := by push_cast; ring
  rw [h, sub_smul]
  abel

variable [Fintype A] [Fintype J] [DecidableEq J]

/-- The tracial part of the second moment in an orthonormal basis. -/
def unitGram (i j : J) : Matrix B B ℂ := if i = j then 1 else 0

/-- An arbitrary test of a block matrix by a column of matrix coefficients. -/
def test (P : J → J → Matrix A A ℂ) (X : J → Matrix A L ℂ) :=
  ∑ i, ∑ j, (X i)ᴴ * P i j * X j

omit [DecidableEq J] [DecidableEq B] in
private theorem gram (p : ℝ) (hp : 0 ≤ p) (S : Matrix B A ℂ)
    (X : J → Matrix A L ℂ) (F : J → Matrix T B ℂ) :
    (test (fun i j ↦ Sᴴ * ((p : ℂ) • ((F i)ᴴ * F j)) * S) X).PosSemidef := by
  have h := (posSemidef_conjTranspose_mul_self (∑ i, F i * S * X i)).smul
    (show 0 ≤ (p : ℂ) from Complex.nonneg_iff.mpr ⟨hp, rfl⟩)
  have he : test (fun i j ↦ Sᴴ * ((p : ℂ) • ((F i)ᴴ * F j)) * S) X =
      (p : ℂ) • ((∑ i, F i * S * X i)ᴴ * ∑ i, F i * S * X i) := by
    rw [test, conjTranspose_sum, Matrix.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [conjTranspose_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  rw [he]
  exact h

/-- Uniform block lower bound with arbitrary matrix coefficients. Here K
is a Stinespring isometry for the remaining unital map, and F i is the
image of the i-th basis observable applied to K. -/
theorem lower {U : Matrix B H ℂ} {V : Matrix H A ℂ} {C : J → Matrix H H ℂ}
    {K : Matrix T B ℂ} {F : J → Matrix T B ℂ} {p : ℝ}
    (hc : ∀ i, (C i).IsHermitian) (hk : Kᴴ * K = 1) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hm : ∀ i, U * C i * V = (((1 - p : ℝ) : ℂ) • (Kᴴ * F i)) * (U * V))
    (hq : ∀ i j, U * C j * C i * V =
      ((p : ℂ) • unitGram i j + ((1 - p : ℝ) : ℂ) • ((F i)ᴴ * F j))ᴴ * (U * V))
    (X : J → Matrix A L ℂ) :
    (test (fun i j ↦ Vᴴ * C i * skew U (C j) * V) X -
      (p : ℂ) • ∑ i, (U * V * X i)ᴴ * (U * V * X i)).PosSemidef := by
  have h := (gram (1 - p) (sub_nonneg.mpr hp') (U * V) X
    (fun i ↦ F i - K * (Kᴴ * F i))).add
    (gram (p * (1 - p)) (mul_nonneg hp (sub_nonneg.mpr hp')) (U * V) X (fun i ↦ Kᴴ * F i))
  have he (i j : J) := covariance (hc i) (hc j) (hm i) (hm j) (hq i j)
  simp only [test, he, mixture p K _ _ hk, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  have hi : (∑ i, ∑ j, (X i)ᴴ * ((U * V)ᴴ * ((p : ℂ) • unitGram i j) * (U * V)) * X j) =
      (p : ℂ) • ∑ i, (U * V * X i)ᴴ * (U * V * X i) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · rw [unitGram, ite_eq_left rfl]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, conjTranspose_mul,
        Matrix.mul_assoc]
    · intro j _ hji
      simp [unitGram, Ne.symm hji]
    · simp
  rw [hi, add_assoc, add_sub_cancel_left]
  exact h

/-- The scalar identity in the qubit score equation. -/
theorem pauli (a b c : ℝ) (h : a + b + c = 1) :
    (1 + a ^ 2 + b ^ 2 + c ^ 2) * (a - b * c) + 2 * (b - c * a) * (c - a * b) =
      2 * (a + b * c) ^ 2 := by
  rw [show c = 1 - a - b by linarith]
  ring

end

end Reliability.CloneFrame
