/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Control.InstrumentChoi

/-!
# Invariance of a quadratic test under channel refinement

A joint pure state of a system and a reference is a rectangular
matrix. Measuring a fixed line gives a squared trace pairing of that
matrix. Such tests, their finite sums and real multiples cannot
distinguish two Kraus representations of a channel. This remains
true when the first representation is a weighted mixture.
-/

open Matrix Finset IndependentNoise
open scoped Matrix.Norms.Frobenius

namespace KrausFamily

variable {A J : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype J]

local notation "M" => Matrix A A ℂ

/-- Linearity in the unnormalized Choi output. -/
theorem lineTest_sum (P : M) (p : J → ℝ) (Φ : J → M →ₗ[ℂ] M) :
    lineTest P (∑ j, (p j : ℂ) • Φ j) = ∑ j, p j * lineTest P (Φ j) := by
  have hc : choiState (∑ j, (p j : ℂ) • Φ j) =
      ∑ j, (p j : ℂ) • choiState (Φ j) := by
    ext ⟨x, u⟩ ⟨y, v⟩
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero : (Fintype.card A : ℂ) ≠ 0)
    rw [← map_single_apply_eq_choiState, LinearMap.sum_apply, Matrix.sum_apply,
      Matrix.sum_apply, Finset.mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [LinearMap.smul_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul,
      smul_eq_mul, mul_left_comm, map_single_apply_eq_choiState]
  simp only [lineTest, hc, Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Finset.sum_div, mul_div_assoc]

omit [DecidableEq A] in
theorem trace_sq_mixture {p : J → ℝ} {K : J → KrausFamily A A} {L : KrausFamily A A}
    (h : (∑ j, (p j : ℂ) • (K j).map) = L.map) (P : M) :
    ∑ j, p j * ∑ i, ‖(P * (K j).op i).trace‖ ^ 2 =
      ∑ i, ‖(P * L.op i).trace‖ ^ 2 := by
  classical
  by_cases hp : P = 0
  · simp [hp]
  have hm : ‖Pᴴ‖ ^ 2 ≠ 0 := by
    have : Pᴴ ≠ 0 := fun h => hp (by simpa using congrArg conjTranspose h)
    positivity
  have hh := lineTest_sum Pᴴ p (fun j => (K j).map)
  rw [h] at hh
  simp only [lineTest_map, lineWeight, hsPair, conjTranspose_conjTranspose, ← sum_div,
    ← mul_div_assoc] at hh
  exact ((div_left_inj₀ hm).mp ((div_left_inj₀ (by positivity)).mp hh)).symm

end KrausFamily

namespace Matrix

/-- A real linear combination of squared transition amplitudes.
This includes every Hermitian observable on the joint system and
reference by spectral decomposition. Only the displayed generators
are needed for the results here. -/
inductive BornTest {A I : Type} [Fintype A] [Fintype I] :
    (Matrix A I ℂ → ℝ) → Prop where
  | probe (P : Matrix I A ℂ) :
      BornTest (fun X : Matrix A I ℂ => ‖(P * X).trace‖ ^ 2)
  | scale (p : ℝ) {T : Matrix A I ℂ → ℝ} (h : BornTest T) :
      BornTest (fun X => p * T X)
  | sum {J : Type} [Fintype J] {T : J → Matrix A I ℂ → ℝ} (h : ∀ j, BornTest (T j)) :
      BornTest (fun X => ∑ j, T j X)

namespace BornTest

variable {A B I J : Type} [Fintype A] [Fintype B] [Fintype I] [Fintype J]
  {T : Matrix A I ℂ → ℝ}

theorem pre (h : BornTest T) (W : Matrix A B ℂ) :
    BornTest (fun X : Matrix B I ℂ => T (W * X)) := by
  induction h with
  | probe P => simpa only [Matrix.mul_assoc] using probe (P * W)
  | scale p _ ih => exact ih.scale p
  | sum _ ih => exact .sum ih

/-- Signed comparisons of two tests use a single Born test. -/
theorem sub {S : Matrix A I ℂ → ℝ} (ht : BornTest T) (hs : BornTest S) :
    BornTest (fun X => T X - S X) := by
  let F (i : Bool) (X : Matrix A I ℂ) := if i then T X else -1 * S X
  have h : ∀ i, BornTest (F i) := by
    intro i
    cases i
    · exact hs.scale (-1)
    exact ht
  simpa [F, Fintype.sum_bool, sub_eq_add_neg] using BornTest.sum h

theorem zero : BornTest (fun _ : Matrix A I ℂ => (0 : ℝ)) := by
  simpa using (probe (0 : Matrix I A ℂ))

theorem frobenius : BornTest (fun X : Matrix A I ℂ => ‖X‖ ^ 2) := by
  classical
  have he (X : Matrix A I ℂ) : ‖X‖ ^ 2 = ∑ a, ∑ i, ‖X a i‖ ^ 2 := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
    simp only [Real.rpow_two]
  simp_rw [he]
  apply BornTest.sum
  intro a
  apply BornTest.sum
  intro i
  simpa [trace_single_mul] using probe (Matrix.single i a (1 : ℂ))

theorem line (P : Matrix A A ℂ) : BornTest (lineWeight P) := by
  change BornTest (fun X => ‖(Pᴴ * X).trace‖ ^ 2 / ‖P‖ ^ 2)
  simp_rw [div_eq_inv_mul]
  exact (probe Pᴴ).scale _

/-- Changing how the environment is resolved does not affect the
test. The reference register has arbitrary finite dimension. -/
theorem mixture [Nonempty A] (hT : BornTest T)
    {p : J → ℝ} {K : J → KrausFamily A A} {L : KrausFamily A A}
    (h : (∑ j, (p j : ℂ) • (K j).map) = L.map) (X : Matrix A I ℂ) :
    ∑ j, p j * ∑ i, T ((K j).op i * X) = ∑ i, T (L.op i * X) := by
  induction hT with
  | probe P =>
    have he (M : Matrix A A ℂ) :
        (P * (M * X)).trace = (X * P * M).trace := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (P * M), Matrix.mul_assoc]
    simp only [he]
    exact KrausFamily.trace_sq_mixture h _
  | scale a ht ih =>
    simp only [← Finset.mul_sum]
    simp_rw [mul_left_comm (p _) a]
    rw [← Finset.mul_sum, ih]
  | @sum J' _ F ht ih =>
    conv_lhs =>
      arg 2
      ext j
      rw [sum_comm, Finset.mul_sum]
    rw [sum_comm, sum_comm (s := (univ : Finset L.Index))]
    exact sum_congr rfl fun j _ => ih j

end BornTest

end Matrix
