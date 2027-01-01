/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.KrausSupport

/-!
# Entanglement fidelity from the two output spectra

The environment output on the identity is the Gram matrix of the
Kraus operators up to transposition. Its largest eigenvalue bounds
the squared trace pairings of a decoder operator with this family.
The output support bounds the total squared size of the relevant
parts of all decoder operators.
-/

open Finset Matrix KrausFamily
open scoped MatrixOrder ComplexOrder

namespace Capacity

variable {k m : Type} [Fintype k] [Fintype m] [DecidableEq k]
  {K : KrausFamily k m} {e : ℝ}

/-- Bessel inequality for a rectangular Kraus family, with its actual
upper Gram bound. Orthogonality is unnecessary. -/
theorem sum_trace_le_of_environment [DecidableEq K.Index]
    (he : 0 < e) (hE : K.complementary 1 ≤ e • (1 : Matrix K.Index K.Index ℂ))
    (A : Matrix k m ℂ) :
    ∑ i, Complex.normSq (A * K.op i).trace ≤ e * (Aᴴ * A).trace.re := by
  let c (i) := (A * K.op i).trace
  let a := ∑ i, Complex.normSq (c i)
  let Y := ∑ i, star (c i) • K.op i
  have hc : star c ⬝ᵥ c = (a : ℂ) := by
    simp only [a, dotProduct, Pi.star_apply, Complex.star_def, Complex.ofReal_sum,
      Complex.normSq_eq_conj_mul_self]
  have hY : (Yᴴ * Y).trace = star c ⬝ᵥ K.complementary 1 *ᵥ c := by
    simp only [Y, conjTranspose_sum, conjTranspose_smul, star_star, Matrix.sum_mul,
      Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, trace_sum, trace_smul, smul_eq_mul,
      dotProduct, mulVec, Pi.star_apply, Finset.mul_sum, complementary_apply_eq_trace_mul,
      Matrix.mul_one]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have hle : (Yᴴ * Y).trace.re ≤ e * a := by
    have hpos := (nonneg_iff_posSemidef.mp (sub_nonneg.mpr hE)).dotProduct_mulVec_nonneg c
    rw [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul,
      hc, ← hY, ← Complex.coe_smul, smul_eq_mul] at hpos
    simpa only [Complex.re_ofReal_mul, Complex.ofReal_re] using
      (Complex.le_def.mp (sub_nonneg.mp hpos)).1
  have ha : (A * Y).trace = (a : ℂ) := by
    simp only [Y, Matrix.mul_sum, Matrix.mul_smul, trace_sum, trace_smul, smul_eq_mul,
      Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self, Complex.star_def, c, a]
  have ha' : (Yᴴ * Aᴴ).trace = (a : ℂ) := by
    rw [← conjTranspose_mul, trace_conjTranspose, ha, Complex.star_def, Complex.conj_ofReal]
  let R := (e : ℂ) • Aᴴ - Y
  have hpos := (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self R).trace_nonneg).1
  have hr : Rᴴ = (e : ℂ) • A - Yᴴ := by simp [R]
  rw [hr, Matrix.sub_mul, Matrix.smul_mul, trace_sub, trace_smul, smul_eq_mul,
    show R = (e : ℂ) • Aᴴ - Y from rfl, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul,
    Matrix.mul_smul, trace_sub, trace_sub, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul,
    ha, ha', trace_mul_comm A Aᴴ] at hpos
  simp only [Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re] at hpos
  change a ≤ _
  apply le_of_mul_le_mul_left _ he
  linarith only [hpos, hle]

/-- The upper bound holds for any trace-preserving decoder and any
matrix fixing the output of the identity. A support projection gives
its rank in the numerator. -/
theorem entFidelity_le_of_environment [DecidableEq K.Index] [DecidableEq m]
    (he : 0 < e) (hE : K.complementary 1 ≤ e • (1 : Matrix K.Index K.Index ℂ))
    {P : Matrix m m ℂ} (hP : P * K.map 1 = K.map 1) {D : KrausFamily m k} (hd : D.IsTP) :
    entFidelity (D.map ∘ₗ K.map) ≤ e * (Pᴴ * P).trace.re / (Fintype.card k : ℝ) ^ 2 := by
  rw [entFidelity_comp]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have h (i) := sum_trace_le_of_environment he hE (D.op i * P)
  simp only [Matrix.mul_assoc, K.support_mul_op hP] at h
  refine (sum_le_sum fun i _ => h i).trans_eq ?_
  rw [← mul_sum, ← Complex.re_sum, ← trace_sum]
  have hsum : (∑ i, (D.op i * P)ᴴ * (D.op i * P)) = Pᴴ * D.effect * P := by
    simp only [effect, Matrix.sum_mul, Matrix.mul_sum, conjTranspose_mul, Matrix.mul_assoc]
  rw [hsum, isTP_iff_effect_eq_one.mp hd, Matrix.mul_one]

end Capacity
