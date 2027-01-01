/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.Location.KrausRecordTraceNorm
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Tactic.Module

/-!
# Sharp signed norm for a positive no-jump wait

The main Kraus factor is the positive square root of the surviving
effect, and the remaining Kraus operators are separately recorded jumps.
In this model the signed deviation costs linear jump probability rather
than its square root. A coherent rotation in the no-jump record is not
covered by this hypothesis.
-/

open Matrix Finset
open scoped BigOperators Matrix ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator

namespace FTQCLean.FlaggedWaitDeviation

variable {O : Type} [Fintype O] {n : ℕ}

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

private theorem norm_sub (U V : Mat n) :
    traceNorm (U - V) ≤ traceNorm U + traceNorm V := by
  have he : traceNorm (-V) = traceNorm V := by
    rw [← neg_one_smul ℂ V, traceNorm_smul]
    simp
  simpa only [← sub_eq_add_neg, he] using traceNorm_add_le U (-V)

private theorem norm_of_positive (X : Mat n) (hX : X.PosSemidef) :
    traceNorm X = X.trace.re := by
  rw [traceNorm_eq_re_trace_abs, CFC.abs_of_nonneg _ (nonneg_iff_posSemidef.mpr hX)]

private theorem sandwich_trace (A X : Mat n) :
    (A * X * Aᴴ).trace.re = ((Aᴴ * A) * X).trace.re := by
  rw [Matrix.trace_mul_comm (A * X) Aᴴ, ← Matrix.mul_assoc]

private theorem effect_trace_mono (X A B : Mat n) (hX : X.PosSemidef) (hAB : A ≤ B) :
    (A * X).trace.re ≤ (B * X).trace.re := by
  have hp := nonneg_iff_posSemidef.mp (sub_nonneg.mpr hAB)
  have ht := hp.re_trace_mul_nonneg hX
  rw [Matrix.sub_mul, trace_sub, Complex.sub_re, sub_nonneg] at ht
  exact ht

private theorem square_bound (K : Mat n) {s : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1)
    (hlo : s • (1 : Mat n) ≤ K) (hhi : K ≤ 1) :
    (K - s • (1 : Mat n)) * (K - s • (1 : Mat n)) ≤
      (1 - s * s) • (K * K - (s * s) • (1 : Mat n)) := by
  let r : ℝ := 1 - s * s
  have hr : 0 ≤ r := by dsimp [r]; nlinarith
  let V : Mat n := (s * r + s) • (1 : Mat n) - (s * s) • K
  have hv : 0 ≤ V := by
    have hc : 0 ≤ s * r + s - s * s := by nlinarith [mul_nonneg hs₀ hr]
    have hn : 0 ≤ (s * s) • ((1 : Mat n) - K) := smul_nonneg (mul_nonneg hs₀ hs₀)
      (sub_nonneg.mpr hhi)
    have he : V = (s * r + s - s * s) • (1 : Mat n) + (s * s) • ((1 : Mat n) - K) := by
      unfold V
      module
    rw [he]
    exact add_nonneg (smul_nonneg hc zero_le_one) hn
  have hC : Commute (K - s • (1 : Mat n)) V := by
    have h₁ : Commute K V := ((Commute.one_right K).smul_right (s * r + s)).sub_right
      ((Commute.refl K).smul_right (s * s))
    exact h₁.sub_left ((Commute.one_left V).smul_left s)
  apply sub_nonneg.mp
  have hp := Commute.mul_nonneg (sub_nonneg.mpr hlo) hv hC
  convert hp using 1
  unfold V r
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, smul_sub, smul_smul]
  module

private theorem sum_jump_trace (L : O → Mat n) (X : Mat n) (hX : X.PosSemidef) :
    ∑ o, traceNorm (L o * X * (L o)ᴴ) =
      (((∑ o, (L o)ᴴ * L o) * X).trace).re := by
  have he (o : O) : traceNorm (L o * X * (L o)ᴴ) = (((L o)ᴴ * L o) * X).trace.re :=
    (norm_of_positive _ (hX.mul_mul_conjTranspose_same _)).trans (sandwich_trace _ _)
  simp_rw [he]
  rw [← Complex.re_sum, Matrix.sum_mul, trace_sum]

/-- At one fixed physical record, the positive no-jump factor and all
separately recorded jumps obey the sharp linear bound on positive input. -/
theorem wait_posSemidef_bound (K : Mat n) (L : O → Mat n)
    (hK : K.IsHermitian) {s : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1)
    (hlo : s • (1 : Mat n) ≤ K) (hhi : K ≤ 1)
    (hL : ∑ o, (L o)ᴴ * L o = 1 - K * K)
    (X : Mat n) (hX : X.PosSemidef) :
    traceNorm (X - K * X * K) + (∑ o, traceNorm (L o * X * (L o)ᴴ)) ≤
      2 * (1 - s * s) * X.trace.re := by
  let p : ℝ := 1 - s * s
  have hp₀ : 0 ≤ p := by dsimp [p]; nlinarith
  by_cases hp : p = 0
  · have hs : s = 1 := by
      change 1 - s * s = 0 at hp
      nlinarith
    have hKe : K = 1 := le_antisymm hhi (by simpa [hs] using hlo)
    rw [sum_jump_trace L X hX, hL, hKe, Matrix.one_mul, Matrix.mul_one, sub_self]
    simp [hs, traceNorm_zero]
  let A : Mat n := 1 - s • K
  let B : Mat n := K - s • (1 : Mat n)
  have hA : Aᴴ = A := by simp [A, hK.eq]
  have hB : Bᴴ = B := by simp [B, hK.eq]
  have he : A * X * Aᴴ - B * X * Bᴴ = p • (X - K * X * K) := by
    rw [hA, hB]
    unfold A B p
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, smul_sub, smul_smul]
    module
  have ht := norm_sub (A * X * Aᴴ) (B * X * Bᴴ)
  have he' : traceNorm (p • (X - K * X * K)) = p * traceNorm (X - K * X * K) := by
    change traceNorm ((p : ℂ) • _) = _
    rw [traceNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp₀]
  rw [he, he', norm_of_positive _ (hX.mul_mul_conjTranspose_same _),
    norm_of_positive _ (hX.mul_mul_conjTranspose_same _)] at ht
  have htrace := congrArg (fun M : Mat n => M.trace.re) he
  simp only [trace_sub, Complex.sub_re, trace_smul, Complex.smul_re] at htrace
  have htrK : (K * X * K).trace.re = ((K * K) * X).trace.re := by
    simpa only [hK.eq] using sandwich_trace K X
  have htrB : (B * X * Bᴴ).trace.re = ((B * B) * X).trace.re := by
    simpa only [hB] using sandwich_trace B X
  have hsum : (∑ o, traceNorm (L o * X * (L o)ᴴ)) =
      X.trace.re - (K * X * K).trace.re := by
    rw [sum_jump_trace L X hX, hL, Matrix.sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re, htrK]
  have hb := effect_trace_mono X (B * B) (p • (K * K - (s * s) • (1 : Mat n))) hX
    (square_bound K hs₀ hs₁ hlo hhi)
  rw [← htrB] at hb
  simp only [Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, trace_smul, trace_sub,
    Complex.smul_re, Complex.sub_re, smul_eq_mul, ← htrK] at hb
  change _ = p * (X.trace.re - (K * X * K).trace.re) at htrace
  rw [hsum]
  change _ ≤ 2 * p * X.trace.re
  have hp' : 0 < p := lt_of_le_of_ne hp₀ (Ne.symm hp)
  apply le_of_mul_le_mul_left _ hp'
  have heq : s * s = 1 - p := by dsimp [p]; ring
  rw [heq] at hb
  nlinarith

/-- The linear estimate holds on arbitrary signed Hermitian inputs.
The no-jump column is aligned with the ideal identity; the ideal sends
zero mass to the jump labels. -/
theorem wait_hermitian_bound (K : Mat n) (L : O → Mat n)
    (hK : K.IsHermitian) {s : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1)
    (hlo : s • (1 : Mat n) ≤ K) (hhi : K ≤ 1)
    (hL : ∑ o, (L o)ᴴ * L o = 1 - K * K)
    (X : Mat n) (hX : X.IsHermitian) :
    traceNorm (X - K * X * K) + (∑ o, traceNorm (L o * X * (L o)ᴴ)) ≤
      2 * (1 - s * s) * traceNorm X := by
  let U := X⁺
  let V := X⁻
  have hU : U.PosSemidef := nonneg_iff_posSemidef.mp (CFC.posPart_nonneg X)
  have hV : V.PosSemidef := nonneg_iff_posSemidef.mp (CFC.negPart_nonneg X)
  have he : X = U - V := (CFC.posPart_sub_negPart X (isSelfAdjoint_iff.mpr hX)).symm
  have hm : traceNorm (X - K * X * K) ≤ traceNorm (U - K * U * K) +
      traceNorm (V - K * V * K) := by
    have hh : X - K * X * K = (U - K * U * K) - (V - K * V * K) := by
      conv_lhs => rw [he]
      simp only [Matrix.mul_sub, Matrix.sub_mul]
      abel
    rw [hh]
    exact norm_sub _ _
  have hj : (∑ o, traceNorm (L o * X * (L o)ᴴ)) ≤
      (∑ o, traceNorm (L o * U * (L o)ᴴ)) + (∑ o, traceNorm (L o * V * (L o)ᴴ)) := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro o _
    have hh : L o * X * (L o)ᴴ = L o * U * (L o)ᴴ - L o * V * (L o)ᴴ := by
      conv_lhs => rw [he]
      simp only [Matrix.mul_sub, Matrix.sub_mul]
    rw [hh]
    exact norm_sub _ _
  have hu := wait_posSemidef_bound K L hK hs₀ hs₁ hlo hhi hL U hU
  have hv := wait_posSemidef_bound K L hK hs₀ hs₁ hlo hhi hL V hV
  have ht : traceNorm X = U.trace.re + V.trace.re :=
    hX.traceNorm_eq_re_trace_posPart_add_negPart
  linarith [congrArg (fun t : ℝ => 2 * (1 - s * s) * t) ht]

/-- The retained Kraus operator is fixed by the jump effect, not merely
assumed to be close to identity in amplitude. -/
noncomputable def mainWait (L : O → Mat n) : Mat n :=
  CFC.sqrt (1 - ∑ o, (L o)ᴴ * L o)

/-- A genuine square-root no-jump instrument, with jump effects bounded
by p on the physical subsystem, costs at most 2p in signed full norm. -/
theorem mainWait_hermitian_bound (L : O → Mat n) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hL : ∑ o, (L o)ᴴ * L o ≤ p • (1 : Mat n))
    (X : Mat n) (hX : X.IsHermitian) :
    traceNorm (X - mainWait L * X * (mainWait L)ᴴ) +
      (∑ o, traceNorm (L o * X * (L o)ᴴ)) ≤ 2 * p * traceNorm X := by
  let E : Mat n := ∑ o, (L o)ᴴ * L o
  have hE : 0 ≤ E := sum_nonneg fun o _ =>
    nonneg_iff_posSemidef.mpr (posSemidef_conjTranspose_mul_self _)
  have hE₁ : E ≤ 1 := hL.trans (by
    simpa using smul_le_smul_of_nonneg_right hp₁ (zero_le_one : (0 : Mat n) ≤ 1))
  let s := Real.sqrt (1 - p)
  have hs₀ : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s * s = 1 - p := Real.mul_self_sqrt (sub_nonneg.mpr hp₁)
  have hs₁ : s ≤ 1 := by dsimp [s]; exact Real.sqrt_le_one.mpr (by linarith)
  have hk : 0 ≤ mainWait L := CFC.sqrt_nonneg _
  have hK : (mainWait L).IsHermitian := (nonneg_iff_posSemidef.mp hk).isHermitian
  have hKsq : mainWait L * mainWait L = 1 - E := CFC.sqrt_mul_sqrt_self _ (sub_nonneg.mpr hE₁)
  have hhi : mainWait L ≤ 1 := by
    simpa only [CFC.sqrt_one, mainWait, E] using CFC.sqrt_le_sqrt (1 - E) 1 (sub_le_self 1 hE)
  have hlow : (s • (1 : Mat n)) * (s • (1 : Mat n)) ≤ 1 - E := by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, hss, sub_smul, one_smul]
    exact sub_le_sub_left hL 1
  have hlo : s • (1 : Mat n) ≤ mainWait L := by
    have hh := CFC.sqrt_le_sqrt _ _ hlow
    rwa [CFC.sqrt_mul_self _ (smul_nonneg hs₀ zero_le_one)] at hh
  have hsum : E = 1 - mainWait L * mainWait L := by rw [hKsq, sub_sub_cancel]
  have h := wait_hermitian_bound (mainWait L) L hK hs₀ hs₁ hlo hhi hsum X hX
  rw [hK.eq]
  simpa only [hss, sub_sub_cancel] using h

/-- Erasing a latent jump flag is summation, not another application
of the physical wait. Coarsening cannot increase the signed norm bound. -/
theorem forget_jump_norm_le (Y X : Mat n) (Z : O → Mat n) :
    traceNorm (Y + (∑ o, Z o) - X) ≤ traceNorm (X - Y) + ∑ o, traceNorm (Z o) := by
  have he : Y + (∑ o, Z o) - X = -(X - Y) + ∑ o, Z o := by abel
  have hn : traceNorm (-(X - Y)) = traceNorm (X - Y) := by
    rw [← neg_one_smul ℂ (X - Y), traceNorm_smul]
    simp
  rw [he]
  refine (traceNorm_add_le _ _).trans ?_
  rw [hn]
  exact add_le_add (le_refl _) (traceNorm_sum_le Z)

section Reference

open KrausRecordTraceNorm

variable {R : Type} [Finite R] [DecidableEq R] {u : ℕ}

private theorem ref_mul (e : Fin u ≃ R × Fin n) (A B : Mat n) :
    referenced e e (A * B) = referenced e e A * referenced e e B := by
  let _ : Fintype R := Fintype.ofFinite R
  rw [referenced, referenced, referenced, submatrix_mul_equiv _ _ _ e _,
    ← mul_kronecker_mul, Matrix.mul_one]

omit [Finite R] in
private theorem ref_sub (e : Fin u ≃ R × Fin n) (A B : Mat n) :
    referenced e e (A - B) = referenced e e A - referenced e e B := by
  ext i j
  simp only [referenced_apply, Matrix.sub_apply]
  split <;> simp

omit [Finite R] in
private theorem ref_star (e : Fin u ≃ R × Fin n) (A : Mat n) :
    (referenced e e A)ᴴ = referenced e e Aᴴ := by
  simp [referenced, conjTranspose_kronecker]

omit [Finite R] in
private theorem ref_nonneg (e : Fin u ≃ R × Fin n) {A : Mat n} (hA : 0 ≤ A) :
    0 ≤ referenced e e A :=
  nonneg_iff_posSemidef.mpr
    (((Matrix.PosSemidef.one (n := R) (R := ℂ)).kronecker
      (nonneg_iff_posSemidef.mp hA)).submatrix e)

omit [Finite R] in
private theorem ref_smul_one (e : Fin u ≃ R × Fin n) (p : ℝ) :
    referenced e e (p • (1 : Mat n)) = p • (1 : Mat u) := by
  rw [referenced, kronecker_smul, one_kronecker_one]
  change p • ((1 : Matrix (R × Fin n) (R × Fin n) ℂ).submatrix e e) = _
  rw [submatrix_one_equiv]

private theorem ref_gram (e : Fin u ≃ R × Fin n) (L : O → Mat n) :
    (∑ o, (referenced e e (L o))ᴴ * referenced e e (L o)) =
      referenced e e (∑ o, (L o)ᴴ * L o) := by
  simp_rw [ref_star, ← ref_mul]
  ext i j
  simp only [Matrix.sum_apply, referenced_apply]
  split
  · rw [← Matrix.sum_apply]
  · simp

/-- Adjoining any untouched reference preserves the no-jump factor:
the square root after physical placement is exactly the placed square
root, with no arbitrary choice of a Kraus phase or a new outcome. -/
theorem referenced_mainWait (e : Fin u ≃ R × Fin n) (L : O → Mat n)
    (hL : ∑ o, (L o)ᴴ * L o ≤ 1) :
    mainWait (fun o => referenced e e (L o)) = referenced e e (mainWait L) := by
  have hk : 0 ≤ mainWait L := CFC.sqrt_nonneg _
  have hs : mainWait L * mainWait L = 1 - ∑ o, (L o)ᴴ * L o :=
    CFC.sqrt_mul_sqrt_self _ (sub_nonneg.mpr hL)
  apply CFC.sqrt_unique ?_ (ref_nonneg e hk)
  rw [← ref_mul, hs, ref_sub, referenced_one, ref_gram]

/-- The probability p is checked before including the reference.
The same numerical constant controls the whole signed record column. -/
theorem referenced_wait_hermitian_bound (e : Fin u ≃ R × Fin n)
    (L : O → Mat n) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hL : ∑ o, (L o)ᴴ * L o ≤ p • (1 : Mat n))
    (X : Mat u) (hX : X.IsHermitian) :
    traceNorm (X - referenced e e (mainWait L) * X * (referenced e e (mainWait L))ᴴ) +
      (∑ o, traceNorm (referenced e e (L o) * X * (referenced e e (L o))ᴴ)) ≤
      2 * p * traceNorm X := by
  have hL₁ : ∑ o, (L o)ᴴ * L o ≤ 1 := hL.trans (by
    simpa using smul_le_smul_of_nonneg_right hp₁ (zero_le_one : (0 : Mat n) ≤ 1))
  have hE := ref_nonneg e (sub_nonneg.mpr hL)
  rw [ref_sub, ref_smul_one, ← ref_gram] at hE
  have h := mainWait_hermitian_bound (fun o => referenced e e (L o)) hp₀ hp₁
    (sub_nonneg.mp hE) X hX
  rwa [referenced_mainWait e L hL₁] at h

end Reference

end FTQCLean.FlaggedWaitDeviation
