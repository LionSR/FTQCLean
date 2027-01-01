/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.Location.KrausRecordTraceNorm

/-!
# Deviations of aligned recorded instruments

A bound on the joint Kraus amplitude error controls the trace norm of
the entire signed outcome column. Both instruments must use the same
physical record space. Completeness alone does not give a small error.
-/

open Matrix Finset
open scoped BigOperators Matrix ComplexOrder MatrixOrder Kronecker

namespace FTQCLean.KrausRecordTraceNorm

variable {O : Type} [Fintype O] {m n : ℕ}

private theorem gram_trace (A : O → Matrix (Fin m) (Fin n) ℂ)
    (X : Matrix (Fin n) (Fin n) ℂ) :
    ∑ o, (A o * X * (A o)ᴴ).trace.re = (((∑ o, (A o)ᴴ * A o) * X).trace).re := by
  rw [← Complex.re_sum, Matrix.sum_mul, trace_sum]
  congr 1
  exact sum_congr rfl fun o _ => (Matrix.trace_mul_comm _ _).trans
    (congrArg Matrix.trace (Matrix.mul_assoc _ _ _).symm)

private theorem gram_trace_le (A : O → Matrix (Fin m) (Fin n) ℂ)
    (X : Matrix (Fin n) (Fin n) ℂ) (hX : X.PosSemidef) {c : ℝ}
    (hA : ∑ o, (A o)ᴴ * A o ≤ (c : ℂ) • 1) :
    ∑ o, (A o * X * (A o)ᴴ).trace.re ≤ c * X.trace.re := by
  rw [gram_trace]
  have hp := nonneg_iff_posSemidef.mp (sub_nonneg.mpr hA)
  have ht := hp.re_trace_mul_nonneg hX
  rw [Matrix.sub_mul, trace_sub, Complex.sub_re, Matrix.smul_mul, Matrix.one_mul,
    trace_smul, smul_eq_mul, Complex.mul_re] at ht
  simpa using sub_nonneg.mp ht

private theorem traceNorm_sub_bound (Y Z : Matrix (Fin m) (Fin m) ℂ) :
    traceNorm (Y - Z) ≤ traceNorm Y + traceNorm Z := by
  have he : traceNorm (-Z) = traceNorm Z := by
    rw [← neg_one_smul ℂ Z, traceNorm_smul]
    simp
  simpa only [← sub_eq_add_neg, he] using traceNorm_add_le Y (-Z)

private theorem polar_bound (A B : Matrix (Fin m) (Fin n) ℂ)
    (X : Matrix (Fin n) (Fin n) ℂ) (hX : X.PosSemidef) :
    traceNorm (A * X * Bᴴ + B * X * Aᴴ) ≤
      (A * X * Aᴴ).trace.re + (B * X * Bᴴ).trace.re := by
  let U := (A + B) * X * (A + B)ᴴ
  let V := (A - B) * X * (A - B)ᴴ
  have he : U - V = (2 : ℂ) • (A * X * Bᴴ + B * X * Aᴴ) := by
    simp only [U, V, conjTranspose_add, conjTranspose_sub, Matrix.add_mul, Matrix.sub_mul,
      Matrix.mul_add, Matrix.mul_sub, two_smul]
    abel
  have ht : U + V = (2 : ℂ) • (A * X * Aᴴ + B * X * Bᴴ) := by
    simp only [U, V, conjTranspose_add, conjTranspose_sub, Matrix.add_mul, Matrix.sub_mul,
      Matrix.mul_add, Matrix.mul_sub, two_smul]
    abel
  have h := traceNorm_sub_bound U V
  have hu : traceNorm U = U.trace.re := by
    rw [traceNorm_eq_re_trace_abs,
      CFC.abs_of_nonneg _ (nonneg_iff_posSemidef.mpr (hX.mul_mul_conjTranspose_same (A + B)))]
  have hv : traceNorm V = V.trace.re := by
    rw [traceNorm_eq_re_trace_abs,
      CFC.abs_of_nonneg _ (nonneg_iff_posSemidef.mpr (hX.mul_mul_conjTranspose_same (A - B)))]
  rw [he, traceNorm_smul, hu, hv, ← Complex.add_re, ← trace_add, ht, two_smul,
    trace_add, Complex.add_re, trace_add, Complex.add_re] at h
  norm_num at h
  linarith

private theorem scaled_gram (A : O → Matrix (Fin m) (Fin n) ℂ) (c : ℝ) :
    ∑ o, ((c : ℂ) • A o)ᴴ * ((c : ℂ) • A o) =
      ((c ^ 2 : ℝ) : ℂ) • ∑ o, (A o)ᴴ * A o := by
  rw [Finset.smul_sum]
  apply sum_congr rfl
  intro o _
  simp only [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, pow_two, Complex.ofReal_mul]

private theorem mean_gram_le (K L : O → Matrix (Fin m) (Fin n) ℂ)
    (hK : ∑ o, (K o)ᴴ * K o = 1) (hL : ∑ o, (L o)ᴴ * L o = 1) :
    ∑ o, (((1 / 2 : ℝ) : ℂ) • (K o + L o))ᴴ *
      (((1 / 2 : ℝ) : ℂ) • (K o + L o)) ≤ 1 := by
  have he (o : O) : (K o + L o)ᴴ * (K o + L o) + (K o - L o)ᴴ * (K o - L o) =
      (2 : ℂ) • ((K o)ᴴ * K o + (L o)ᴴ * L o) := by
    simp only [conjTranspose_add, conjTranspose_sub, Matrix.add_mul, Matrix.sub_mul,
      Matrix.mul_add, Matrix.mul_sub, two_smul]
    abel
  have hle (o : O) : (K o + L o)ᴴ * (K o + L o) ≤
      (2 : ℂ) • ((K o)ᴴ * K o + (L o)ᴴ * L o) := by
    rw [← he]
    exact le_add_of_nonneg_right
      (nonneg_iff_posSemidef.mpr (posSemidef_conjTranspose_mul_self _))
  have hs := sum_le_sum (s := (univ : Finset O)) fun o _ => hle o
  rw [← Finset.smul_sum, sum_add_distrib, hK, hL] at hs
  rw [scaled_gram (fun o => K o + L o)]
  have hc : 0 ≤ (((1 / 2 : ℝ) ^ 2 : ℝ) : ℂ) := by norm_num [Complex.nonneg_iff]
  refine (smul_le_smul_of_nonneg_left hs hc).trans_eq ?_
  rw [← two_smul ℂ (1 : Matrix (Fin n) (Fin n) ℂ), smul_smul, smul_smul]
  norm_num

/-- A zero amplitude budget forces equality of the actual operators
with the supplied record alignment, not merely of their averaged channels. -/
theorem eq_of_gram_le_zero (K L : O → Matrix (Fin m) (Fin n) ℂ)
    (hD : ∑ o, (K o - L o)ᴴ * (K o - L o) ≤ 0) : K = L := by
  classical
  funext o
  have hh := single_le_sum (s := (univ : Finset O))
    (f := fun i => (K i - L i)ᴴ * (K i - L i))
    (fun i _ => nonneg_iff_posSemidef.mpr (posSemidef_conjTranspose_mul_self _))
    (mem_univ o)
  exact sub_eq_zero.mp (conjTranspose_mul_self_eq_zero.mp (le_antisymm (hh.trans hD)
    (nonneg_iff_posSemidef.mpr (posSemidef_conjTranspose_mul_self _))))

private theorem sum_deviation_psd (K L : O → Matrix (Fin m) (Fin n) ℂ)
    (hK : ∑ o, (K o)ᴴ * K o = 1) (hL : ∑ o, (L o)ᴴ * L o = 1)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hD : ∑ o, (K o - L o)ᴴ * (K o - L o) ≤ ((δ ^ 2 : ℝ) : ℂ) • 1)
    (X : Matrix (Fin n) (Fin n) ℂ) (hX : X.PosSemidef) :
    ∑ o, traceNorm (K o * X * (K o)ᴴ - L o * X * (L o)ᴴ) ≤ 2 * δ * X.trace.re := by
  by_cases hz : δ = 0
  · have hzero := eq_of_gram_le_zero K L (by simpa [hz] using hD)
    simp [hz, hzero, traceNorm_zero]
  let D : O → Matrix (Fin m) (Fin n) ℂ := fun o => K o - L o
  let B : O → Matrix (Fin m) (Fin n) ℂ := fun o => (((1 / 2 : ℝ) : ℂ) • (K o + L o))
  let C : O → Matrix (Fin m) (Fin n) ℂ := fun o => (δ : ℂ) • B o
  have hc : ∑ o, (C o)ᴴ * C o ≤ ((δ ^ 2 : ℝ) : ℂ) • 1 := by
    change ∑ o, ((δ : ℂ) • B o)ᴴ * ((δ : ℂ) • B o) ≤ _
    rw [scaled_gram]
    exact smul_le_smul_of_nonneg_left (mean_gram_le K L hK hL)
      (by rw [Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im]; exact ⟨sq_nonneg δ, rfl⟩)
  have he (o : O) : D o * X * (C o)ᴴ + C o * X * (D o)ᴴ =
      (δ : ℂ) • (K o * X * (K o)ᴴ - L o * X * (L o)ᴴ) := by
    have hh : D o * X * (B o)ᴴ + B o * X * (D o)ᴴ =
        K o * X * (K o)ᴴ - L o * X * (L o)ᴴ := by
      simp only [B, D, conjTranspose_smul, conjTranspose_add, conjTranspose_sub,
        Complex.star_def, Complex.conj_ofReal, Matrix.mul_smul, Matrix.smul_mul, ← smul_add]
      have hsum : (K o - L o) * X * ((K o)ᴴ + (L o)ᴴ) +
          (K o + L o) * X * ((K o)ᴴ - (L o)ᴴ) =
          (2 : ℂ) • (K o * X * (K o)ᴴ - L o * X * (L o)ᴴ) := by
        simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_add, two_smul]
        abel
      rw [hsum, smul_smul]
      norm_num
    simpa only [C, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.mul_smul, Matrix.smul_mul,
      ← smul_add] using congrArg (fun M : Matrix (Fin m) (Fin m) ℂ => (δ : ℂ) • M) hh
  have hp := sum_le_sum (s := (univ : Finset O)) fun o _ => polar_bound (D o) (C o) X hX
  simp_rw [he, traceNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hδ] at hp
  rw [← mul_sum, sum_add_distrib] at hp
  have hsum := hp.trans (add_le_add (gram_trace_le D X hX hD) (gram_trace_le C X hX hc))
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne hδ (Ne.symm hz))
  calc
    _ ≤ _ := hsum
    _ = _ := by ring

/-- A single amplitude Gram bound controls the entire record-column
difference, including cancellations inside each legally matched record. -/
theorem sum_outcome_traceNorm_deviation_le (K L : O → Matrix (Fin m) (Fin n) ℂ)
    (hK : ∑ o, (K o)ᴴ * K o = 1) (hL : ∑ o, (L o)ᴴ * L o = 1)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hD : ∑ o, (K o - L o)ᴴ * (K o - L o) ≤ ((δ ^ 2 : ℝ) : ℂ) • 1)
    (X : Matrix (Fin n) (Fin n) ℂ) (hX : X.IsHermitian) :
    ∑ o, traceNorm (K o * X * (K o)ᴴ - L o * X * (L o)ᴴ) ≤ 2 * δ * traceNorm X := by
  have h (o : O) : traceNorm (K o * X * (K o)ᴴ - L o * X * (L o)ᴴ) ≤
      traceNorm (K o * X⁺ * (K o)ᴴ - L o * X⁺ * (L o)ᴴ) +
      traceNorm (K o * X⁻ * (K o)ᴴ - L o * X⁻ * (L o)ᴴ) := by
    have he : K o * X * (K o)ᴴ - L o * X * (L o)ᴴ =
        (K o * X⁺ * (K o)ᴴ - L o * X⁺ * (L o)ᴴ) -
          (K o * X⁻ * (K o)ᴴ - L o * X⁻ * (L o)ᴴ) := by
      conv_lhs => rw [← CFC.posPart_sub_negPart X (isSelfAdjoint_iff.mpr hX)]
      simp only [Matrix.mul_sub, Matrix.sub_mul]
      abel
    rw [he]
    exact traceNorm_sub_bound _ _
  calc
    _ ≤ ∑ o, _ := sum_le_sum fun o _ => h o
    _ ≤ _ := by
      rw [sum_add_distrib, hX.traceNorm_eq_re_trace_posPart_add_negPart, mul_add]
      exact add_le_add
        (sum_deviation_psd K L hK hL hδ hD _ (nonneg_iff_posSemidef.mp (CFC.posPart_nonneg X)))
        (sum_deviation_psd K L hK hL hδ hD _ (nonneg_iff_posSemidef.mp (CFC.negPart_nonneg X)))

/-- The input discrepancy and the instrument discrepancy are charged
separately. The complete actual family contracts the former without
renormalizing the records of either input. -/
theorem sum_outcome_traceNorm_input_and_deviation_le (K L : O → Matrix (Fin m) (Fin n) ℂ)
    (hK : ∑ o, (K o)ᴴ * K o = 1) (hL : ∑ o, (L o)ᴴ * L o = 1)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hD : ∑ o, (K o - L o)ᴴ * (K o - L o) ≤ ((δ ^ 2 : ℝ) : ℂ) • 1)
    (X Y : Matrix (Fin n) (Fin n) ℂ) (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    ∑ o, traceNorm (K o * X * (K o)ᴴ - L o * Y * (L o)ᴴ) ≤
      traceNorm (X - Y) + 2 * δ * traceNorm Y := by
  have he (o : O) : K o * X * (K o)ᴴ - L o * Y * (L o)ᴴ =
      K o * (X - Y) * (K o)ᴴ + (K o * Y * (K o)ᴴ - L o * Y * (L o)ᴴ) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul]
    abel
  calc
    _ ≤ ∑ o, (traceNorm (K o * (X - Y) * (K o)ᴴ) +
          traceNorm (K o * Y * (K o)ᴴ - L o * Y * (L o)ᴴ)) := by
      exact sum_le_sum fun o _ => he o ▸ traceNorm_add_le _ _
    _ ≤ _ := by
      rw [sum_add_distrib]
      exact add_le_add (sum_outcome_traceNorm_le K hK (X - Y) (hX.sub hY))
        (sum_outcome_traceNorm_deviation_le K L hK hL hδ hD Y hY)

section Reference

variable {R A B : Type} [Finite R] [Fintype A] [Fintype B]
  [DecidableEq R] [DecidableEq A] {u v : ℕ}

omit [Finite R] [Fintype A] [Fintype B] [DecidableEq A] in
private theorem referenced_sub (i : Fin u ≃ R × A) (j : Fin v ≃ R × B)
    (K L : Matrix B A ℂ) : referenced i j (K - L) = referenced i j K - referenced i j L := by
  ext x y
  simp only [referenced_apply, Matrix.sub_apply]
  split <;> simp

omit [Fintype A] [DecidableEq A] in
private theorem referenced_gram (i : Fin u ≃ R × A) (j : Fin v ≃ R × B)
    (K : O → Matrix B A ℂ) :
    ∑ o, (referenced i j (K o))ᴴ * referenced i j (K o) =
      referenced i i (∑ o, (K o)ᴴ * K o) := by
  classical
  let _ : Fintype R := Fintype.ofFinite R
  have he (o : O) : (referenced i j (K o))ᴴ * referenced i j (K o) =
      ((1 : Matrix R R ℂ) ⊗ₖ ((K o)ᴴ * K o)).submatrix i i := by
    simp only [referenced, conjTranspose_submatrix, conjTranspose_kronecker, conjTranspose_one]
    rw [submatrix_mul_equiv _ _ _ j _, ← mul_kronecker_mul, Matrix.mul_one]
  simp_rw [he]
  ext a b
  rw [Matrix.sum_apply]
  change (∑ o, (1 : Matrix R R ℂ) (i a).1 (i b).1 *
    ((K o)ᴴ * K o) (i a).2 (i b).2) = _
  rw [← mul_sum, ← Matrix.sum_apply]
  rfl

omit [Finite R] [Fintype A] [DecidableEq A] in
private theorem referenced_mono (i : Fin u ≃ R × A)
    {K L : Matrix A A ℂ} (h : K ≤ L) : referenced i i K ≤ referenced i i L := by
  rw [← sub_nonneg, ← referenced_sub]
  exact nonneg_iff_posSemidef.mpr
    (((Matrix.PosSemidef.one (n := R) (R := ℂ)).kronecker
      (nonneg_iff_posSemidef.mp (sub_nonneg.mpr h))).submatrix i)

omit [Finite R] [Fintype A] in
private theorem referenced_smul_one (i : Fin u ≃ R × A) (c : ℂ) :
    referenced i i (c • (1 : Matrix A A ℂ)) = c • (1 : Matrix (Fin u) (Fin u) ℂ) := by
  rw [referenced, kronecker_smul, one_kronecker_one]
  change c • ((1 : Matrix (R × A) (R × A) ℂ).submatrix i i) = _
  rw [submatrix_one_equiv]

omit [Fintype A] in
/-- The amplitude hypothesis is checked on the physical subsystem only.
The same numerical bound holds after tensoring an untouched reference,
even for a signed input entangled across that reference. -/
theorem referenced_sum_outcome_traceNorm_deviation_le (K L : O → Matrix B A ℂ)
    (hK : ∑ o, (K o)ᴴ * K o = 1) (hL : ∑ o, (L o)ᴴ * L o = 1)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hD : ∑ o, (K o - L o)ᴴ * (K o - L o) ≤ ((δ ^ 2 : ℝ) : ℂ) • 1)
    (i : Fin u ≃ R × A) (j : Fin v ≃ R × B)
    (X : Matrix (Fin u) (Fin u) ℂ) (hX : X.IsHermitian) :
    ∑ o, traceNorm (referenced i j (K o) * X * (referenced i j (K o))ᴴ -
      referenced i j (L o) * X * (referenced i j (L o))ᴴ) ≤ 2 * δ * traceNorm X := by
  apply sum_outcome_traceNorm_deviation_le _ _ (referenced_complete K hK i j)
    (referenced_complete L hL i j) hδ _ X hX
  simp_rw [← referenced_sub]
  rw [referenced_gram, ← referenced_smul_one i]
  exact referenced_mono i hD

end Reference

end FTQCLean.KrausRecordTraceNorm
