/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Control.InstrumentTest
import FTQCLean.Quantum.Channel.ErrorModels
import FTQCLean.Quantum.Channel.Diamond.IndependentNoise

/-!
# The Choi-line test depends only on the reported instrument

Compare Chu and Jiang, arXiv:2609.39705v3, Appendix A.4 and Corollary 15.
The Choi state uses a normalized maximally entangled input. Projecting each output
onto the vectorized target and summing over the reported labels gives exactly
`KrausFamily.instrumentScore`. The test is independent of the Kraus representation
within each outcome. For an ideal single-Kraus instrument it passes with certainty.
-/

open Finset Matrix IndependentNoise
open scoped Matrix.Norms.Frobenius

namespace KrausFamily

variable {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "M" => Matrix ι ι ℂ

/-- Probability of the rank-one test on the unnormalized Choi output of one outcome.
The vector is ordered output first, input second. For `P = 0` the test always rejects. -/
noncomputable def lineTest (P : M) (Φ : M →ₗ[ℂ] M) : ℝ :=
  (star (vec Pᵀ) ⬝ᵥ (choiState Φ *ᵥ vec Pᵀ)).re / ‖P‖ ^ 2

variable [Nonempty ι]

theorem choiState_map (K : KrausFamily ι ι) :
    (Fintype.card ι : ℂ) • choiState K.map =
      ∑ i, vecMulVec (vec (K.op i)ᵀ) (star (vec (K.op i)ᵀ)) := by
  ext ⟨x, a⟩ ⟨y, b⟩
  rw [Matrix.smul_apply, smul_eq_mul, ← map_single_apply_eq_choiState,
    map_matrixUnit_apply, Matrix.sum_apply]
  rfl

omit [DecidableEq ι] [Nonempty ι] in
private theorem vec_pair (P X : M) : star (vec Pᵀ) ⬝ᵥ vec Xᵀ = hsPair P X := by
  rw [star_vec_dotProduct_vec, hsPair]
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, transpose_apply]
  exact Finset.sum_comm

omit [DecidableEq ι] [Nonempty ι] in
private theorem vec_test (P X : M) :
    star (vec Pᵀ) ⬝ᵥ (vecMulVec (vec Xᵀ) (star (vec Xᵀ)) *ᵥ vec Pᵀ) =
      ((‖hsPair P X‖ ^ 2 : ℝ) : ℂ) := by
  rw [vecMulVec_mulVec, dotProduct_smul, star_dotProduct (vec Xᵀ), vec_pair]
  change hsPair P X * star (hsPair P X) = _
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem lineTest_map (K : KrausFamily ι ι) (P : M) :
    lineTest P K.map = (∑ i, lineWeight P (K.op i)) / Fintype.card ι := by
  have hc := congrArg (fun C => star (vec Pᵀ) ⬝ᵥ (C *ᵥ vec Pᵀ)) K.choiState_map
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    Matrix.sum_mulVec, dotProduct_sum] at hc
  simp only [vec_test] at hc
  apply_fun Complex.re at hc
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
    Complex.re_sum, Complex.ofReal_re] at hc
  simp only [lineTest, lineWeight, ← Finset.sum_div, ← hc]
  rw [div_right_comm, mul_div_cancel_left₀ _ (by positivity)]

theorem lineTest_single (P : M) : lineTest P (single P).map = ‖P‖ ^ 2 / Fintype.card ι := by
  rw [lineTest_map]
  change (∑ _ : Unit, lineWeight P P) / _ = _
  rw [Fintype.sum_unique, lineWeight, hsPair_self, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _), sq (‖P‖ ^ 2), mul_self_div_self]

variable {S : Type} [Fintype S] [DecidableEq S]

/-- The label can be an arbitrary classical coarse graining of the refined index. -/
theorem instrumentScore_eq_sum_lineTest (K : KrausFamily ι ι) (report : K.Index → S)
    (P : S → M) :
    K.instrumentScore (P ∘ report) =
      ∑ s, lineTest (P s) (K.restrict fun i => report i = s).map := by
  simp only [instrumentScore, lineTest_map, ← Finset.sum_div]
  rw [← Fintype.sum_fiberwise report (fun i => lineWeight ((P ∘ report) i) (K.op i))]
  apply congrArg (fun x : ℝ => x / Fintype.card ι)
  refine sum_congr rfl fun s _ => ?_
  change (∑ i : {i // report i = s}, lineWeight (P (report i.val)) (K.op i.val)) =
    ∑ i : {i // report i = s}, lineWeight (P s) (K.op i.val)
  exact sum_congr rfl fun i _ => by rw [i.property]

/-- An exact instrument passes with certainty. Indices within each reported class
may be nonminimal. -/
theorem instrumentScore_eq_one (K : KrausFamily ι ι) (report : K.Index → S)
    (P : S → M) (complete : ∑ s, (P s)ᴴ * P s = 1)
    (exactMap : ∀ s, (K.restrict fun i => report i = s).map = (single (P s)).map) :
    K.instrumentScore (P ∘ report) = 1 := by
  have ht : (⟨S, P⟩ : KrausFamily ι ι).IsTP := complete
  have hn : ∑ s, ‖P s‖ ^ 2 = (Fintype.card ι : ℝ) := ht.sum_sq_norm
  rw [instrumentScore_eq_sum_lineTest]
  simp only [exactMap, lineTest_single, ← Finset.sum_div, hn, div_self (by positivity :
    (Fintype.card ι : ℝ) ≠ 0)]

end KrausFamily
