/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Overlap.SpreadOverlap
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.InformationTheory.Hamming

/-!
# Polynomial observables in Hamming distance

Evaluating a polynomial of degree `ℓ` at the Hamming distance to
a basis word gives a linear combination of `ℓ`-site errors, regardless
of the number of sites. A preparation of forward spread `s` sends
this observable into the span of `sℓ`-site errors. Thus its compression
cannot distinguish protected logical states at distance greater than
`sℓ`.
-/

open Finset Matrix

namespace QCode

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]
  {U : Matrix (ι → X) (ι → X) ℂ} {s t ℓ : ℕ}

/-- Hamming distance restricted to a given set of sites. -/
def hammingOn (A : Finset ι) (x y : ι → X) : ℕ :=
  hammingDist (fun i : ↥A => x i) (fun i : ↥A => y i)

omit [Fintype X] [Fintype ι] [DecidableEq ι] in
theorem hammingOn_le (A : Finset ι) (x y : ι → X) : hammingOn A x y ≤ A.card :=
  hammingDist_le_card_fintype.trans_eq (Fintype.card_coe A)

omit [Fintype X] [DecidableEq ι] in
@[simp] theorem hammingOn_univ (x y : ι → X) :
    hammingOn univ x y = hammingDist x y := by
  unfold hammingOn hammingDist
  exact Finset.card_equiv (Equiv.subtypeUnivEquiv (fun i : ι => mem_univ i)) fun i => by simp

private theorem diagonal_hammingOn_mem (A : Finset ι) (x : ι → X) :
    diagonal (fun y => (hammingOn A x y : ℂ)) ∈ siteErrors (fun _ => X) 1 := by
  have he : diagonal (fun y => (hammingOn A x y : ℂ)) =
      ∑ i : ↥A, (1 - basisProjector x {i.val}) := by
    ext y z
    by_cases hy : y = z
    · subst z
      rw [diagonal_apply_eq, hammingOn, hammingDist, ← sum_boole, Matrix.sum_apply]
      refine sum_congr rfl fun i _ => ?_
      by_cases h : x i = y i
      · simp [basisProjector, h]
      · simp [basisProjector, h, Ne.symm h]
    · simp [Matrix.sum_apply, hy, basisProjector]
  rw [he]
  exact Submodule.sum_mem _ fun i _ => Submodule.sub_mem _ (one_mem_siteErrors _)
    ((basisProjector_supported x {i.val}).mem_siteErrors (by simp))

/-- A polynomial in the Hamming distance operator lies in the linear
span of errors of weight at most the degree. -/
theorem diagonal_hammingOn_eval_mem (A : Finset ι) (x : ι → X) (p : Polynomial ℝ) :
    diagonal (fun y => ((p.eval (hammingOn A x y) : ℝ) : ℂ)) ∈
      siteErrors (fun _ => X) p.natDegree := by
  let H := diagonal (fun y => (hammingOn A x y : ℂ))
  have he : diagonal (fun y => ((p.eval (hammingOn A x y) : ℝ) : ℂ)) =
      ∑ i ∈ range (p.natDegree + 1), (p.coeff i : ℂ) • H ^ i := by
    ext y z
    by_cases hy : y = z
    · subst z
      simp only [diagonal_apply_eq, Polynomial.eval_eq_sum_range, Complex.ofReal_sum,
        Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast, Matrix.sum_apply,
        Matrix.smul_apply, H, diagonal_pow, Pi.pow_apply, smul_eq_mul]
    · simp [H, diagonal_pow, diagonal_apply_ne _ hy, Matrix.sum_apply]
  have hpow (i : ℕ) : H ^ i ∈ siteErrors (fun _ => X) i := by
    induction i with
    | zero => rw [pow_zero]; exact one_mem_siteErrors _
    | succ i ih => rw [pow_succ]; exact mul_mem_siteErrors ih (diagonal_hammingOn_mem A x)
  rw [he]
  exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _
    (siteErrors_mono (Nat.lt_succ_iff.mp (mem_range.mp hi)) (hpow i))

/-- Conjugation by a unitary of bounded spread preserves the filtration
by error spaces, allowing the stated multiplicative loss in weight. -/
theorem Spread.conjugate_mem_siteErrors (h : Spread U s t) {E : Matrix (ι → X) (ι → X) ℂ}
    (he : E ∈ siteErrors (fun _ => X) ℓ) :
    U * E * Uᴴ ∈ siteErrors (fun _ => X) (s * ℓ) := by
  rw [siteErrors_eq_span] at he
  induction he using Submodule.span_induction with
  | mem E hE =>
    exact mem_siteErrors_of_opWeight_le ((h.forward E).trans (Nat.mul_le_mul_left s hE))
  | zero => simp
  | add E F _ _ ih ih' =>
    rw [Matrix.mul_add, Matrix.add_mul]
    exact Submodule.add_mem _ ih ih'
  | smul c E _ ih =>
    rw [Matrix.mul_smul, Matrix.smul_mul]
    exact Submodule.smul_mem _ _ ih

/-- Commutation after compression on all operators of small weight
extends to their linear span. -/
theorem commute_compress_of_siteErrors {Q : QCode (ι → X)} {B E : Matrix (ι → X) (ι → X) ℂ}
    (hd : ∀ F : Matrix (ι → X) (ι → X) ℂ, F.opWeight ≤ ℓ →
      Commute B (Q.projMatrix * F * Q.projMatrix))
    (he : E ∈ siteErrors (fun _ => X) ℓ) :
    Commute B (Q.projMatrix * E * Q.projMatrix) := by
  rw [siteErrors_eq_span] at he
  induction he using Submodule.span_induction with
  | mem F hf => exact hd F hf
  | zero => simp
  | add F G _ _ ih ih' =>
    rw [Matrix.mul_add, Matrix.add_mul]
    exact ih.add_right ih'
  | smul c F _ ih =>
    rw [Matrix.mul_smul, Matrix.smul_mul]
    exact ih.smul_right _

end QCode
