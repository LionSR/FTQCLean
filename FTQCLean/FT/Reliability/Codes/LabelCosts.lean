/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Tactic.Linarith

/-!
# Decoding in a prescribed eigenspace

We compare a column of the positive square root of the received Gram
matrix with an ideal column. For erasures, the columns for different
message labels with the same missing word stay in different summands
after taking the square root.
-/

open Matrix
open scoped MatrixOrder ComplexOrder

namespace Reliability.LabelCosts

noncomputable section

variable {ι J : Type*} [Fintype ι]

/-- Squared Euclidean norm of column i. -/
def energy (A : Matrix ι ι ℂ) (i : ι) : ℝ := ((Aᴴ * A) i i).re

theorem energy_nonneg (A : Matrix ι ι ℂ) (i : ι) : 0 ≤ energy A i :=
  (Complex.nonneg_iff.mp ((posSemidef_conjTranspose_mul_self A).diag_nonneg (i := i))).1

section

variable [DecidableEq ι]

/-- The diagonal of the two cross terms is nonnegative. -/
theorem sylvester (S X : Matrix ι ι ℂ) (hs : S.PosSemidef)
    (b : ι → ℝ) (i : ι) (hi : 0 ≤ b i) :
    (b i) ^ 2 * energy X i ≤
      energy (S * X + X * diagonal (fun j ↦ (b j : ℂ))) i := by
  let D := diagonal (fun j ↦ (b j : ℂ))
  have hd : Dᴴ = D := by simp [D]
  have hx := (Complex.nonneg_iff.mp
    ((hs.conjTranspose_mul_mul_same X).diag_nonneg (i := i))).1
  have he := energy_nonneg (S * X) i
  have hy : (S * X + X * D)ᴴ * (S * X + X * D) =
      (S * X)ᴴ * (S * X) + Xᴴ * S * X * D +
        (D * (Xᴴ * S * X) + D * (Xᴴ * X) * D) := by
    rw [conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      conjTranspose_mul, conjTranspose_mul, hd, hs.isHermitian.eq]
    simp only [Matrix.mul_assoc]
  change _ ≤ (((S * X + X * D)ᴴ * (S * X + X * D)) i i).re
  rw [hy]
  simp only [D, Matrix.add_apply, diagonal_mul, mul_diagonal, Complex.add_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero]
  unfold energy at he ⊢
  linarith only [he, mul_nonneg hi hx]

/-- Taking square roots costs the reciprocal of the ideal amplitude on
this column, without any dependence on the number of columns. -/
theorem sqrt_column (A : Matrix ι ι ℂ) (ha : A.PosSemidef)
    (b : ι → ℝ) (i : ι) (hi : 0 ≤ b i) :
    (b i) ^ 2 * energy (CFC.sqrt A - diagonal (fun j ↦ (b j : ℂ))) i ≤
      energy (A - diagonal (fun j ↦ ((b j : ℂ) ^ 2))) i := by
  have h := sylvester (CFC.sqrt A) (CFC.sqrt A - diagonal (fun j ↦ (b j : ℂ)))
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)) b i hi
  rw [Matrix.mul_sub, Matrix.sub_mul, CFC.sqrt_mul_sqrt_self _ ha.nonneg,
    sub_add_sub_cancel, diagonal_mul_diagonal] at h
  simpa only [sq] using h

end

open scoped Classical in
/-- Taking the positive square root respects any decomposition by labels. -/
theorem sqrt_blocks (A : Matrix ι ι ℂ) (L : ι → J)
    (h : ∀ i j, L i ≠ L j → A i j = 0) {i j : ι} (hij : L i ≠ L j) :
    CFC.sqrt A i j = 0 := by
  classical
  let d (k : ι) : ℂ := if L k = L i then 1 else 0
  have hc : Commute A (diagonal d) := by
    change A * diagonal d = diagonal d * A
    ext a b
    rw [mul_diagonal, diagonal_mul]
    by_cases hab : L a = L b
    · simp [d, hab, mul_comm]
    simp [h a b hab]
  have he : CFC.sqrt A * diagonal d = diagonal d * CFC.sqrt A := by
    rw [CFC.sqrt_eq_cfc]
    exact (hc.cfc_nnreal NNReal.sqrt).eq
  have hval := congrArg (fun M : Matrix ι ι ℂ ↦ M i j) he
  simpa [d, diagonal_mul, mul_diagonal, Ne.symm hij] using hval.symm

section Erasure

variable {U Z E G : Type*} [Fintype U] [Fintype Z] [Fintype E] [AddCommGroup G]

/-- The row sums of physical labels and the sums on erased sites determine
the message whenever the corresponding entry is nonzero. -/
def compatible (A : Matrix U (Z × E) ℂ) (f : U → G) (g : E → G) (L : Z → G) : Prop :=
  ∀ u z e, A u (z, e) ≠ 0 → f u + g e = L z

omit [Fintype Z] [Fintype E] in
theorem gram_blocks {A : Matrix U (Z × E) ℂ} {f : U → G} {g : E → G} {L : Z → G}
    (h : compatible A f g L) (i j : Z × E) (hij : L i.1 - g i.2 ≠ L j.1 - g j.2) :
    (Aᴴ * A) i j = 0 := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro u _
  by_cases hi : A u i = 0
  · simp [hi]
  by_cases hj : A u j = 0
  · simp [hj]
  exfalso
  exact hij (by rw [← h u i.1 i.2 hi, ← h u j.1 j.2 hj, add_sub_cancel_right,
    add_sub_cancel_right])

open scoped Classical in
/-- At fixed erased word, extracting the polar factor cannot mix messages. -/
theorem distinct {A : Matrix U (Z × E) ℂ} {f : U → G} {g : E → G} {L : Z → G}
    (h : compatible A f g L) (hl : Function.Injective L) {x y : Z} (hxy : x ≠ y)
    (e : E) : CFC.sqrt (Aᴴ * A) (x, e) (y, e) = 0 :=
  sqrt_blocks _ (fun i : Z × E ↦ L i.1 - g i.2) (gram_blocks h)
    (fun h' ↦ hxy (hl (sub_left_injective h')))


open scoped Classical in
/-- Each column of the polar decoder has squared distance from its
basis vector at most the corresponding squared Gram error. -/
theorem erasure_column (A : Matrix U (Z × E) ℂ) (i : Z × E) :
    energy (CFC.sqrt (Aᴴ * A) - 1) i ≤ energy (Aᴴ * A - 1) i := by
  have h := sqrt_column _ (posSemidef_conjTranspose_mul_self A)
    (fun _ ↦ 1) i zero_le_one
  simpa only [one_pow, Complex.ofReal_one, diagonal_one, one_mul] using h

/-- The selected bit of a residue together with a fair choice of parity
is exactly the information in the pivot shift. -/
theorem bit_test : ∀ (a b w : Fin 2),
    let r : ZMod 4 := 2 * (a.val : ZMod 4) + (b.val : ZMod 4)
    let shift : ZMod 4 := (w.val : ZMod 4) - r
    shift.val / 2 =
      if shift.val % 2 = 0 then a.val else (a + b).val := by
  decide +kernel


end Erasure


end

end Reliability.LabelCosts
