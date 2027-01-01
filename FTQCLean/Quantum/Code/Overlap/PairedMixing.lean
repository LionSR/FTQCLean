/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Overlap.PairedWeights

/-!
# Mixing paired levels

The two columns have separate supports. A pair carries opposite
logical labels, with equal populations and a prescribed sign for
the product of the amplitudes. An isolated level carries one label,
determined by the sign of the moment correction.
-/

open Finset Matrix

namespace Dicke.Paired

variable {α : Type*}

noncomputable def singletonMass (q : ℝ) (b : Bool) : ℝ :=
  max (if b then -q else q) 0

theorem singletonMass_sub (q : ℝ) : singletonMass q false - singletonMass q true = q := by
  rcases le_total 0 q with h | h
  · simp [singletonMass, max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
  · simp [singletonMass, max_eq_right h, max_eq_left (neg_nonneg.mpr h)]

private noncomputable def singleAmp (q : ℝ) (b : Bool) : ℂ :=
  Real.sqrt (singletonMass q b)

private noncomputable def pairAmp (l u : ℝ) (b : Bool) : ℂ :=
  if b ∧ l < 0 then -(Real.sqrt (|l| * u) : ℂ) else Real.sqrt (|l| * u)

private theorem singleAmp_mul (q : ℝ) (b e : Bool) :
    star (singleAmp q b) * singleAmp q e =
      if b = e then (singletonMass q b : ℂ) else 0 := by
  by_cases h : b = e
  · subst e
    have hp : 0 ≤ singletonMass q b := le_max_right _ _
    simp [singleAmp, ← Complex.ofReal_mul, Real.mul_self_sqrt hp]
  · rcases le_total 0 q with hq | hq
    · have hz : singleAmp q true = 0 := by
        simp [singleAmp, singletonMass, max_eq_right (neg_nonpos.mpr hq)]
      cases b <;> cases e <;> simp_all
    · have hz : singleAmp q false = 0 := by
        simp [singleAmp, singletonMass, max_eq_right hq]
      cases b <;> cases e <;> simp_all

private theorem pairAmp_mul (l u : ℝ) (hu : 0 ≤ u) (b e : Bool) :
    star (pairAmp l u b) * pairAmp l u e =
      if b = e then ((|l| * u : ℝ) : ℂ) else ((l * u : ℝ) : ℂ) := by
  have he : (Real.sqrt (|l| * u) : ℂ) * Real.sqrt (|l| * u) = ((|l| * u : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
  by_cases h : l < 0
  · cases b <;> cases e <;>
      simp only [pairAmp, h, Bool.false_eq_true, false_and, true_and, ↓reduceIte,
        Bool.true_eq_false, Complex.star_def, map_neg, Complex.conj_ofReal, neg_mul, mul_neg,
        neg_neg, he] <;> simp [abs_of_neg h]
  · cases b <;> cases e <;>
      simp only [pairAmp, h, and_false, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
        Complex.star_def, Complex.conj_ofReal, he] <;> simp [abs_of_nonneg (not_lt.mp h)]

/-- The row indexed by `none` carries the correction. The rows indexed
by `some false` and `some true` carry the two parts of the pair. -/
noncomputable def mix (l u q : α → ℝ) : Matrix (α × Option Bool) Bool ℂ :=
  Matrix.of fun (i, j) b => match j with
    | none => singleAmp (q i) b
    | some e => if e = b then pairAmp (l i) (u i) b else 0

theorem mix_origin {l u : α → ℝ} (q : α → ℝ) {o : α} (h : |l o| * u o = 1)
    (b : Bool) : mix l u q (o, some false) b = if b then 0 else 1 := by
  cases b <;> simp only [mix, Matrix.of_apply, pairAmp, Bool.false_eq_true, false_and,
    ↓reduceIte, h, Real.sqrt_one, Complex.ofReal_one]

variable [Fintype α] {M : Matrix (α × Option Bool) (α × Option Bool) ℂ}

private theorem left_apply (l u q : α → ℝ)
    (h : ∀ i j, i ≠ j → ∀ b e, M (i, b) (j, e) = 0) (b : Bool) (i : α) (j : Option Bool) :
    ((mix l u q)ᴴ * M) b (i, j) =
      star (singleAmp (q i) b) * M (i, none) (i, j) +
      star (pairAmp (l i) (u i) b) * M (i, some b) (i, j) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, sum_eq_single i, Fintype.sum_option]
  · simp [conjTranspose_apply, mix, apply_ite, ite_mul]
  · intro k _ hk
    exact sum_eq_zero fun e _ => by rw [h _ _ hk e j, mul_zero]
  · simp

/-- Compression of a matrix with the pair and singleton sparsity
pattern. No restriction is imposed within each two-by-two block. -/
theorem mix_apply (l u q : α → ℝ) (hu : ∀ i, 0 ≤ u i)
    (h : ∀ i j, i ≠ j → ∀ b e, M (i, b) (j, e) = 0)
    (h₁ : ∀ i b, M (i, some b) (i, none) = 0)
    (h₂ : ∀ i b, M (i, none) (i, some b) = 0) (b e : Bool) :
    ((mix l u q)ᴴ * M * mix l u q) b e =
      ∑ i, ((if b = e then (singletonMass (q i) b : ℂ) else 0) * M (i, none) (i, none) +
        (if b = e then ((|l i| * u i : ℝ) : ℂ) else ((l i * u i : ℝ) : ℂ)) *
          M (i, some b) (i, some e)) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_option]
  have he : (∑ j : Bool, ((mix l u q)ᴴ * M) b (i, some j) * mix l u q (i, some j) e) =
      ((mix l u q)ᴴ * M) b (i, some e) * pairAmp (l i) (u i) e := by
    simp [mix, mul_ite]
  rw [he, left_apply l u q h, left_apply l u q h, h₁, h₂, mul_zero, add_zero, mul_zero,
    zero_add, mul_right_comm, mul_right_comm _ (M (i, some b) (i, some e)), pairAmp_mul _ _ (hu i)]
  rw [show mix l u q (i, none) e = singleAmp (q i) e from rfl, singleAmp_mul]

end Dicke.Paired
