/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Algebra.EndpointInterpolation
import FTQCLean.Quantum.Register.Dicke
import FTQCLean.Quantum.Code.Overlap.ProductOverlap
import FTQCLean.Quantum.Code.Conditions

/-!
# Interpolating a qubit from separated Dicke weights

Choose `d` nonzero weights, all at least `d` and mutually separated
by at least `d`. Extrapolate polynomial evaluation at weight zero from
these nodes. The resulting signed relation on `d+1` weights annihilates
all observables of support less than `d`. Its two signs give the
probability distributions of a logical zero and one. Their disjoint
supports remove the cross terms in the error detection conditions.

This specializes the polynomial mechanism of Ouyang
(arXiv:1604.07925, Theorem 5.1) to binary interpolation. The reciprocal
positive mass gives the exact success probability of preparing the
code by doing nothing to the vacuum.
-/

open Finset Lagrange Matrix Module Polynomial

namespace Dicke

variable {α ι : Type*} [Fintype α] [DecidableEq α]

/-- Add a vacuum level to a family of nonzero weights. -/
def levels (w : α → ℕ) : Option α → ℕ
  | none => 0
  | some i => w i

/-- A qubit code on `d+1` Dicke spheres uses `d` positive weights
with spacing at least `d` from one another and from the origin. -/
structure Separated (w : α → ℕ) (n : ℕ) : Prop where
  lower : ∀ i, Fintype.card α ≤ w i
  upper : ∀ i, w i ≤ n
  apart : ∀ i j, i ≠ j →
    w i + Fintype.card α ≤ w j ∨ w j + Fintype.card α ≤ w i

variable {w : α → ℕ} {n : ℕ}

omit [DecidableEq α] in
theorem Separated.gap (hw : Separated w n) {i j : Option α} (h : i ≠ j) :
    levels w i + Fintype.card α ≤ levels w j ∨
    levels w j + Fintype.card α ≤ levels w i := by
  match i, j with
  | none, none => exact (h rfl).elim
  | none, some j => exact Or.inl (by simpa [levels] using hw.lower j)
  | some i, none => exact Or.inr (by simpa [levels] using hw.lower i)
  | some i, some j => exact hw.apart i j (fun e => h (congrArg some e))

omit [DecidableEq α] in
theorem Separated.injective (hw : Separated w n) : Function.Injective w := by
  intro i j e
  have hpos : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨i⟩
  by_contra h
  have := hw.apart i j h
  omega

private noncomputable def nodes (w : α → ℕ) : α → ℝ := fun i => w i

private noncomputable def mass (w : α → ℕ) (b : Bool) : Option α → ℝ
  | none => if b then 0 else 1
  | some i => if b then max (atZero (nodes w) i) 0 else max (-atZero (nodes w) i) 0

private theorem mass_nonneg (w : α → ℕ) (b : Bool) (i : Option α) :
    0 ≤ mass w b i := by
  cases i <;> cases b <;> simp [mass]

private theorem disjoint_mass (w : α → ℕ) (i : Option α) :
    mass w true i = 0 ∨ mass w false i = 0 := by
  cases i with
  | none => exact .inl rfl
  | some i =>
    rcases le_total 0 (atZero (nodes w) i) with h | h
    · exact .inr (max_eq_right (neg_nonpos.mpr h))
    · exact .inl (max_eq_right h)

private theorem balanced (hw : Separated w n) (p : Polynomial ℂ)
    (hp : p.natDegree < Fintype.card α) :
    ∑ i, (mass w true i : ℂ) * p.eval (levels w i : ℂ) =
    ∑ i, (mass w false i : ℂ) * p.eval (levels w i : ℂ) := by
  have hin : Function.Injective (fun i => ((nodes w i : ℝ) : ℂ)) :=
    Complex.ofReal_injective.comp (Nat.cast_injective.comp hw.injective)
  have he := eval_zero_eq_sum hin hp
  simp only [nodes, Complex.ofReal_natCast] at he
  have ha (i : α) : atZero (fun a => (w a : ℂ)) i = ((atZero (nodes w) i : ℝ) : ℂ) := by
    rw [complex_atZero]
    simp only [nodes, Complex.ofReal_natCast]
  rw [Fintype.sum_option, Fintype.sum_option]
  simp only [levels, mass, ↓reduceIte, Bool.false_eq_true, Complex.ofReal_zero,
    zero_mul, zero_add, Complex.ofReal_one, one_mul, Nat.cast_zero]
  rw [he, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← add_mul, ha, ← Complex.ofReal_add]
  rcases le_total 0 (atZero (nodes w) i) with ha | ha
  · rw [max_eq_left ha, max_eq_right (neg_nonpos.mpr ha), add_zero]
  · rw [max_eq_right ha, max_eq_left (neg_nonneg.mpr ha), add_neg_cancel]

private noncomputable def mixing (w : α → ℕ) : Matrix (Option α) Bool ℂ :=
  Matrix.of fun i b => (Real.sqrt (mass w b i / endpointMass (nodes w)) : ℂ)

private theorem mixing_apply (w : α → ℕ) (i : Option α) (b c : Bool) :
    star (mixing w i b) * mixing w i c =
      if b = c then ((mass w b i / endpointMass (nodes w) : ℝ) : ℂ) else 0 := by
  by_cases h : b = c
  · subst c
    have hm : 0 ≤ endpointMass (nodes w) := sum_nonneg fun _ _ => le_max_right _ _
    simp only [mixing, Matrix.of_apply, Complex.star_def, Complex.conj_ofReal, ↓reduceIte,
      ← Complex.ofReal_mul, Real.mul_self_sqrt (div_nonneg (mass_nonneg _ _ _) hm)]
  · rcases disjoint_mass w i with he | he <;> cases b <;> cases c <;>
      simp_all [mixing]

private theorem mixing_compress (v : Option α → ℂ)
    (hv : ∑ i, (mass w true i : ℂ) * v i = ∑ i, (mass w false i : ℂ) * v i) :
    (mixing w)ᴴ * diagonal v * mixing w =
      ((∑ i, (mass w true i : ℂ) * v i) / endpointMass (nodes w)) •
        (1 : Matrix Bool Bool ℂ) := by
  ext b c
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, sum_div]
  simp only [Matrix.mul_diagonal, conjTranspose_apply]
  by_cases h : b = c
  · subst c
    rw [ite_eq_left rfl, mul_one, ← sum_div]
    have e : ∑ i, (mass w true i : ℂ) * v i =
        ∑ i, (mass w b i : ℂ) * v i := by
      cases b
      · exact hv
      · rfl
    rw [e, sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_right_comm, mixing_apply, ite_eq_left rfl, Complex.ofReal_div, div_mul_eq_mul_div]
  · rw [ite_eq_right h, mul_zero]
    exact sum_eq_zero fun i _ => by rw [mul_right_comm, mixing_apply, ite_eq_right h, zero_mul]

variable [Nonempty α]

private theorem mixing_isometry (hw : Separated w n) :
    (mixing w)ᴴ * mixing w = 1 := by
  have he := balanced hw 1 (by simp [Fintype.card_pos])
  have hmass : ∑ i, mass w true i = endpointMass (nodes w) := by
    simp [Fintype.sum_option, mass, endpointMass]
  have hin : Function.Injective (nodes w) := Nat.cast_injective.comp hw.injective
  have hp := zero_lt_one.trans_le (one_le_endpointMass hin)
  have hh := mixing_compress (fun _ => 1) (w := w) (by simpa using he)
  simpa [← Complex.ofReal_sum, hmass, hp.ne'] using hh

variable [Fintype ι] [DecidableEq ι]

/-- Isometry from one logical qubit into the two signed parts of
the interpolation relation. -/
noncomputable def encoder (ι : Type*) [Fintype ι] [DecidableEq ι] (w : α → ℕ) :
    Matrix (ι → F2) Bool ℂ :=
  table ι (levels w) * mixing w

omit [Nonempty α] in
private theorem table_compress (hw : Separated w (Fintype.card ι)) {S : Finset ι}
    (hs : S.card < Fintype.card α) {E : Matrix (ι → F2) (ι → F2) ℂ} (he : E.IsSupportedOn S) :
    ∃ p : Polynomial ℂ, p.natDegree < Fintype.card α ∧
      (table ι (levels w))ᴴ * E * table ι (levels w) =
        diagonal fun i => p.eval (levels w i : ℂ) := by
  obtain ⟨p, hp, ep⟩ := exists_polynomial (α := Option α) he
  refine ⟨p, hp.trans_lt hs, ?_⟩
  ext i j
  by_cases hij : i = j
  · subst j
    rw [diagonal_apply_eq]
    apply ep
    cases i with
    | none => exact Nat.zero_le _
    | some a => exact hw.upper a
  · rw [diagonal_apply_ne _ hij]
    have := hw.gap hij
    exact entry_zero he (by omega)

theorem Separated.isometry (hw : Separated w (Fintype.card ι)) :
    (encoder ι w)ᴴ * encoder ι w = 1 := by
  let D := table ι (levels w)
  have ht : Dᴴ * D = 1 := by
    ext i j
    by_cases hij : i = j
    · subst j
      rw [Matrix.one_apply_eq]
      apply entry_self
      cases i with
      | none => exact Nat.zero_le _
      | some a => exact hw.upper a
    · rw [Matrix.one_apply_ne hij, ← Matrix.mul_one Dᴴ]
      have := hw.gap hij
      have hp := Fintype.card_pos (α := α)
      exact entry_zero (isSupportedOn_one (X := fun _ => F2) (∅ : Finset ι))
        (by rw [card_empty]; omega)
  change (D * mixing w)ᴴ * (D * mixing w) = 1
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Dᴴ, ht, Matrix.one_mul,
    mixing_isometry hw]

/-- The range of the interpolation encoder. -/
noncomputable def code (ι : Type*) [Fintype ι] [DecidableEq ι] (w : α → ℕ) :
    QCode (ι → F2) :=
  LinearMap.range (encoder ι w).mulVecLin

theorem Separated.finrank_code (hw : Separated w (Fintype.card ι)) :
    finrank ℂ (code ι w) = 2 := by
  rw [code, Matrix.finrank_range_mulVecLin_of_isometry hw.isometry, Fintype.card_bool]

theorem Separated.distGE (hw : Separated w (Fintype.card ι)) :
    (code ι w).DistGE (Fintype.card α) := by
  intro S hs E he
  obtain ⟨p, hp, ep⟩ := table_compress hw hs (show E.IsSupportedOn S from he)
  apply (QCode.mem_detectable_range_iff hw.isometry).2
  unfold encoder
  rw [conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc _ E,
    ← Matrix.mul_assoc _ (table ι (levels w)), ep, ← Matrix.mul_assoc]
  exact ⟨_, mixing_compress _ (balanced hw p hp)⟩

/-- The exact probability that the all-zero input passes the code
test. The denominator is optimal on these weights. -/
theorem Separated.basisOverlap_zero (hw : Separated w (Fintype.card ι)) :
    (code ι w).basisOverlap 0 = (endpointMass (fun i => (w i : ℝ)))⁻¹ := by
  have he (b : Bool) : encoder ι w 0 b = mixing w none b := by
    rw [encoder, Matrix.mul_apply, Fintype.sum_option, table_zero]
    have hh (i : α) : levels w (some i) ≠ 0 :=
      (Fintype.card_pos.trans_le (hw.lower i)).ne'
    simp [table_zero, hh, show levels w none = 0 from rfl]
  rw [QCode.basisOverlap, Submodule.projMatrix_eq_mul_conjTranspose hw.isometry
    (show LinearMap.range (encoder ι w).mulVecLin = code ι w from rfl), Matrix.mul_apply,
    Fintype.sum_bool]
  simp only [conjTranspose_apply, he]
  rw [mul_comm (mixing w none true), mul_comm (mixing w none false), mixing_apply,
    mixing_apply]
  simp [mass]
  rfl

omit [Nonempty α] in
/-- Every nonzero amplitude of every logical state lies on one
of the specified spheres. -/
theorem weight_mem {v : (ι → F2) → ℂ} (hv : v ∈ code ι w)
    {x : ι → F2} (hx : v x ≠ 0) :
    x = 0 ∨ ∃ i, hammingNorm x = w i := by
  obtain ⟨u, rfl⟩ := hv
  by_contra! hn
  have hh (i : Option α) : table ι (levels w) x i = 0 := by
    cases i with
    | none => simp [table, levels, hn.1]
    | some i => simp [table, levels, hn.2 i]
  exact hx (by simp [encoder, hh, Matrix.mulVec, dotProduct])

end Dicke
