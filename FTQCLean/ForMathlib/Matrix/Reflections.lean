/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two commuting reflections on matrices

Two commuting self-adjoint involutions give two signs on the Hilbert–Schmidt space.
Suppose each target has equal weight on the joint `++` and `--` spaces. If the two signs
are independent after summing over an ensemble, at most half its total squared norm can
survive projection onto the targets, even with a different target for each member.
-/

open Finset
open scoped Matrix.Norms.Frobenius

namespace Matrix

variable {ι : Type*} [Fintype ι]

local notation "M" => Matrix ι ι ℂ

/-- Hilbert–Schmidt pairing in matrix notation. -/
noncomputable def hsPair (X Y : M) : ℂ := (Xᴴ * Y).trace

theorem hsPair_self (X : M) : hsPair X X = ((‖X‖ ^ 2 : ℝ) : ℂ) := by
  rw [hsPair, trace_mul_comm, ← frobenius_norm_sq_eq_trace]
  exact (Complex.ofReal_pow _ _).symm

theorem norm_hsPair_le (X Y : M) : ‖hsPair X Y‖ ≤ ‖X‖ * ‖Y‖ := by
  simpa only [hsPair, frobenius_norm_conjTranspose] using norm_trace_mul_le_frobenius_norm Xᴴ Y

theorem hsPair_add_left (X Y Z : M) : hsPair (X + Y) Z = hsPair X Z + hsPair Y Z := by
  rw [hsPair, hsPair, hsPair, conjTranspose_add, Matrix.add_mul, trace_add]

theorem hsPair_add_right (X Y Z : M) : hsPair X (Y + Z) = hsPair X Y + hsPair X Z := by
  rw [hsPair, hsPair, hsPair, Matrix.mul_add, trace_add]

theorem hsPair_neg_left (X Y : M) : hsPair (-X) Y = -hsPair X Y := by
  rw [hsPair, hsPair, conjTranspose_neg, Matrix.neg_mul, trace_neg]

theorem hsPair_neg_right (X Y : M) : hsPair X (-Y) = -hsPair X Y := by
  rw [hsPair, hsPair, Matrix.mul_neg, trace_neg]

/-- Weight of the projection of `X` onto the line spanned by `P`. For a zero target
this is zero. -/
noncomputable def lineWeight (P X : M) : ℝ := ‖hsPair P X‖ ^ 2 / ‖P‖ ^ 2

theorem lineWeight_nonneg (P X : M) : 0 ≤ lineWeight P X :=
  div_nonneg (sq_nonneg _) (sq_nonneg _)

theorem lineWeight_le (P X : M) : lineWeight P X ≤ ‖X‖ ^ 2 := by
  by_cases ht : P = 0
  · simp [lineWeight, ht]
  rw [lineWeight, div_le_iff₀ (pow_pos (norm_pos_iff.mpr ht) 2), mul_comm]
  simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (norm_hsPair_le P X) 2

theorem norm_mul_sqrt_lineWeight (P X : M) :
    ‖P‖ * Real.sqrt (lineWeight P X) = ‖hsPair P X‖ := by
  by_cases ht : P = 0
  · simp [ht, hsPair]
  apply (sq_eq_sq₀ (by positivity) (norm_nonneg _)).mp
  rw [mul_pow, Real.sq_sqrt (lineWeight_nonneg _ _), lineWeight,
    mul_div_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr ht))]

/-- Self-adjoint involution for the Hilbert–Schmidt pairing. -/
structure IsHSReflection (A : M →+ M) : Prop where
  inv : ∀ X, A (A X) = X
  adj : ∀ X Y, hsPair (A X) Y = hsPair X (A Y)

namespace IsHSReflection

variable {A B : Matrix ι ι ℂ →+ Matrix ι ι ℂ}

theorem neg (h : IsHSReflection A) : IsHSReflection (-A) where
  inv X := by simp [h.inv]
  adj X Y := by rw [AddMonoidHom.neg_apply, AddMonoidHom.neg_apply, hsPair_neg_left,
    hsPair_neg_right, h.adj]

theorem norm_act (h : IsHSReflection A) (X : M) : ‖A X‖ = ‖X‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  apply Complex.ofReal_injective
  rw [← hsPair_self, ← hsPair_self, h.adj, h.inv]

private theorem norm_pair (h : IsHSReflection A) {P : M} (hp : hsPair P (A P) = 0) :
    ‖P + A P‖ ^ 2 = 2 * ‖P‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← hsPair_self, hsPair_add_left, hsPair_add_right, hsPair_add_right, h.adj, hp,
    hsPair_self, hsPair_self, h.norm_act]
  push_cast
  ring

/-- Four times the joint positive projection. -/
noncomputable def block (A B : M →+ M) (X : M) := X + A X + (B X + A (B X))

private theorem fixed (ha : IsHSReflection A) (X : M) :
    A (block A B X) = block A B X := by
  simp only [block, map_add, ha.inv]
  abel

private theorem block_norm (ha : IsHSReflection A) (hb : IsHSReflection B)
    (hab : Function.Commute A B) (X : M) :
    ‖block A B X‖ ^ 2 =
      4 * (‖X‖ ^ 2 + (hsPair X (A X)).re + (hsPair X (B X)).re +
        (hsPair X (A (B X))).re) := by
  set Y := block A B X
  have hay : A Y = Y := ha.fixed X
  have hby : B Y = Y := by
    simp only [Y, block, map_add, ← hab X, ← hab (B X), hb.inv]
    abel
  have he : hsPair Y Y = 4 * hsPair X Y := by
    conv_lhs => lhs; rw [show Y = X + A X + (B X + A (B X)) from rfl]
    rw [hsPair_add_left, hsPair_add_left, hsPair_add_left, ha.adj, ha.adj, hay, hb.adj, hby]
    ring
  rw [hsPair_self] at he
  apply_fun Complex.re at he
  change ‖Y‖ ^ 2 = _
  rw [Complex.ofReal_re] at he
  rw [he]
  simp only [Y, block, hsPair_add_right, hsPair_self, Complex.add_re, Complex.ofReal_re,
    Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
  ring

private theorem block_pair (ha : IsHSReflection A) (P X : M) :
    hsPair (P + A P) (block A B X) = 2 * hsPair P (block A B X) := by
  rw [hsPair_add_left, ha.adj, ha.fixed, two_mul]

private theorem branch (ha : IsHSReflection A) (hb : IsHSReflection B)
    {P : M} (he : A P = B P) (ho : hsPair P (A P) = 0) (X : M) :
    32 * lineWeight P X ≤ (Real.sqrt (lineWeight (P + A P) (block A B X)) +
      Real.sqrt (lineWeight (P + (-A) P) (block (-A) (-B) X))) ^ 2 := by
  have hn := ha.norm_pair ho
  have hn' := ha.neg.norm_pair (P := P)
    (by rw [AddMonoidHom.neg_apply, hsPair_neg_right, ho, neg_zero])
  have hsame : ‖P + (-A) P‖ = ‖P + A P‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hn'.trans hn.symm)
  have hxy : hsPair P (A (B X)) = hsPair P X := by
    rw [← ha.adj, he, hb.adj, hb.inv]
  have heq : 8 * hsPair P X = hsPair (P + A P) (block A B X) +
      hsPair (P + (-A) P) (block (-A) (-B) X) := by
    rw [ha.block_pair, ha.neg.block_pair]
    simp only [block, AddMonoidHom.neg_apply, map_neg, neg_neg, hsPair_add_right,
      hsPair_neg_right, hxy]
    ring
  have hbound : 8 * ‖hsPair P X‖ ≤
      ‖P + A P‖ * (Real.sqrt (lineWeight (P + A P) (block A B X)) +
        Real.sqrt (lineWeight (P + (-A) P) (block (-A) (-B) X))) := by
    rw [← Complex.norm_ofNat 8, ← norm_mul, heq, mul_add, norm_mul_sqrt_lineWeight,
      ← hsame, norm_mul_sqrt_lineWeight]
    exact norm_add_le _ _
  by_cases hP : P = 0
  · simp [lineWeight, hP]
  have hsq := pow_le_pow_left₀ (by positivity) hbound 2
  rw [mul_pow, mul_pow, hn] at hsq
  rw [lineWeight, ← mul_div_assoc]
  apply (div_le_iff₀ (pow_pos (norm_pos_iff.mpr hP) 2)).mpr
  nlinarith only [hsq]

variable {I : Type*} [Fintype I]

/-- Sum of diagonal coefficients. No normalization of `X` is needed. -/
noncomputable def coefficient (A : M →+ M) (X : I → M) : ℂ :=
  ∑ i, hsPair (X i) (A (X i))

theorem coefficient_id (X : I → M) :
    coefficient (AddMonoidHom.id _) X = ((∑ i, ‖X i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [coefficient, AddMonoidHom.id_apply, hsPair_self, Complex.ofReal_sum]

theorem comp (ha : IsHSReflection A) (hb : IsHSReflection B) (hab : Function.Commute A B) :
    IsHSReflection (A.comp B) where
  inv X := by simp only [AddMonoidHom.comp_apply, ← hab (B X), hb.inv, ha.inv]
  adj X Y := by rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, ha.adj, hb.adj, hab Y]

/-- Sum of the real parts of the diagonal matrix coefficients on an ensemble. -/
noncomputable def moment (A : M →+ M) (X : I → M) : ℝ :=
  ∑ i, (hsPair (X i) (A (X i))).re

theorem coefficient_eq (ha : IsHSReflection A) (X : I → M) :
    coefficient A X = (moment A X : ℂ) := by
  rw [coefficient, moment, Complex.ofReal_sum]
  refine sum_congr rfl fun i _ => ?_
  symm
  apply Complex.conj_eq_iff_re.mp
  rw [← Complex.star_def, hsPair, ← Matrix.trace_conjTranspose, conjTranspose_mul,
    conjTranspose_conjTranspose]
  exact ha.adj _ _

private theorem sum_block (ha : IsHSReflection A) (hb : IsHSReflection B)
    (hab : Function.Commute A B) (X : I → M) :
    ∑ i, ‖block A B (X i)‖ ^ 2 =
      4 * ((∑ i, ‖X i‖ ^ 2) + moment A X + moment B X + moment (A.comp B) X) := by
  simp only [ha.block_norm hb hab, ← Finset.mul_sum, Finset.sum_add_distrib, moment,
    AddMonoidHom.comp_apply]

omit [Fintype ι] in
private theorem neg_commute (hab : Function.Commute A B) : Function.Commute (-A) (-B) := by
  intro X
  change (-A) ((-B) X) = (-B) ((-A) X)
  simp only [AddMonoidHom.neg_apply, map_neg, hab X]

private theorem sum_block_neg (ha : IsHSReflection A) (hb : IsHSReflection B)
    (hab : Function.Commute A B) (X : I → M) :
    ∑ i, ‖block (-A) (-B) (X i)‖ ^ 2 =
      4 * ((∑ i, ‖X i‖ ^ 2) - moment A X - moment B X + moment (A.comp B) X) := by
  rw [ha.neg.sum_block hb.neg (neg_commute hab)]
  simp only [moment, AddMonoidHom.neg_apply, AddMonoidHom.comp_apply, map_neg, neg_neg,
    hsPair_neg_right, Complex.neg_re, Finset.sum_neg_distrib, sub_eq_add_neg]

private theorem moment_comp_le (ha : IsHSReflection A) (hb : IsHSReflection B) (X : I → M) :
    moment (A.comp B) X ≤ ∑ i, ‖X i‖ ^ 2 := by
  refine Finset.sum_le_sum fun i _ => ?_
  refine (Complex.re_le_norm _).trans ((norm_hsPair_le _ _).trans ?_)
  rw [AddMonoidHom.comp_apply, ha.norm_act, hb.norm_act, sq]

/-- One binary step for repeated tests. A common bound on the two equally signed
projections improves by a factor of two on the original ensemble. The target can
depend on the index, and zero targets are allowed at any stage. -/
theorem double_bound (ha : IsHSReflection A) (hb : IsHSReflection B)
    (hab : Function.Commute A B) (P X : I → M)
    (he : ∀ i, A (P i) = B (P i)) (ho : ∀ i, hsPair (P i) (A (P i)) = 0)
    (hprod : (∑ i, ‖X i‖ ^ 2) * moment (A.comp B) X = moment A X * moment B X)
    {m : ℝ} (hm : 0 ≤ m)
    (hpos : m * (∑ i, lineWeight (P i + A (P i)) (block A B (X i))) ≤
      ∑ i, ‖block A B (X i)‖ ^ 2)
    (hneg : m * (∑ i, lineWeight (P i + (-A) (P i)) (block (-A) (-B) (X i))) ≤
      ∑ i, ‖block (-A) (-B) (X i)‖ ^ 2) :
    2 * m * (∑ i, lineWeight (P i) (X i)) ≤ ∑ i, ‖X i‖ ^ 2 := by
  let f (i : I) := Real.sqrt m * Real.sqrt (lineWeight (P i + A (P i)) (block A B (X i)))
  let g (i : I) :=
    Real.sqrt m * Real.sqrt (lineWeight (P i + (-A) (P i)) (block (-A) (-B) (X i)))
  have hf : ∑ i, f i ^ 2 ≤ ∑ i, ‖block A B (X i)‖ ^ 2 := by
    simpa only [f, mul_pow, Real.sq_sqrt hm, Real.sq_sqrt (lineWeight_nonneg _ _),
      ← Finset.mul_sum] using hpos
  have hg : ∑ i, g i ^ 2 ≤ ∑ i, ‖block (-A) (-B) (X i)‖ ^ 2 := by
    simpa only [g, mul_pow, Real.sq_sqrt hm, Real.sq_sqrt (lineWeight_nonneg _ _),
      ← Finset.mul_sum] using hneg
  rw [ha.sum_block hb hab] at hf
  rw [ha.sum_block_neg hb hab] at hg
  have hfg : (∑ i, f i * g i) ≤ 4 * ((∑ i, ‖X i‖ ^ 2) - moment (A.comp B) X) := by
    apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (sub_nonneg.mpr (ha.moment_comp_le hb X)))
    refine (Finset.sum_mul_sq_le_sq_mul_sq univ f g).trans ?_
    refine (mul_le_mul hf hg (sum_nonneg fun _ _ => sq_nonneg _)
      (le_trans (sum_nonneg fun _ _ => sq_nonneg _) hf)).trans ?_
    nlinarith only [hprod, sq_nonneg (moment A X - moment B X)]
  have h : ∑ i, m * (32 * lineWeight (P i) (X i)) ≤ ∑ i, (f i + g i) ^ 2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    dsimp only [f, g]
    rw [← mul_add, mul_pow, Real.sq_sqrt hm]
    exact mul_le_mul_of_nonneg_left (ha.branch hb (he i) (ho i) _) hm
  simp only [add_sq, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum] at h
  linarith only [hfg, h, hf, hg]

/-- Correlation of the two signs on each target, versus independence on the ensemble. -/
theorem two_mul_sum_lineWeight_le (ha : IsHSReflection A) (hb : IsHSReflection B)
    (hab : Function.Commute A B) (P X : I → M)
    (he : ∀ i, A (P i) = B (P i)) (ho : ∀ i, hsPair (P i) (A (P i)) = 0)
    (hprod : (∑ i, ‖X i‖ ^ 2) * moment (A.comp B) X = moment A X * moment B X) :
    2 * ∑ i, lineWeight (P i) (X i) ≤ ∑ i, ‖X i‖ ^ 2 := by
  simpa only [mul_one] using ha.double_bound hb hab P X he ho hprod zero_le_one
    (by rw [one_mul]; exact sum_le_sum fun _ _ => lineWeight_le _ _)
    (by rw [one_mul]; exact sum_le_sum fun _ _ => lineWeight_le _ _)

end IsHSReflection
end Matrix
