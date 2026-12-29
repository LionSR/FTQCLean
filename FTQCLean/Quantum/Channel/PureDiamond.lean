/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.DiamondNorm

/-!
# Testing a difference of channels on pure inputs

To test an arbitrary unit dyad `|u⟩⟨v|` put `u` and `v` on orthogonal reference flags.
The test input is a pure state. The off-diagonal block of its output has trace norm
at most half the full trace norm by Jordan decomposition and the positive block
estimate. The factor of two cancels against normalization of the input.
-/

open Finset Matrix
open scoped ComplexOrder MatrixOrder Kronecker

namespace IndependentNoise

variable {k l R : Type}

/-- The first reference flag. -/
def leftFlag (p : l × R) : l × (R ⊕ R) := (p.1, Sum.inl p.2)

/-- The second reference flag. -/
def rightFlag (p : l × R) : l × (R ⊕ R) := (p.1, Sum.inr p.2)

variable [Fintype l] [Fintype R] [DecidableEq l] [DecidableEq R]

/-- Two complementary coordinate selections on a Hermitian matrix give a cross block
of trace norm at most half the full trace norm. -/
theorem rectangularTraceNorm_cross_le_half {X : Matrix l l ℂ} (h : X.IsHermitian)
    (f g : R → l)
    (ht : ∀ P : Matrix l l ℂ, (P.submatrix f f).trace + (P.submatrix g g).trace = P.trace) :
    rectangularTraceNorm (X.submatrix f g) ≤ rectangularTraceNorm X / 2 := by
  have hp (P : Matrix l l ℂ) (hP : P.PosSemidef) :
      rectangularTraceNorm (P.submatrix f g) ≤ P.trace.re / 2 := by
    refine (rectangularTraceNorm_submatrix_le_half_trace_sum hP f g).trans_eq ?_
    rw [← Complex.add_re, ht]
  have hpos := hp X⁺ (nonneg_iff_posSemidef.mp (CFC.posPart_nonneg _))
  have hneg := hp X⁻ (nonneg_iff_posSemidef.mp (CFC.negPart_nonneg _))
  have hde : X⁺ - X⁻ = X := CFC.posPart_sub_negPart X (isSelfAdjoint_iff.mpr h)
  have hnorm : rectangularTraceNorm X = (X⁺).trace.re + (X⁻).trace.re := by
    rw [rectangularTraceNorm_eq_re_trace_abs,
      ← CFC.posPart_add_negPart X (isSelfAdjoint_iff.mpr h), trace_add, Complex.add_re]
  have he : X.submatrix f g = (X⁺).submatrix f g - (X⁻).submatrix f g :=
    congrArg (fun Y => Y.submatrix f g) hde.symm
  rw [hnorm, he, sub_eq_add_neg, ← neg_one_smul ℂ]
  refine (rectangularTraceNorm_add_le _ _).trans ?_
  rw [rectangularTraceNorm_smul, norm_neg, norm_one, one_mul, add_div]
  exact add_le_add hpos hneg

/-- The off-diagonal reference block estimate for signed differences of outputs. -/
theorem rectangularTraceNorm_flags_le_half {X : Matrix (l × (R ⊕ R)) (l × (R ⊕ R)) ℂ}
    (h : X.IsHermitian) :
    rectangularTraceNorm (X.submatrix leftFlag rightFlag) ≤ rectangularTraceNorm X / 2 := by
  refine rectangularTraceNorm_cross_le_half h leftFlag rightFlag fun P => ?_
  simp only [Matrix.trace, Matrix.diag_apply, submatrix_apply, Fintype.sum_prod_type,
    Fintype.sum_sum_type, leftFlag, rightFlag, sum_add_distrib]

omit [Fintype l] [Fintype R] [DecidableEq l] [DecidableEq R] in
theorem blockExt_flags (Φ : Matrix k k ℂ →ₗ[ℂ] Matrix l l ℂ)
    (X : Matrix (k × (R ⊕ R)) (k × (R ⊕ R)) ℂ) :
    (blockExt Φ _ X).submatrix leftFlag rightFlag =
      blockExt Φ R (X.submatrix leftFlag rightFlag) := rfl

variable [Fintype k]

omit [DecidableEq R] in
/-- A unit dyad is twice the off-diagonal block of a pure state. -/
theorem exists_pure_flags (u v : EuclideanSpace ℂ (k × R)) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∃ x : k × (R ⊕ R) → ℂ, star x ⬝ᵥ x = 1 ∧
      (vecMulVec x (star x)).submatrix leftFlag rightFlag =
        (2 : ℂ)⁻¹ • euclideanOuterProduct u v := by
  let r := Real.sqrt (2 : ℝ)⁻¹
  have hr : (r : ℂ) * r = 2⁻¹ := by
    rw [← Complex.ofReal_mul, ← sq, Real.sq_sqrt (by positivity)]
    simp
  let y : k × (R ⊕ R) → ℂ := fun p =>
    Sum.elim (fun i => u (p.1, i)) (fun i => v (p.1, i)) p.2
  let x := (r : ℂ) • y
  have hu' (w : EuclideanSpace ℂ (k × R)) (hw : ‖w‖ = 1) :
      star w.ofLp ⬝ᵥ w.ofLp = 1 := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
      inner_self_eq_norm_sq_to_K, hw]
    simp
  have hy : star y ⬝ᵥ y = 2 := by
    refine Eq.trans ?_ (show star u.ofLp ⬝ᵥ u.ofLp + star v.ofLp ⬝ᵥ v.ofLp = 2 by
      rw [hu' u hu, hu' v hv]
      norm_num)
    simp only [dotProduct, Fintype.sum_prod_type, Fintype.sum_sum_type, Pi.star_apply, y,
      Sum.elim_inl, Sum.elim_inr, sum_add_distrib]
  refine ⟨x, ?_, ?_⟩
  · rw [star_smul, Complex.star_def, Complex.conj_ofReal, smul_dotProduct,
      dotProduct_smul, hy, smul_eq_mul, smul_eq_mul, ← mul_assoc, hr]
    norm_num
  · ext p q
    simp only [submatrix_apply, vecMulVec_apply, x, Pi.star_apply, Pi.smul_apply, smul_eq_mul,
      star_mul, Complex.star_def, Complex.conj_ofReal, y, leftFlag, rightFlag, Sum.elim_inl,
      Sum.elim_inr, Matrix.smul_apply, euclideanOuterProduct, ← hr]
    ring

/-- To bound the half-diamond distance between two completely positive maps, test on
pure inputs with a reference of twice the input dimension. No factor is lost. -/
theorem half_diamondNorm_le_of_pure [DecidableEq k] {E F : KrausFamily k l} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x : k × (k ⊕ k) → ℂ, star x ⬝ᵥ x = 1 →
      traceDistance (blockExt E.map _ (vecMulVec x (star x)))
        (blockExt F.map _ (vecMulVec x (star x))) ≤ c) :
    diamondNorm (E.map - F.map) / 2 ≤ c := by
  classical
  rw [div_le_iff₀ zero_lt_two]
  refine diamondNorm_le (mul_nonneg hc zero_le_two) ?_
  refine (rectangularTraceNorm_map_le_mul_iff_unit_dyads
    (blockExtLin (E.map - F.map) k) _).mpr ?_
  intro u v hu hv
  obtain ⟨x, hx, he⟩ := exists_pure_flags u v hu hv
  have hbound := h x hx
  have hp := posSemidef_vecMulVec_self_star x
  have hH := (posSemidef_blockExt E hp).isHermitian.sub (posSemidef_blockExt F hp).isHermitian
  rw [traceDistance, ← rectangularTraceNorm_eq_re_trace_abs, ← blockExt_sub_map] at hbound
  rw [← blockExt_sub_map] at hH
  have hz := (rectangularTraceNorm_flags_le_half hH).trans hbound
  rw [blockExt_flags, he, ← blockExtLin_apply, map_smul, rectangularTraceNorm_smul, norm_inv,
    Complex.norm_ofNat] at hz
  linarith

end IndependentNoise
