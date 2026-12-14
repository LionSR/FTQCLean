/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.DiamondBounds
import QICLean.Analysis.TraceNorm.UnitDyadTesting
import QICLean.Analysis.FunctionalCalculus.MatrixPolar
import QICLean.Analysis.Norm.KroneckerNormExact
import QICLean.Analysis.Norm.ContractionChain
import QICLean.Analysis.Norm.MatrixL2Contraction
import QICLean.Channel.Dilation.KrausFamilyTraceNorm
import QICLean.Analysis.TraceNorm.SubmatrixTraceNorm

/-!
# The diamond norm

The diamond norm (completely bounded trace norm) of a linear map `Φ` on matrices,
`‖Φ‖_◇ = sup {‖(Φ ⊗ id)(Y)‖₁ : ‖Y‖₁ ≤ 1}`, is the distance between channels used throughout
Gottesman's book (Section 1.3.4 and onwards: `‖E_i - I‖_◇ < ε`). QICLean has the trace norm
`Matrix.rectangularTraceNorm` on arbitrary finite index types but no diamond norm. Here
`Φ ⊗ id_R` is `IndependentNoise.blockExt Φ R` of `FTQCLean.Quantum.Channel.DiamondBounds`, and
the diamond norm is defined with a reference system of the input dimension. The main structural
fact is that no larger reference system gives a larger value: every matrix is a combination of
unit dyads `|u⟩⟨v|` with weights adding up to its trace norm, and the polar decomposition writes
a vector `u` of the system and any reference system as `(1 ⊗ W) u'` with `W` a contraction and
`u'` a vector of the system and a copy of it of the same norm.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Section 1.3.4 (Theorem 1.1, Lemma 1.3), Section 2.4.5 (Theorem 2.6); A. Kitaev, A. Shen,
M. Vyalyi, *Classical and Quantum Computation*, Section 11.

## Main definitions

* `IndependentNoise.blockExtLin Φ R`: `Φ ⊗ id_R` as a linear map.
* `IndependentNoise.sandwich A B`: the map `X ↦ A X Bᴴ`.
* `IndependentNoise.diamondNorm Φ`: the diamond norm, with a reference system of the input
  dimension; `IndependentNoise.inducedTraceNorm Φ`: the trace norm induced on `Φ`.
* `KrausFamily.ampl K R`: the Kraus family `K ⊗ 1_R`.
* `IndependentNoise.reindexConj`: a map conjugated by relabellings of the bases.
* `IndependentNoise.piMap Φ`: the tensor product `⨂ i, Φ i` of maps on the sites of a register,
  and `IndependentNoise.piMapMultilinear`, the same as a multilinear map.

## Main statements

* `rectangularTraceNorm_blockExt_le`: **a reference system of the input dimension suffices**:
  `‖(Φ ⊗ id_R)(Y)‖₁ ≤ ‖Φ‖_◇ ‖Y‖₁` for every finite reference system `R`;
  `diamondNorm_le_of_ref`, `diamondNorm_eq_iSup_ref`: monotonicity in the reference system.
* `rectangularTraceNorm_map_le`, `inducedTraceNorm_le_diamondNorm`: the diamond norm dominates
  the induced trace norm.
* `diamondNorm_nonneg`, `diamondNorm_zero`, `diamondNorm_add_le`, `diamondNorm_smul`,
  `diamondNorm_neg`, `diamondNorm_eq_zero_iff`, `diamondNorm_sum_le`: it is a norm.
* `diamondNorm_comp_le`: submultiplicativity under composition.
* `diamondNorm_id`, `diamondNorm_map_le_one`, `diamondNorm_map_eq_one`: the identity and every
  quantum channel have diamond norm one; `diamondNorm_map_sub_map_le_two`: two channels are at
  distance at most two.
* `diamondNorm_sandwich_le`, `diamondNorm_map_le_sum`: `‖X ↦ A X Bᴴ‖_◇ ≤ ‖A‖ ‖B‖` and
  `‖ρ ↦ ∑ Kᵢ ρ Kᵢᴴ‖_◇ ≤ ∑ ‖Kᵢ‖²` (operator norms).
* `diamondNorm_blockExtLin_le`: `‖Φ ⊗ id_R‖_◇ ≤ ‖Φ‖_◇`; `diamondNorm_reindexConj_le`.
* `map_pi_eq_piMap`: the map of an independent channel is the tensor product of the maps;
  `piMap_piKron`, `piMap_comp`, `piMap_id`.
* `diamondNorm_piMap_ite_le`, `diamondNorm_piMap_le`: **submultiplicativity under tensor
  products**, `‖⨂ i, Φ i‖_◇ ≤ ∏ i, ‖Φ i‖_◇`, as used in eq. (2.50) of the book.
-/

open Matrix
open scoped Kronecker Matrix.Norms.L2Operator

namespace IndependentNoise

/-! ### `Φ ⊗ id_R` as a linear map -/

section BlockExtAlgebra

variable {k l m R S : Type}

theorem blockExt_apply (Φ : Matrix k k ℂ →ₗ[ℂ] Matrix l l ℂ) (Y : Matrix (k × R) (k × R) ℂ)
    (p q : l × R) : blockExt Φ R Y p q = Φ (blk Y p.2 q.2) p.1 q.1 :=
  rfl

theorem blk_add (Y Z : Matrix (k × R) (k × R) ℂ) (r r' : R) :
    blk (Y + Z) r r' = blk Y r r' + blk Z r r' := by
  ext a b
  rfl

theorem blk_smul (c : ℂ) (Y : Matrix (k × R) (k × R) ℂ) (r r' : R) :
    blk (c • Y) r r' = c • blk Y r r' := by
  ext a b
  rfl

/-- `Φ ⊗ id_R` as a linear map on the matrices of the system and the reference system. -/
def blockExtLin (Φ : Matrix k k ℂ →ₗ[ℂ] Matrix l l ℂ) (R : Type) :
    Matrix (k × R) (k × R) ℂ →ₗ[ℂ] Matrix (l × R) (l × R) ℂ where
  toFun := blockExt Φ R
  map_add' Y Z := by
    ext p q
    simp [blockExt_apply, blk_add]
  map_smul' c Y := by
    ext p q
    simp [blockExt_apply, blk_smul]

@[simp]
theorem blockExtLin_apply (Φ : Matrix k k ℂ →ₗ[ℂ] Matrix l l ℂ) (Y : Matrix (k × R) (k × R) ℂ) :
    blockExtLin Φ R Y = blockExt Φ R Y :=
  rfl

@[simp]
theorem blockExt_id (Y : Matrix (k × R) (k × R) ℂ) : blockExt LinearMap.id R Y = Y := by
  ext p q
  rfl

theorem blockExt_smul_map (c : ℂ) (Φ : Matrix k k ℂ →ₗ[ℂ] Matrix l l ℂ)
    (Y : Matrix (k × R) (k × R) ℂ) : blockExt (c • Φ) R Y = c • blockExt Φ R Y := by
  ext p q
  simp [blockExt_apply]

theorem blockExt_neg_map (Φ : Matrix k k ℂ →ₗ[ℂ] Matrix l l ℂ) (Y : Matrix (k × R) (k × R) ℂ) :
    blockExt (-Φ) R Y = -blockExt Φ R Y := by
  ext p q
  simp [blockExt_apply]

theorem blockExt_sub_map (Φ Ψ : Matrix k k ℂ →ₗ[ℂ] Matrix l l ℂ)
    (Y : Matrix (k × R) (k × R) ℂ) : blockExt (Φ - Ψ) R Y = blockExt Φ R Y - blockExt Ψ R Y := by
  ext p q
  simp [blockExt_apply]

@[simp]
theorem blockExt_zero_map (Y : Matrix (k × R) (k × R) ℂ) :
    blockExt (0 : Matrix k k ℂ →ₗ[ℂ] Matrix l l ℂ) R Y = 0 := by
  ext p q
  simp [blockExt_apply]

theorem blockExt_sum_map {ι : Type*} (s : Finset ι) (Φ : ι → Matrix k k ℂ →ₗ[ℂ] Matrix l l ℂ)
    (Y : Matrix (k × R) (k × R) ℂ) :
    blockExt (∑ i ∈ s, Φ i) R Y = ∑ i ∈ s, blockExt (Φ i) R Y := by
  ext p q
  simp [blockExt_apply, Matrix.sum_apply, LinearMap.sum_apply]

private theorem conj_ite_zero (p : Prop) [Decidable p] (a : ℂ) :
    star (if p then a else 0) = if p then star a else 0 := by
  split_ifs <;> simp

variable [Fintype k]

/-- The map `X ↦ A X Bᴴ`. -/
def sandwich (A B : Matrix l k ℂ) : Matrix k k ℂ →ₗ[ℂ] Matrix l l ℂ where
  toFun X := A * X * Bᴴ
  map_add' X Y := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp

@[simp]
theorem sandwich_apply (A B : Matrix l k ℂ) (X : Matrix k k ℂ) : sandwich A B X = A * X * Bᴴ :=
  rfl

/-- `(X ↦ A X Bᴴ) ⊗ id_R` is `Y ↦ (A ⊗ 1) Y (B ⊗ 1)ᴴ`. -/
theorem blockExt_sandwich [Fintype R] [DecidableEq R] (A B : Matrix l k ℂ)
    (Y : Matrix (k × R) (k × R) ℂ) :
    blockExt (sandwich A B) R Y =
      (A ⊗ₖ (1 : Matrix R R ℂ)) * Y * (B ⊗ₖ (1 : Matrix R R ℂ))ᴴ := by
  ext ⟨a, r⟩ ⟨b, r'⟩
  simp only [blockExt_apply, sandwich_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, blk,
    Matrix.of_apply]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, conj_ite_zero]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single r' (fun s _ hs => by simp [Ne.symm hs]) (by simp)]
  simp

/-- The block of a matrix conjugated by operators on the reference system. -/
theorem blk_conj_ref [Fintype R] [DecidableEq k] (A B : Matrix S R ℂ)
    (Y : Matrix (k × R) (k × R) ℂ) (s s' : S) :
    blk (((1 : Matrix k k ℂ) ⊗ₖ A) * Y * ((1 : Matrix k k ℂ) ⊗ₖ B)ᴴ) s s' =
      ∑ r, ∑ r', (A s r * star (B s' r')) • blk Y r r' := by
  ext a b
  simp only [blk, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  simp only [ite_mul, one_mul, zero_mul, conj_ite_zero, mul_ite, mul_zero,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r' _ => by ring

/-- `Φ ⊗ id` commutes with operators on the reference system:
`(Φ ⊗ id_S)((1 ⊗ A) Y (1 ⊗ B)ᴴ) = (1 ⊗ A) (Φ ⊗ id_R)(Y) (1 ⊗ B)ᴴ`. -/
theorem blockExt_conj_ref [Fintype R] [Fintype l] [DecidableEq k] [DecidableEq l]
    (Φ : Matrix k k ℂ →ₗ[ℂ] Matrix l l ℂ) (A B : Matrix S R ℂ) (Y : Matrix (k × R) (k × R) ℂ) :
    blockExt Φ S (((1 : Matrix k k ℂ) ⊗ₖ A) * Y * ((1 : Matrix k k ℂ) ⊗ₖ B)ᴴ) =
      ((1 : Matrix l l ℂ) ⊗ₖ A) * blockExt Φ R Y * ((1 : Matrix l l ℂ) ⊗ₖ B)ᴴ := by
  ext ⟨c, s⟩ ⟨d, s'⟩
  rw [blockExt_apply, blk_conj_ref]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply]
  simp only [ite_mul, one_mul, zero_mul, conj_ite_zero, mul_ite, mul_zero,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [Finset.sum_mul, blockExt_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r' _ => by ring

end BlockExtAlgebra

/-! ### Operator-norm bounds for sandwiches -/

section Sandwich

/-- `‖K X Lᴴ‖₁ ≤ ‖K‖ ‖L‖ ‖X‖₁` for arbitrary rectangular operators `K`, `L` (operator norms). -/
theorem rectangularTraceNorm_mul_mul_conjTranspose_le {m n p q : Type*} [Fintype m] [Fintype n]
    [Fintype p] [Fintype q] [DecidableEq m] [DecidableEq n] [DecidableEq q]
    (X : Matrix m n ℂ) (K : Matrix p m ℂ) (L : Matrix q n ℂ) :
    rectangularTraceNorm (K * X * Lᴴ) ≤ ‖K‖ * ‖L‖ * rectangularTraceNorm X := by
  rcases eq_or_ne K 0 with rfl | hK
  · simp
  rcases eq_or_ne L 0 with rfl | hL
  · simp
  have hKp : 0 < ‖K‖ := norm_pos_iff.mpr hK
  have hLp : 0 < ‖L‖ := norm_pos_iff.mpr hL
  set K' := ((‖K‖⁻¹ : ℝ) : ℂ) • K with hK'
  set L' := ((‖L‖⁻¹ : ℝ) : ℂ) • L with hL'
  have hK1 : ‖K'‖ ≤ 1 := by
    rw [hK', norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ hKp.ne']
  have hL1 : ‖L'‖ ≤ 1 := by
    rw [hL', norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ hLp.ne']
  have heq : K * X * Lᴴ = ((‖K‖ * ‖L‖ : ℝ) : ℂ) • (K' * X * L'ᴴ) := by
    simp only [hK', hL', conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
    rw [show ‖K‖ * ‖L‖ * (‖L‖⁻¹ * ‖K‖⁻¹) = 1 by field_simp, Complex.ofReal_one, one_smul]
  rw [heq, rectangularTraceNorm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (rectangularTraceNorm_mul_conjTranspose_le X K' L' hK1 hL1)
    (by positivity)

/-- `‖A ⊗ 1‖ ≤ ‖A‖`. -/
theorem l2_opNorm_kronecker_one_le' {m n R : Type*} [Fintype m] [Fintype n] [Fintype R]
    [DecidableEq n] [DecidableEq R] (A : Matrix m n ℂ) : ‖A ⊗ₖ (1 : Matrix R R ℂ)‖ ≤ ‖A‖ := by
  rw [l2_opNorm_kronecker]
  exact mul_le_of_le_one_right (norm_nonneg _) l2_opNorm_one_le

/-- `‖1 ⊗ A‖ ≤ ‖A‖`. -/
theorem l2_opNorm_one_kronecker_le' {m n R : Type*} [Fintype m] [Fintype n] [Fintype R]
    [DecidableEq n] [DecidableEq R] (A : Matrix m n ℂ) : ‖(1 : Matrix R R ℂ) ⊗ₖ A‖ ≤ ‖A‖ := by
  rw [l2_opNorm_kronecker]
  exact mul_le_of_le_one_left (norm_nonneg _) l2_opNorm_one_le

end Sandwich

/-! ### A crude bound, uniform in the reference system -/

section Bound

variable {k l : Type} [Fintype k] [DecidableEq k] [Fintype l] [DecidableEq l]

omit [Fintype l] in
theorem sandwich_single (a b : k) (c d : l) (X : Matrix k k ℂ) :
    sandwich (single c a (1 : ℂ)) (single d b 1) X = single c d (X a b) := by
  simp [sandwich_apply, conjTranspose_single]

/-- Every linear map is a combination of the maps `X ↦ E_{ca} X E_{bd}` with matrix units. -/
theorem eq_sum_sandwich_single (Φ : Matrix k k ℂ →ₗ[ℂ] Matrix l l ℂ) :
    Φ = ∑ a, ∑ b, ∑ c, ∑ d,
      Φ (single a b 1) c d • sandwich (single c a (1 : ℂ)) (single d b 1) := by
  refine LinearMap.ext fun X => ?_
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, sandwich_single,
    smul_single, smul_eq_mul]
  conv_lhs => rw [matrix_eq_sum_single X]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [show single a b (X a b) = X a b • single a b (1 : ℂ) by simp, map_smul]
  conv_lhs => rw [matrix_eq_sum_single (X a b • Φ (single a b 1))]
  simp [mul_comm]

/-- The constant `∑ |Φ(E_{ab})_{cd}| ‖E_{ca}‖ ‖E_{db}‖`, which bounds `‖Φ ⊗ id_R‖` in the
induced trace norm for every reference system `R`. -/
noncomputable def opSumBound (Φ : Matrix k k ℂ →ₗ[ℂ] Matrix l l ℂ) : ℝ :=
  ∑ a, ∑ b, ∑ c, ∑ d, ‖Φ (single a b 1) c d‖ *
    (‖(single c a 1 : Matrix l k ℂ)‖ * ‖(single d b 1 : Matrix l k ℂ)‖)

theorem opSumBound_nonneg (Φ : Matrix k k ℂ →ₗ[ℂ] Matrix l l ℂ) : 0 ≤ opSumBound Φ := by
  unfold opSumBound
  positivity

theorem rectangularTraceNorm_blockExt_le_opSumBound (Φ : Matrix k k ℂ →ₗ[ℂ] Matrix l l ℂ)
    (R : Type) [Fintype R] [DecidableEq R] (Y : Matrix (k × R) (k × R) ℂ) :
    rectangularTraceNorm (blockExt Φ R Y) ≤ opSumBound Φ * rectangularTraceNorm Y := by
  have h := congrArg (fun Ψ => blockExt Ψ R Y) (eq_sum_sandwich_single Φ)
  simp only [blockExt_sum_map, blockExt_smul_map, blockExt_sandwich] at h
  rw [h, opSumBound, Finset.sum_mul]
  refine (rectangularTraceNorm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [Finset.sum_mul]
  refine (rectangularTraceNorm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [Finset.sum_mul]
  refine (rectangularTraceNorm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
  rw [Finset.sum_mul]
  refine (rectangularTraceNorm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [rectangularTraceNorm_smul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (rectangularTraceNorm_mul_mul_conjTranspose_le _ _ _).trans ?_
  refine mul_le_mul_of_nonneg_right (mul_le_mul (l2_opNorm_kronecker_one_le' _)
    (l2_opNorm_kronecker_one_le' _) (norm_nonneg _) (norm_nonneg _))
    (rectangularTraceNorm_nonneg _)

end Bound

/-! ### The diamond norm -/

section Diamond

variable {k l m : Type} [Fintype k] [DecidableEq k] [Fintype l] [DecidableEq l]
  [Fintype m] [DecidableEq m]

/-- The **diamond norm** of a linear map `Φ` on matrices: the supremum of `‖(Φ ⊗ id_k)(Y)‖₁`
over the matrices `Y` of trace norm at most one on the system and a reference system of the
input dimension (Gottesman, Section 1.3.4; Kitaev's completely bounded trace norm). By
`rectangularTraceNorm_blockExt_le`, a reference system of any other size gives no larger
value. -/
noncomputable def diamondNorm (Φ : Matrix k k ℂ →ₗ[ℂ] Matrix l l ℂ) : ℝ :=
  ⨆ Y : {Y : Matrix (k × k) (k × k) ℂ // rectangularTraceNorm Y ≤ 1},
    rectangularTraceNorm (blockExt Φ k Y.val)

instance (R : Type) [Fintype R] [DecidableEq R] :
    Nonempty {Y : Matrix (k × R) (k × R) ℂ // rectangularTraceNorm Y ≤ 1} :=
  ⟨⟨0, by rw [rectangularTraceNorm_zero]; exact zero_le_one⟩⟩

omit [Fintype k] [DecidableEq k] [Fintype l] [DecidableEq l] in
@[simp]
theorem blockExt_zero (Φ : Matrix k k ℂ →ₗ[ℂ] Matrix l l ℂ) (R : Type) :
    blockExt Φ R (0 : Matrix (k × R) (k × R) ℂ) = 0 :=
  map_zero (blockExtLin Φ R)

theorem bddAbove_diamondNorm (Φ : Matrix k k ℂ →ₗ[ℂ] Matrix l l ℂ) :
    BddAbove (Set.range fun Y : {Y : Matrix (k × k) (k × k) ℂ // rectangularTraceNorm Y ≤ 1} =>
      rectangularTraceNorm (blockExt Φ k Y.val)) := by
  refine ⟨opSumBound Φ, ?_⟩
  rintro _ ⟨Y, rfl⟩
  exact (rectangularTraceNorm_blockExt_le_opSumBound Φ k Y.val).trans
    (mul_le_of_le_one_right (opSumBound_nonneg Φ) Y.property)

theorem le_diamondNorm (Φ : Matrix k k ℂ →ₗ[ℂ] Matrix l l ℂ) {Y : Matrix (k × k) (k × k) ℂ}
    (hY : rectangularTraceNorm Y ≤ 1) :
    rectangularTraceNorm (blockExt Φ k Y) ≤ diamondNorm Φ :=
  le_ciSup (bddAbove_diamondNorm Φ) ⟨Y, hY⟩

theorem diamondNorm_nonneg (Φ : Matrix k k ℂ →ₗ[ℂ] Matrix l l ℂ) : 0 ≤ diamondNorm Φ := by
  simpa using le_diamondNorm Φ (Y := 0) (by simp)

/-- To bound the diamond norm it suffices to bound `‖(Φ ⊗ id_k)(Y)‖₁` homogeneously. -/
theorem diamondNorm_le {Φ : Matrix k k ℂ →ₗ[ℂ] Matrix l l ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ Y : Matrix (k × k) (k × k) ℂ,
      rectangularTraceNorm (blockExt Φ k Y) ≤ c * rectangularTraceNorm Y) :
    diamondNorm Φ ≤ c :=
  ciSup_le fun Y => (h Y.val).trans (mul_le_of_le_one_right hc Y.property)

/-- The homogeneous form of the definition, with the reference system of the input
dimension. -/
theorem rectangularTraceNorm_blockExt_self_le (Φ : Matrix k k ℂ →ₗ[ℂ] Matrix l l ℂ)
    (Y : Matrix (k × k) (k × k) ℂ) :
    rectangularTraceNorm (blockExt Φ k Y) ≤ diamondNorm Φ * rectangularTraceNorm Y := by
  refine (rectangularTraceNorm_map_le_mul_iff_unit_dyads (blockExtLin Φ k) _).mpr ?_ Y
  intro u v hu hv
  exact le_diamondNorm Φ (rectangularTraceNorm_euclideanOuterProduct_of_unit u v hu hv).le

end Diamond

/-! ### A reference system of the input dimension suffices -/

section Reference

open scoped ComplexOrder

variable {k l R : Type} [Fintype k] [DecidableEq k] [Fintype l] [DecidableEq l]
  [Fintype R] [DecidableEq R]

/-- `∑_{a, b} |N_{ba}|² = Re tr(Nᴴ N)`. -/
theorem sum_norm_sq_eq_re_trace {m n : Type*} [Fintype m] [Fintype n] (N : Matrix m n ℂ) :
    ∑ p : n × m, ‖N p.2 p.1‖ ^ 2 = (Nᴴ * N).trace.re := by
  rw [Fintype.sum_prod_type]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [Complex.mul_re]

omit [DecidableEq R] in
/-- Every vector `u` of the system and a reference system `R` is `(1 ⊗ W) u'` for a contraction
`W` from a copy of the system to `R` and a vector `u'` of the same norm on two copies of the
system (the polar decomposition of `u` regarded as a matrix). -/
theorem exists_ref_factor (u : EuclideanSpace ℂ (k × R)) :
    ∃ (W : Matrix R k ℂ) (u' : EuclideanSpace ℂ (k × k)), ‖W‖ ≤ 1 ∧ ‖u'‖ = ‖u‖ ∧
      WithLp.ofLp u = ((1 : Matrix k k ℂ) ⊗ₖ W) *ᵥ WithLp.ofLp u' := by
  set M : Matrix R k ℂ := Matrix.of fun r a => WithLp.ofLp u (a, r) with hM
  set P := polarPos M
  set W := polarIso M
  have hP : P.IsHermitian := (posSemidef_polarPos M).isHermitian
  refine ⟨W, WithLp.toLp 2 (fun p : k × k => P p.2 p.1), ?_, ?_, ?_⟩
  · refine l2_opNorm_le_one_of_conjTranspose_mul_self_le_one ?_
    rw [conjTranspose_polarIso_mul_polarIso]
    exact IsStarProjection.norm_le (e := polarSupport M) ⟨polarSupport_mul_polarSupport M,
      (isHermitian_polarSupport M).isSelfAdjoint⟩
  · rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    have h1 := sum_norm_sq_eq_re_trace P
    have h2 := sum_norm_sq_eq_re_trace M
    rw [hP.eq, show P * P = Mᴴ * M from polarPos_mul_polarPos M] at h1
    rw [h1, ← h2]
    rfl
  · funext ⟨a, r⟩
    have h := congrFun (congrFun (polarIso_mul_polarPos M) r) a
    simp only [Matrix.mul_apply, hM, Matrix.of_apply] at h
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact h.symm

omit [Fintype k] [DecidableEq k] [Fintype l] [DecidableEq l] [DecidableEq R] in
theorem euclideanOuterProduct_mulVec {m n p q : Type*} [Fintype n] [Fintype q]
    (A : Matrix m n ℂ) (B : Matrix p q ℂ) (u : EuclideanSpace ℂ m) (v : EuclideanSpace ℂ p)
    (u' : EuclideanSpace ℂ n) (v' : EuclideanSpace ℂ q)
    (hu : WithLp.ofLp u = A *ᵥ WithLp.ofLp u') (hv : WithLp.ofLp v = B *ᵥ WithLp.ofLp v') :
    euclideanOuterProduct u v = A * euclideanOuterProduct u' v' * Bᴴ := by
  unfold euclideanOuterProduct
  rw [hu, hv, mul_vecMulVec, vecMulVec_mul, star_mulVec]

/-- **A reference system of the input dimension suffices**: for every finite reference
system `R`, `‖(Φ ⊗ id_R)(Y)‖₁ ≤ ‖Φ‖_◇ ‖Y‖₁`. -/
theorem rectangularTraceNorm_blockExt_le (Φ : Matrix k k ℂ →ₗ[ℂ] Matrix l l ℂ)
    (Y : Matrix (k × R) (k × R) ℂ) :
    rectangularTraceNorm (blockExt Φ R Y) ≤ diamondNorm Φ * rectangularTraceNorm Y := by
  refine (rectangularTraceNorm_map_le_mul_iff_unit_dyads (blockExtLin Φ R) _).mpr ?_ Y
  intro u v hu hv
  obtain ⟨W, u', hW, hu', hufac⟩ := exists_ref_factor u
  obtain ⟨W', v', hW', hv', hvfac⟩ := exists_ref_factor v
  rw [blockExtLin_apply, euclideanOuterProduct_mulVec _ _ u v u' v' hufac hvfac,
    blockExt_conj_ref]
  calc rectangularTraceNorm (((1 : Matrix l l ℂ) ⊗ₖ W) * blockExt Φ k
          (euclideanOuterProduct u' v') * ((1 : Matrix l l ℂ) ⊗ₖ W')ᴴ)
      ≤ rectangularTraceNorm (blockExt Φ k (euclideanOuterProduct u' v')) :=
        rectangularTraceNorm_mul_conjTranspose_le _ _ _
          ((l2_opNorm_one_kronecker_le' W).trans hW) ((l2_opNorm_one_kronecker_le' W').trans hW')
    _ ≤ diamondNorm Φ * rectangularTraceNorm (euclideanOuterProduct u' v') :=
        rectangularTraceNorm_blockExt_self_le Φ _
    _ ≤ diamondNorm Φ * (‖u'‖ * ‖v'‖) :=
        mul_le_mul_of_nonneg_left (rectangularTraceNorm_euclideanOuterProduct_le u' v')
          (diamondNorm_nonneg Φ)
    _ = diamondNorm Φ := by rw [hu', hv', hu, hv, mul_one, mul_one]

end Reference

/-! ### Norm properties -/

section Properties

variable {k l m : Type} [Fintype k] [DecidableEq k] [Fintype l] [DecidableEq l]
  [Fintype m] [DecidableEq m]

/-- **Monotonicity in the reference system**: if the bound `‖(Φ ⊗ id_R)(Y)‖₁ ≤ c ‖Y‖₁` holds for
a reference system `R` into which the input embeds, then `‖Φ‖_◇ ≤ c`. -/
theorem diamondNorm_le_of_ref {Φ : Matrix k k ℂ →ₗ[ℂ] Matrix l l ℂ} {R : Type} [Fintype R]
    [DecidableEq R] (f : k ↪ R) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ Y : Matrix (k × R) (k × R) ℂ,
      rectangularTraceNorm (blockExt Φ R Y) ≤ c * rectangularTraceNorm Y) :
    diamondNorm Φ ≤ c := by
  refine diamondNorm_le hc fun Y => ?_
  set J : Matrix R k ℂ := Matrix.of fun r a => if r = f a then 1 else 0
  have hJ : Jᴴ * J = 1 := by
    ext a b
    simp [J, Matrix.mul_apply, Matrix.one_apply, f.injective.eq_iff, eq_comm]
  have hJ1 : ∀ n : Type, ∀ [Fintype n] [DecidableEq n],
      ((1 : Matrix n n ℂ) ⊗ₖ J)ᴴ * ((1 : Matrix n n ℂ) ⊗ₖ J) = 1 := by
    intro n _ _
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul, hJ,
      one_kronecker_one]
  have h1 := rectangularTraceNorm_isometry_sandwich (blockExt Φ k Y) _ _ (hJ1 l) (hJ1 l)
  have h2 := rectangularTraceNorm_isometry_sandwich Y _ _ (hJ1 k) (hJ1 k)
  rw [← blockExt_conj_ref] at h1
  rw [← h1, ← h2]
  exact h _

/-- With any reference system into which the input embeds, the supremum defining the diamond
norm is the same. -/
theorem diamondNorm_eq_iSup_ref (Φ : Matrix k k ℂ →ₗ[ℂ] Matrix l l ℂ) {R : Type} [Fintype R]
    [DecidableEq R] (f : k ↪ R) :
    diamondNorm Φ = ⨆ Y : {Y : Matrix (k × R) (k × R) ℂ // rectangularTraceNorm Y ≤ 1},
      rectangularTraceNorm (blockExt Φ R Y.val) := by
  have hbdd : BddAbove (Set.range fun Y : {Y : Matrix (k × R) (k × R) ℂ //
      rectangularTraceNorm Y ≤ 1} => rectangularTraceNorm (blockExt Φ R Y.val)) := by
    refine ⟨diamondNorm Φ, ?_⟩
    rintro _ ⟨Y, rfl⟩
    exact (rectangularTraceNorm_blockExt_le Φ Y.val).trans
      (mul_le_of_le_one_right (diamondNorm_nonneg Φ) Y.property)
  refine le_antisymm (diamondNorm_le_of_ref f ?_ ?_) (ciSup_le fun Y => ?_)
  · exact (rectangularTraceNorm_nonneg _).trans (le_ciSup hbdd ⟨0, by simp⟩)
  · refine (rectangularTraceNorm_map_le_mul_iff_unit_dyads (blockExtLin Φ R) _).mpr ?_
    intro u v hu hv
    exact le_ciSup hbdd ⟨_, (rectangularTraceNorm_euclideanOuterProduct_of_unit u v hu hv).le⟩
  · exact (rectangularTraceNorm_blockExt_le Φ Y.val).trans
      (mul_le_of_le_one_right (diamondNorm_nonneg Φ) Y.property)

omit [Fintype k] [DecidableEq k] [Fintype l] [DecidableEq l] in
/-- A matrix on the system together with a one-point reference system. -/
theorem blockExt_unit (Φ : Matrix k k ℂ →ₗ[ℂ] Matrix l l ℂ) (X : Matrix k k ℂ) :
    blockExt Φ Unit (Matrix.of fun p q : k × Unit => X p.1 q.1) =
      Matrix.of fun p q : l × Unit => Φ X p.1 q.1 := by
  ext p q
  rfl

/-- **The induced trace norm is at most the diamond norm**: `‖Φ(X)‖₁ ≤ ‖Φ‖_◇ ‖X‖₁`. -/
theorem rectangularTraceNorm_map_le (Φ : Matrix k k ℂ →ₗ[ℂ] Matrix l l ℂ) (X : Matrix k k ℂ) :
    rectangularTraceNorm (Φ X) ≤ diamondNorm Φ * rectangularTraceNorm X := by
  have h := rectangularTraceNorm_blockExt_le Φ (Matrix.of fun p q : k × Unit => X p.1 q.1)
  rw [blockExt_unit] at h
  have e1 := rectangularTraceNorm_reindex (Equiv.prodPUnit k) (Equiv.prodPUnit k)
    (Matrix.of fun p q : k × Unit => X p.1 q.1)
  have e2 := rectangularTraceNorm_reindex (Equiv.prodPUnit l) (Equiv.prodPUnit l)
    (Matrix.of fun p q : l × Unit => Φ X p.1 q.1)
  rw [← e1, ← e2] at h
  exact h

/-- The trace norm induced on `Φ`: `sup_{‖X‖₁ ≤ 1} ‖Φ(X)‖₁`, without a reference system. -/
noncomputable def inducedTraceNorm (Φ : Matrix k k ℂ →ₗ[ℂ] Matrix l l ℂ) : ℝ :=
  ⨆ X : {X : Matrix k k ℂ // rectangularTraceNorm X ≤ 1}, rectangularTraceNorm (Φ X.val)

/-- **The diamond norm dominates the induced trace norm.** -/
theorem inducedTraceNorm_le_diamondNorm (Φ : Matrix k k ℂ →ₗ[ℂ] Matrix l l ℂ) :
    inducedTraceNorm Φ ≤ diamondNorm Φ := by
  have : Nonempty {X : Matrix k k ℂ // rectangularTraceNorm X ≤ 1} :=
    ⟨⟨0, by rw [rectangularTraceNorm_zero]; exact zero_le_one⟩⟩
  exact ciSup_le fun X => (rectangularTraceNorm_map_le Φ X.val).trans
    (mul_le_of_le_one_right (diamondNorm_nonneg Φ) X.property)

@[simp]
theorem diamondNorm_zero : diamondNorm (0 : Matrix k k ℂ →ₗ[ℂ] Matrix l l ℂ) = 0 :=
  le_antisymm (diamondNorm_le le_rfl fun Y => by simp) (diamondNorm_nonneg _)

/-- The triangle inequality. -/
theorem diamondNorm_add_le (Φ Ψ : Matrix k k ℂ →ₗ[ℂ] Matrix l l ℂ) :
    diamondNorm (Φ + Ψ) ≤ diamondNorm Φ + diamondNorm Ψ := by
  refine diamondNorm_le (add_nonneg (diamondNorm_nonneg _) (diamondNorm_nonneg _)) fun Y => ?_
  rw [blockExt_add, add_mul]
  exact (rectangularTraceNorm_add_le _ _).trans (add_le_add
    (rectangularTraceNorm_blockExt_self_le Φ Y) (rectangularTraceNorm_blockExt_self_le Ψ Y))

theorem diamondNorm_smul_le (c : ℂ) (Φ : Matrix k k ℂ →ₗ[ℂ] Matrix l l ℂ) :
    diamondNorm (c • Φ) ≤ ‖c‖ * diamondNorm Φ := by
  refine diamondNorm_le (mul_nonneg (norm_nonneg _) (diamondNorm_nonneg _)) fun Y => ?_
  rw [blockExt_smul_map, rectangularTraceNorm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (rectangularTraceNorm_blockExt_self_le Φ Y) (norm_nonneg _)

/-- Absolute homogeneity. -/
theorem diamondNorm_smul (c : ℂ) (Φ : Matrix k k ℂ →ₗ[ℂ] Matrix l l ℂ) :
    diamondNorm (c • Φ) = ‖c‖ * diamondNorm Φ := by
  refine le_antisymm (diamondNorm_smul_le c Φ) ?_
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have h := diamondNorm_smul_le c⁻¹ (c • Φ)
  rw [smul_smul, inv_mul_cancel₀ hc, one_smul, norm_inv] at h
  have hc' : 0 < ‖c‖ := norm_pos_iff.mpr hc
  calc ‖c‖ * diamondNorm Φ ≤ ‖c‖ * (‖c‖⁻¹ * diamondNorm (c • Φ)) :=
        mul_le_mul_of_nonneg_left h hc'.le
    _ = diamondNorm (c • Φ) := by field_simp

theorem diamondNorm_neg (Φ : Matrix k k ℂ →ₗ[ℂ] Matrix l l ℂ) :
    diamondNorm (-Φ) = diamondNorm Φ := by
  rw [← neg_one_smul ℂ Φ, diamondNorm_smul, norm_neg, norm_one, one_mul]

theorem diamondNorm_sub_comm (Φ Ψ : Matrix k k ℂ →ₗ[ℂ] Matrix l l ℂ) :
    diamondNorm (Φ - Ψ) = diamondNorm (Ψ - Φ) := by
  rw [← neg_sub, diamondNorm_neg]

theorem diamondNorm_sub_le (Φ Ψ : Matrix k k ℂ →ₗ[ℂ] Matrix l l ℂ) :
    diamondNorm (Φ - Ψ) ≤ diamondNorm Φ + diamondNorm Ψ := by
  rw [sub_eq_add_neg, ← diamondNorm_neg Ψ]
  exact diamondNorm_add_le _ _

theorem diamondNorm_sum_le {ι : Type*} (s : Finset ι) (Φ : ι → Matrix k k ℂ →ₗ[ℂ] Matrix l l ℂ) :
    diamondNorm (∑ i ∈ s, Φ i) ≤ ∑ i ∈ s, diamondNorm (Φ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (diamondNorm_add_le _ _).trans (add_le_add le_rfl ih)

/-- Definiteness. -/
theorem diamondNorm_eq_zero_iff (Φ : Matrix k k ℂ →ₗ[ℂ] Matrix l l ℂ) :
    diamondNorm Φ = 0 ↔ Φ = 0 := by
  refine ⟨fun h => LinearMap.ext fun X => ?_, fun h => h ▸ diamondNorm_zero⟩
  have h1 := rectangularTraceNorm_map_le Φ X
  rw [h, zero_mul] at h1
  exact (rectangularTraceNorm_eq_zero_iff _).mp (le_antisymm h1 (rectangularTraceNorm_nonneg _))

/-- **Submultiplicativity** under composition. -/
theorem diamondNorm_comp_le (Φ : Matrix l l ℂ →ₗ[ℂ] Matrix m m ℂ)
    (Ψ : Matrix k k ℂ →ₗ[ℂ] Matrix l l ℂ) :
    diamondNorm (Φ ∘ₗ Ψ) ≤ diamondNorm Φ * diamondNorm Ψ := by
  refine diamondNorm_le (mul_nonneg (diamondNorm_nonneg _) (diamondNorm_nonneg _)) fun Y => ?_
  rw [blockExt_comp, mul_assoc]
  exact (rectangularTraceNorm_blockExt_le Φ _).trans (mul_le_mul_of_nonneg_left
    (rectangularTraceNorm_blockExt_self_le Ψ Y) (diamondNorm_nonneg Φ))

theorem diamondNorm_id_le :
    diamondNorm (LinearMap.id : Matrix k k ℂ →ₗ[ℂ] Matrix k k ℂ) ≤ 1 :=
  diamondNorm_le zero_le_one fun Y => by simp

/-- The identity channel has diamond norm one. -/
theorem diamondNorm_id [Nonempty k] :
    diamondNorm (LinearMap.id : Matrix k k ℂ →ₗ[ℂ] Matrix k k ℂ) = 1 := by
  refine le_antisymm diamondNorm_id_le ?_
  obtain ⟨a⟩ := ‹Nonempty k›
  have h := rectangularTraceNorm_map_le (LinearMap.id : Matrix k k ℂ →ₗ[ℂ] Matrix k k ℂ)
    (single a a 1)
  simpa [rectangularTraceNorm_single_one_eq_one] using h

/-- `‖X ↦ A X Bᴴ‖_◇ ≤ ‖A‖ ‖B‖`. -/
theorem diamondNorm_sandwich_le (A B : Matrix l k ℂ) :
    diamondNorm (sandwich A B) ≤ ‖A‖ * ‖B‖ := by
  refine diamondNorm_le (by positivity) fun Y => ?_
  rw [blockExt_sandwich]
  refine (rectangularTraceNorm_mul_mul_conjTranspose_le _ _ _).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul (l2_opNorm_kronecker_one_le' _)
    (l2_opNorm_kronecker_one_le' _) (norm_nonneg _) (norm_nonneg _))
    (rectangularTraceNorm_nonneg _)

omit [DecidableEq k] [Fintype l] [DecidableEq l] in
/-- The map of a Kraus family is the sum of its sandwiches. -/
theorem map_eq_sum_sandwich (K : KrausFamily k l) : K.map = ∑ i, sandwich (K.op i) (K.op i) := by
  refine LinearMap.ext fun X => ?_
  simp [KrausFamily.map_apply, LinearMap.sum_apply]

/-- `‖ρ ↦ ∑ᵢ Kᵢ ρ Kᵢᴴ‖_◇ ≤ ∑ᵢ ‖Kᵢ‖²`. -/
theorem diamondNorm_map_le_sum (K : KrausFamily k l) :
    diamondNorm K.map ≤ ∑ i, ‖K.op i‖ ^ 2 := by
  rw [map_eq_sum_sandwich]
  refine (diamondNorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [sq]
  exact diamondNorm_sandwich_le _ _

end Properties

section Ampl

variable {k l : Type}

/-- The Kraus family `K ⊗ 1_R` of `K ⊗ id_R`. -/
def _root_.KrausFamily.ampl (K : KrausFamily k l) (R : Type) [DecidableEq R] :
    KrausFamily (k × R) (l × R) :=
  ⟨K.Index, fun i => K.op i ⊗ₖ (1 : Matrix R R ℂ)⟩

theorem _root_.KrausFamily.map_ampl [Fintype k] (K : KrausFamily k l) (R : Type) [Fintype R]
    [DecidableEq R] (Y : Matrix (k × R) (k × R) ℂ) : (K.ampl R).map Y = blockExt K.map R Y :=
  (blockExt_kraus K Y).symm

theorem sum_kronecker_one {ι : Type*} (s : Finset ι) {R : Type} [DecidableEq R]
    (A : ι → Matrix k k ℂ) :
    ∑ i ∈ s, A i ⊗ₖ (1 : Matrix R R ℂ) = (∑ i ∈ s, A i) ⊗ₖ (1 : Matrix R R ℂ) := by
  ext p q
  simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]

theorem _root_.KrausFamily.IsTP.ampl [DecidableEq k] [Fintype l]
    {K : KrausFamily k l} (hK : K.IsTP) (R : Type) [Fintype R] [DecidableEq R] :
    (K.ampl R).IsTP := by
  change ∑ i, (K.op i ⊗ₖ (1 : Matrix R R ℂ))ᴴ * (K.op i ⊗ₖ (1 : Matrix R R ℂ)) = 1
  simp only [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.mul_one]
  rw [sum_kronecker_one]
  change K.effect ⊗ₖ (1 : Matrix R R ℂ) = 1
  rw [KrausFamily.isTP_iff_effect_eq_one.mp hK, one_kronecker_one]

end Ampl

section Channels

variable {k l : Type} [Fintype k] [DecidableEq k] [Fintype l] [DecidableEq l]

/-- A quantum channel has diamond norm at most one. -/
theorem diamondNorm_map_le_one {K : KrausFamily k l} (hK : K.IsTP) : diamondNorm K.map ≤ 1 := by
  refine diamondNorm_le zero_le_one fun Y => ?_
  rw [one_mul, ← KrausFamily.map_ampl]
  exact (hK.ampl k).rectangularTraceNorm_map_le Y

open scoped ComplexOrder in
/-- **A quantum channel has diamond norm one.** -/
theorem diamondNorm_map_eq_one [Nonempty k] {K : KrausFamily k l} (hK : K.IsTP) :
    diamondNorm K.map = 1 := by
  refine le_antisymm (diamondNorm_map_le_one hK) ?_
  obtain ⟨a⟩ := ‹Nonempty k›
  have hρ : (single a a (1 : ℂ)).PosSemidef := by
    rw [single_eq_single_vecMulVec_single]
    simpa using posSemidef_vecMulVec_self_star (Pi.single a (1 : ℂ))
  have h := rectangularTraceNorm_map_le K.map (single a a 1)
  rw [rectangularTraceNorm_single_one_eq_one, mul_one,
    rectangularTraceNorm_eq_re_trace_of_posSemidef (K.map_posSemidef hρ),
    KrausFamily.trace_map hK] at h
  simpa using h

/-- **Two channels are at diamond distance at most two.** -/
theorem diamondNorm_map_sub_map_le_two {K L : KrausFamily k l} (hK : K.IsTP) (hL : L.IsTP) :
    diamondNorm (K.map - L.map) ≤ 2 := by
  refine (diamondNorm_sub_le _ _).trans ?_
  linarith [diamondNorm_map_le_one hK, diamondNorm_map_le_one hL]

end Channels

/-! ### Tensor products -/

section TensorIdentity

variable {k l : Type} [Fintype k] [DecidableEq k] [Fintype l] [DecidableEq l]

omit [Fintype k] [DecidableEq k] [Fintype l] [DecidableEq l] in
/-- `(Φ ⊗ id_R) ⊗ id_S` is `Φ ⊗ id_{R × S}` up to reassociation. -/
theorem blockExt_blockExtLin (Φ : Matrix k k ℂ →ₗ[ℂ] Matrix l l ℂ) (R S : Type)
    (Y : Matrix ((k × R) × S) ((k × R) × S) ℂ) :
    blockExt (blockExtLin Φ R) S Y =
      reindex (Equiv.prodAssoc l R S).symm (Equiv.prodAssoc l R S).symm
        (blockExt Φ (R × S) (reindex (Equiv.prodAssoc k R S) (Equiv.prodAssoc k R S) Y)) := by
  ext ⟨⟨c, r⟩, s⟩ ⟨⟨d, r'⟩, s'⟩
  rfl

/-- `‖Φ ⊗ id_R‖_◇ ≤ ‖Φ‖_◇`. -/
theorem diamondNorm_blockExtLin_le (Φ : Matrix k k ℂ →ₗ[ℂ] Matrix l l ℂ) (R : Type) [Fintype R]
    [DecidableEq R] : diamondNorm (blockExtLin Φ R) ≤ diamondNorm Φ := by
  refine diamondNorm_le (diamondNorm_nonneg Φ) fun Y => ?_
  rw [blockExt_blockExtLin, rectangularTraceNorm_reindex]
  refine (rectangularTraceNorm_blockExt_le Φ _).trans ?_
  rw [rectangularTraceNorm_reindex]

/-- A map conjugated by relabellings of its input and output bases. -/
def reindexConj {k' l' : Type} (e : k ≃ k') (f : l ≃ l')
    (Ψ : Matrix k' k' ℂ →ₗ[ℂ] Matrix l' l' ℂ) : Matrix k k ℂ →ₗ[ℂ] Matrix l l ℂ :=
  (reindexLinearEquiv ℂ ℂ f.symm f.symm).toLinearMap ∘ₗ Ψ ∘ₗ
    (reindexLinearEquiv ℂ ℂ e e).toLinearMap

omit [Fintype k] [DecidableEq k] [Fintype l] [DecidableEq l] in
theorem reindexConj_apply {k' l' : Type} (e : k ≃ k') (f : l ≃ l')
    (Ψ : Matrix k' k' ℂ →ₗ[ℂ] Matrix l' l' ℂ) (ρ : Matrix k k ℂ) :
    reindexConj e f Ψ ρ = reindex f.symm f.symm (Ψ (reindex e e ρ)) :=
  rfl

omit [Fintype k] [DecidableEq k] [Fintype l] [DecidableEq l] in
theorem blockExt_reindexConj {k' l' : Type} (e : k ≃ k') (f : l ≃ l')
    (Ψ : Matrix k' k' ℂ →ₗ[ℂ] Matrix l' l' ℂ) (R : Type) (Y : Matrix (k × R) (k × R) ℂ) :
    blockExt (reindexConj e f Ψ) R Y =
      reindex (Equiv.prodCongr f.symm (Equiv.refl R)) (Equiv.prodCongr f.symm (Equiv.refl R))
        (blockExt Ψ R (reindex (Equiv.prodCongr e (Equiv.refl R))
          (Equiv.prodCongr e (Equiv.refl R)) Y)) := by
  ext ⟨c, r⟩ ⟨d, r'⟩
  rfl

/-- Relabelling the bases does not increase the diamond norm. -/
theorem diamondNorm_reindexConj_le {k' l' : Type} [Fintype k'] [DecidableEq k'] [Fintype l']
    [DecidableEq l'] (e : k ≃ k') (f : l ≃ l') (Ψ : Matrix k' k' ℂ →ₗ[ℂ] Matrix l' l' ℂ) :
    diamondNorm (reindexConj e f Ψ) ≤ diamondNorm Ψ := by
  refine diamondNorm_le (diamondNorm_nonneg Ψ) fun Y => ?_
  rw [blockExt_reindexConj, rectangularTraceNorm_reindex]
  refine (rectangularTraceNorm_blockExt_le Ψ _).trans ?_
  rw [rectangularTraceNorm_reindex]

end TensorIdentity

section PiMap

variable {ι : Type} [Fintype ι] [instDecι : DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)]
  [∀ i, DecidableEq (X i)]

/-- The tensor product `⨂ i, Φ i` of linear maps on the sites of a register, defined on the
matrix units by `E_{xy} ↦ ⨂ i, Φ i (E_{x_i y_i})`. -/
noncomputable def piMap (Φ : ∀ i, Matrix (X i) (X i) ℂ →ₗ[ℂ] Matrix (X i) (X i) ℂ) :
    Matrix (∀ i, X i) (∀ i, X i) ℂ →ₗ[ℂ] Matrix (∀ i, X i) (∀ i, X i) ℂ where
  toFun ρ := ∑ x, ∑ y, ρ x y • piKronecker fun i => Φ i (single (x i) (y i) 1)
  map_add' ρ σ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c ρ := by simp [Finset.smul_sum, smul_smul]

omit [DecidableEq ι] [∀ i, Fintype (X i)] in
/-- A matrix unit of the register is the product of the matrix units of the sites. -/
theorem single_eq_piKron (x y : ∀ i, X i) :
    (single x y (1 : ℂ) : Matrix (∀ i, X i) (∀ i, X i) ℂ) =
      piKronecker fun i => single (x i) (y i) (1 : ℂ) := by
  ext p q
  simp only [piKronecker_apply, single_apply, Finset.prod_boole, Finset.mem_univ, true_imp_iff,
    funext_iff, ← forall_and]

theorem piMap_single (Φ : ∀ i, Matrix (X i) (X i) ℂ →ₗ[ℂ] Matrix (X i) (X i) ℂ)
    (x y : ∀ i, X i) :
    piMap Φ (single x y 1) = piKronecker fun i => Φ i (single (x i) (y i) 1) := by
  change ∑ x', ∑ y', single x y (1 : ℂ) x' y' • _ = _
  simp only [single_apply, ite_smul, one_smul, zero_smul]
  rw [Finset.sum_eq_single x (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  rw [Finset.sum_eq_single y (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] in
/-- Linear maps on matrices agree when they agree on the matrix units. -/
theorem linearMap_ext_single {n M : Type*} [Finite n] [DecidableEq n] [AddCommGroup M]
    [Module ℂ M] {L L' : Matrix n n ℂ →ₗ[ℂ] M}
    (h : ∀ x y : n, L (single x y 1) = L' (single x y 1)) : L = L' := by
  cases nonempty_fintype n
  refine LinearMap.ext fun ρ => ?_
  rw [matrix_eq_sum_single ρ]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [show single x y (ρ x y) = ρ x y • single x y (1 : ℂ) by simp, map_smul, map_smul, h]

omit [∀ i, Fintype (X i)] in
/-- The entries of `φ ρ` from the images of the matrix units. -/
theorem map_apply_eq_sum {k l : Type} [Fintype k] [DecidableEq k]
    (φ : Matrix k k ℂ →ₗ[ℂ] Matrix l l ℂ) (ρ : Matrix k k ℂ) (p q : l) :
    φ ρ p q = ∑ a, ∑ b, ρ a b * φ (single a b 1) p q := by
  conv_lhs => rw [matrix_eq_sum_single ρ]
  simp only [map_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [show single a b (ρ a b) = ρ a b • single a b (1 : ℂ) by simp, map_smul, Matrix.smul_apply,
    smul_eq_mul]

/-- `(⨂ Φ i)(⨂ ρ i) = ⨂ Φ i (ρ i)`. -/
theorem piMap_piKron (Φ : ∀ i, Matrix (X i) (X i) ℂ →ₗ[ℂ] Matrix (X i) (X i) ℂ)
    (ρ : ∀ i, Matrix (X i) (X i) ℂ) :
    piMap Φ (piKronecker ρ) = piKronecker fun i => Φ i (ρ i) := by
  ext p q
  change (∑ x, ∑ y, piKronecker ρ x y • piKronecker fun i => Φ i (single (x i) (y i) 1)) p q = _
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, piKronecker_apply]
  rw [Finset.prod_congr rfl fun i _ => map_apply_eq_sum (Φ i) (ρ i) (p i) (q i)]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.prod_mul_distrib]

theorem piMap_comp (Φ Ψ : ∀ i, Matrix (X i) (X i) ℂ →ₗ[ℂ] Matrix (X i) (X i) ℂ) :
    piMap Φ ∘ₗ piMap Ψ = piMap fun i => Φ i ∘ₗ Ψ i := by
  refine linearMap_ext_single fun x y => ?_
  rw [LinearMap.comp_apply, piMap_single, piMap_piKron, piMap_single]
  rfl

@[simp]
theorem piMap_id : piMap (fun i => (LinearMap.id : Matrix (X i) (X i) ℂ →ₗ[ℂ] _)) =
    LinearMap.id := by
  refine linearMap_ext_single fun x y => ?_
  rw [piMap_single, LinearMap.id_apply, single_eq_piKron]
  rfl

/-- The map of an independent product of Kraus families is the tensor product of the maps
(Gottesman, Definition 1.8). -/
theorem map_pi_eq_piMap (K : ∀ i, KrausFamily (X i) (X i)) :
    (ManyBody.prodFamily K).map = piMap fun i => (K i).map := by
  refine linearMap_ext_single fun x y => ?_
  rw [piMap_single, single_eq_piKron, ManyBody.map_prodFamily_piKronecker]

omit [∀ i, Fintype (X i)] in
/-- One factor of a product of entries replaced by `χ`. -/
theorem prod_update_apply (Φ : ∀ i, Matrix (X i) (X i) ℂ →ₗ[ℂ] Matrix (X i) (X i) ℂ) (a : ι)
    (χ : Matrix (X a) (X a) ℂ →ₗ[ℂ] Matrix (X a) (X a) ℂ) (x y p q : ∀ i, X i) :
    ∏ i, (Function.update Φ a χ i) (single (x i) (y i) 1) (p i) (q i) =
      χ (single (x a) (y a) 1) (p a) (q a) *
        ∏ i ∈ Finset.univ.erase a, Φ i (single (x i) (y i) 1) (p i) (q i) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a), Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

/-- The tensor product is multilinear in its factors. -/
noncomputable def piMapMultilinear :
    MultilinearMap (RingHom.id ℂ) (fun i => Matrix (X i) (X i) ℂ →ₗ[ℂ] Matrix (X i) (X i) ℂ)
      (Matrix (∀ i, X i) (∀ i, X i) ℂ →ₗ[ℂ] Matrix (∀ i, X i) (∀ i, X i) ℂ) where
  toFun := piMap
  map_update_add' := by
    intro inst Φ a φ ψ
    have h : inst = instDecι := Subsingleton.elim _ _
    subst h
    refine linearMap_ext_single fun x y => ?_
    ext p q
    rw [LinearMap.add_apply, Matrix.add_apply, piMap_single, piMap_single, piMap_single,
      piKronecker_apply, piKronecker_apply, piKronecker_apply, prod_update_apply, prod_update_apply,
      prod_update_apply, LinearMap.add_apply, Matrix.add_apply, add_mul]
  map_update_smul' := by
    intro inst Φ a c φ
    have h : inst = instDecι := Subsingleton.elim _ _
    subst h
    refine linearMap_ext_single fun x y => ?_
    ext p q
    rw [LinearMap.smul_apply, Matrix.smul_apply, piMap_single, piMap_single,
      piKronecker_apply, piKronecker_apply, prod_update_apply, prod_update_apply,
      LinearMap.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc,
      RingHom.id_apply]

@[simp]
theorem piMapMultilinear_apply (Φ : ∀ i, Matrix (X i) (X i) ℂ →ₗ[ℂ] Matrix (X i) (X i) ℂ) :
    piMapMultilinear Φ = piMap Φ :=
  rfl

omit [Fintype ι] [instDecι : DecidableEq ι] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] in
theorem blk_single {k R : Type} [DecidableEq k] [DecidableEq R] (b c : k) (r₀ r₁ r r' : R) :
    blk (single (b, r₀) (c, r₁) (1 : ℂ)) r r' =
      if r₀ = r ∧ r₁ = r' then single b c 1 else 0 := by
  ext u v
  simp only [blk, Matrix.of_apply, single_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

/-- The tensor product with `φ` on site `a` and the identity on the other sites is `φ ⊗ id`
after the site `a` is split off the register. -/
theorem piMap_update_id (a : ι) (φ : Matrix (X a) (X a) ℂ →ₗ[ℂ] Matrix (X a) (X a) ℂ) :
    piMap (Function.update (fun _ => LinearMap.id) a φ) =
      reindexConj (Equiv.piSplitAt a X) (Equiv.piSplitAt a X)
        (blockExtLin φ (∀ j : {j // j ≠ a}, X j)) := by
  refine linearMap_ext_single fun x y => ?_
  ext p q
  rw [piMap_single, piKronecker_apply, prod_update_apply, reindexConj_apply]
  simp only [reindex_apply, submatrix_single_equiv, Equiv.symm_symm, submatrix_apply,
    blockExtLin_apply, blockExt_apply, Equiv.piSplitAt_apply, blk_single, LinearMap.id_apply,
    single_apply, Finset.prod_boole, Finset.mem_erase, Finset.mem_univ, and_true]
  by_cases h : ∀ i, i ≠ a → x i = p i ∧ y i = q i
  · have h' : (fun j : {j // j ≠ a} => x j) = (fun j : {j // j ≠ a} => p j) ∧
        (fun j : {j // j ≠ a} => y j) = (fun j : {j // j ≠ a} => q j) :=
      ⟨funext fun j => (h j j.property).1, funext fun j => (h j j.property).2⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h'), mul_one]
  · have h' : ¬((fun j : {j // j ≠ a} => x j) = (fun j : {j // j ≠ a} => p j) ∧
        (fun j : {j // j ≠ a} => y j) = (fun j : {j // j ≠ a} => q j)) := fun h' =>
      h fun i hi => ⟨congrFun h'.1 ⟨i, hi⟩, congrFun h'.2 ⟨i, hi⟩⟩
    rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h'),
      mul_zero, map_zero, Matrix.zero_apply]

/-- `‖φ on site a ⊗ id elsewhere‖_◇ ≤ ‖φ‖_◇`. -/
theorem diamondNorm_piMap_update_id_le (a : ι)
    (φ : Matrix (X a) (X a) ℂ →ₗ[ℂ] Matrix (X a) (X a) ℂ) :
    diamondNorm (piMap (Function.update (fun _ => LinearMap.id) a φ)) ≤ diamondNorm φ := by
  rw [piMap_update_id]
  exact (diamondNorm_reindexConj_le _ _ _).trans (diamondNorm_blockExtLin_le _ _)

/-- **Submultiplicativity under tensor products**: the tensor product of maps `Φ i` on the
sites of a set `S` (and the identity elsewhere) has diamond norm at most `∏_{i ∈ S} ‖Φ i‖_◇`. -/
theorem diamondNorm_piMap_ite_le (Φ : ∀ i, Matrix (X i) (X i) ℂ →ₗ[ℂ] Matrix (X i) (X i) ℂ)
    (S : Finset ι) :
    diamondNorm (piMap fun i => if i ∈ S then Φ i else LinearMap.id) ≤
      ∏ i ∈ S, diamondNorm (Φ i) := by
  induction S using Finset.induction_on with
  | empty => simpa using diamondNorm_id_le
  | insert a S ha ih =>
    have hsplit : (fun i => if i ∈ insert a S then Φ i else LinearMap.id) =
        fun i => Function.update (fun j => (LinearMap.id :
          Matrix (X j) (X j) ℂ →ₗ[ℂ] Matrix (X j) (X j) ℂ)) a (Φ a) i ∘ₗ
          (if i ∈ S then Φ i else LinearMap.id) := by
      funext i
      by_cases hi : i = a
      · subst hi
        simp [ha]
      · simp [hi]
    rw [hsplit, ← piMap_comp, Finset.prod_insert ha]
    exact (diamondNorm_comp_le _ _).trans (mul_le_mul (diamondNorm_piMap_update_id_le a (Φ a)) ih
      (diamondNorm_nonneg _) (diamondNorm_nonneg _))

/-- `‖⨂ i, Φ i‖_◇ ≤ ∏ i, ‖Φ i‖_◇`. -/
theorem diamondNorm_piMap_le (Φ : ∀ i, Matrix (X i) (X i) ℂ →ₗ[ℂ] Matrix (X i) (X i) ℂ) :
    diamondNorm (piMap Φ) ≤ ∏ i, diamondNorm (Φ i) := by
  simpa using diamondNorm_piMap_ite_le Φ Finset.univ

end PiMap

end IndependentNoise
