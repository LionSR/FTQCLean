/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import QICLean.Analysis.TraceNorm.PureStateTraceDistance
import QICLean.Channel.Schmidt.UhlmannIsometry
import QICLean.Analysis.FunctionalCalculus.MatrixSqrt
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Rectangular purifications and root fidelity

A matrix `X` with `X Xᴴ = ρ` represents a purification. We use
the rectangular form of Uhlmann's theorem, including an overlap
bound when both purifications are fixed. No inverses or support
conditions are needed, since the purifying space can accommodate
the entire system.
-/

open scoped MatrixOrder ComplexOrder InnerProductSpace

namespace Matrix

variable {A R : Type*} [Fintype A] [DecidableEq A] [Fintype R]
    {X Y : Matrix A R ℂ} {ρ σ : Matrix A A ℂ}

private theorem factor_sqrt (hx : X * Xᴴ = ρ) (hd : Fintype.card A ≤ Fintype.card R) :
    ∃ V : Matrix R A ℂ, V.IsIsometry ∧ X = CFC.sqrt ρ * Vᴴ := by
  have hp : ρ.PosSemidef := hx ▸ posSemidef_self_mul_conjTranspose X
  exact exists_isIsometry_eq_mul_conjTranspose_of_mul_conjTranspose_eq X (CFC.sqrt ρ)
    (by rw [conjTranspose_cfc_sqrt, CFC.sqrt_mul_sqrt_self _ hp.nonneg, hx]) hd

private theorem isometry_pair_le {V W : Matrix R A ℂ} (hv : V.IsIsometry) (hw : W.IsIsometry)
    (hp : ρ.PosSemidef) :
    (ρ * (Vᴴ * W)).trace.re ≤ ρ.trace.re := by
  have hn := hp.re_trace_mul_nonneg (posSemidef_conjTranspose_mul_self (V - W))
  have he : (ρ * (Wᴴ * V)).trace.re = (ρ * (Vᴴ * W)).trace.re := by
    rw [trace_mul_comm, ← show (ρ * (Vᴴ * W))ᴴ = Wᴴ * V * ρ by
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hp.isHermitian.eq],
      trace_conjTranspose]
    rfl
  have hv' : Vᴴ * V = 1 := hv
  have hw' : Wᴴ * W = 1 := hw
  simp only [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, hv', hw',
    Matrix.mul_one, trace_sub, Complex.sub_re, he] at hn
  linarith

omit [DecidableEq A] in
private theorem purification_pair (ρ σ : Matrix A A ℂ) (V W : Matrix R A ℂ) :
    (ρ * Vᴴ * (σ * Wᴴ)ᴴ).trace = ((ρᴴ * σ)ᴴ * (Vᴴ * W)).trace := by
  rw [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_mul,
    conjTranspose_conjTranspose, ← Matrix.mul_assoc, trace_mul_cycle]
  simp only [Matrix.mul_assoc]

/-- Any two purifications on a common sufficiently large environment
have real overlap at most the root fidelity. -/
private theorem overlap_le_aux (hx : X * Xᴴ = ρ) (hy : Y * Yᴴ = σ)
    (hd : Fintype.card A ≤ Fintype.card R) :
    (X * Yᴴ).trace.re ≤ rootFidelity ρ σ := by
  obtain ⟨V, hv, hV⟩ := factor_sqrt hx hd
  obtain ⟨W, hw, hW⟩ := factor_sqrt hy hd
  rw [hV, hW, purification_pair, conjTranspose_cfc_sqrt]
  let M := (CFC.sqrt ρ * CFC.sqrt σ)ᴴ
  obtain ⟨U, hu, hU⟩ := factor_sqrt (X := M) rfl le_rfl
  have hp : (CFC.sqrt (M * Mᴴ)).PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hle := isometry_pair_le (IsIsometry.mul V U hv hu) hw hp
  have hF := (Complex.re_le_norm _).trans
    (norm_trace_conjTranspose_mul_unitary_le_rootFidelity ρ σ (mem_unitaryGroup_iff'.mpr
      (show Uᴴ * U = 1 from hu)))
  change (M * U).trace.re ≤ _ at hF
  conv_lhs at hF => rw [hU, Matrix.mul_assoc, show Uᴴ * U = 1 from hu, Matrix.mul_one]
  rw [conjTranspose_mul, Matrix.mul_assoc Uᴴ, ← Matrix.mul_assoc, ← hU] at hle
  exact hle.trans hF

/-- The overlap bound also holds with a small purifying space.
Appending zero columns leaves all three pairings unchanged. -/
theorem re_trace_mul_conjTranspose_le_rootFidelity (hx : X * Xᴴ = ρ) (hy : Y * Yᴴ = σ) :
    (X * Yᴴ).trace.re ≤ rootFidelity ρ σ := by
  let pad (Z : Matrix A R ℂ) := fromCols Z (0 : Matrix A A ℂ)
  have he (V W : Matrix A R ℂ) : pad V * (pad W)ᴴ = V * Wᴴ := by
    simp [pad, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows]
  rw [← he]
  exact overlap_le_aux ((he X X).trans hx) ((he Y Y).trans hy)
    (by rw [Fintype.card_sum]; omega)

/-- **Uhlmann, attained from a fixed purification.** This form
permits the columns to be regrouped into classical labels. -/
theorem exists_purification_overlap (hx : X * Xᴴ = ρ) (hσ : σ.PosSemidef)
    (hd : Fintype.card A ≤ Fintype.card R) :
    ∃ Y : Matrix A R ℂ, Y * Yᴴ = σ ∧ (X * Yᴴ).trace = (rootFidelity ρ σ : ℂ) := by
  obtain ⟨V, hv, hV⟩ := factor_sqrt hx hd
  obtain ⟨U, hu, hU⟩ := exists_mem_unitaryGroup_trace_eq_rootFidelity ρ σ
  have hW : (V * U)ᴴ * (V * U) = 1 := IsIsometry.mul V U hv hu.1
  refine ⟨CFC.sqrt σ * (V * U)ᴴ, ?_, ?_⟩
  · rw [conjTranspose_mul (CFC.sqrt σ), conjTranspose_conjTranspose, conjTranspose_cfc_sqrt,
      ← Matrix.mul_assoc, Matrix.mul_assoc _ (V * U)ᴴ, hW, Matrix.mul_one,
      CFC.sqrt_mul_sqrt_self _ hσ.nonneg]
  · rw [hV, purification_pair, conjTranspose_cfc_sqrt, ← Matrix.mul_assoc Vᴴ,
      show Vᴴ * V = 1 from hv, Matrix.one_mul, hU]

open scoped Classical in
theorem PosSemidef.sqrt_gram {B : Type*} [Fintype B] {ρ : Matrix B B ℂ}
    (hp : ρ.PosSemidef) : CFC.sqrt ρ * (CFC.sqrt ρ)ᴴ = ρ := by
  rw [conjTranspose_cfc_sqrt, CFC.sqrt_mul_sqrt_self ρ hp.nonneg]

private theorem rootFidelity_le_swap (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    rootFidelity ρ σ ≤ rootFidelity σ ρ := by
  obtain ⟨Y, hY, he⟩ := exists_purification_overlap hρ.sqrt_gram hσ le_rfl
  have h := re_trace_mul_conjTranspose_le_rootFidelity hY hρ.sqrt_gram
  rw [← show (CFC.sqrt ρ * Yᴴ)ᴴ = Y * (CFC.sqrt ρ)ᴴ by
    rw [conjTranspose_mul, conjTranspose_conjTranspose], trace_conjTranspose, he] at h
  exact h

theorem rootFidelity_comm (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    rootFidelity ρ σ = rootFidelity σ ρ :=
  le_antisymm (rootFidelity_le_swap hρ hσ) (rootFidelity_le_swap hσ hρ)

omit [DecidableEq A] in
private theorem norm_of_trace_vec {ψ : A → ℂ} (h : (vecMulVec ψ (star ψ)).trace = 1) :
    ‖(WithLp.toLp 2 ψ : EuclideanSpace ℂ A)‖ = 1 := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), EuclideanSpace.inner_toLp_toLp,
    ← trace_vecMulVec, h, RCLike.one_re, Real.sqrt_one]

/-- **Fuchs–van de Graaf, upper bound.** Apply the pure-state
trace-distance formula to an optimal purification pair and trace
out the environment. Root fidelity is unsquared here. -/
theorem traceDistance_le_sqrt_one_sub_rootFidelity_sq
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (ht : ρ.trace = 1) (hs : σ.trace = 1) :
    traceDistance ρ σ ≤ Real.sqrt (1 - rootFidelity ρ σ ^ 2) := by
  obtain ⟨Y, hY, he⟩ := exists_purification_overlap hρ.sqrt_gram hσ le_rfl
  let ψ := fun i : A × A => CFC.sqrt ρ i.1 i.2
  let φ := fun i : A × A => Y i.1 i.2
  have hψ : partialTraceRight (vecMulVec ψ (star ψ)) = ρ := by
    rw [partialTraceRight_vecMulVec_eq]
    exact hρ.sqrt_gram
  have hφ : partialTraceRight (vecMulVec φ (star φ)) = σ := by
    rw [partialTraceRight_vecMulVec_eq]
    exact hY
  have hx : (vecMulVec ψ (star ψ)).trace = 1 := by
    rw [← trace_partialTraceRight, hψ, ht]
  have hy : (vecMulVec φ (star φ)).trace = 1 := by
    rw [← trace_partialTraceRight, hφ, hs]
  have hd := traceDistance_partialTraceRight_le
    (posSemidef_vecMulVec_self_star ψ).isHermitian (posSemidef_vecMulVec_self_star φ).isHermitian
    (hx.trans hy.symm)
  rw [hψ, hφ] at hd
  have hi : ⟪WithLp.toLp 2 ψ, WithLp.toLp 2 φ⟫_ℂ = (rootFidelity ρ σ : ℂ) := by
    rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm, star_dotProduct_eq_trace_conjTranspose_mul,
      trace_mul_comm]
    change (Y * (CFC.sqrt ρ)ᴴ).trace = _
    rw [← show (CFC.sqrt ρ * Yᴴ)ᴴ = Y * (CFC.sqrt ρ)ᴴ by
      rw [conjTranspose_mul, conjTranspose_conjTranspose], trace_conjTranspose, he]
    simp
  refine hd.trans_eq ?_
  have hu := traceDistance_vecMulVec_eq (norm_of_trace_vec hx) (norm_of_trace_vec hy)
  rw [hi, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hu
  exact hu

end Matrix
