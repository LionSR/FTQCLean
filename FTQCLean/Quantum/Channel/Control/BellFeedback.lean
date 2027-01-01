/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.EntanglementDistillation
import FTQCLean.Quantum.Channel.Control.FeedbackOutput
import QICLean.Channel.Schmidt.MaximalOverlap

/-!
# Bell pairs and classical corrections

A source distributes a maximally entangled state between data and
a controller. The controller makes one arbitrary joint measurement
and sends a label from `Ω`. The device applies the indicated unitary.
Failure can be announced separately.

We characterize all successful output ensembles by a single matrix
inequality and exhibit measurement operators on the controller's
half. This is the usual transpose construction for steering, here
with prescribed correction unitaries and subnormalized outputs.
-/

open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder

namespace BellPair

variable {A Ω : Type} [Fintype A] [DecidableEq A] [Fintype Ω]
    {U τ : Ω → Matrix A A ℂ} {σ : Matrix A A ℂ}

/-- The matrices `τ i` are successful outputs *after* correction,
weighted by their probabilities including the cost of acceptance.
Undoing the corrections must fit inside the data marginal. -/
structure Ensemble (U τ : Ω → Matrix A A ℂ) : Prop where
  unitary : ∀ i, U i ∈ unitaryGroup A ℂ
  positive : ∀ i, (τ i).PosSemidef
  marginal : ∑ i, (U i)ᴴ * τ i * U i ≤ (Fintype.card A : ℝ)⁻¹ • (1 : Matrix A A ℂ)

/-- Prepare `σ` using a fixed menu `U`. The trace of `σ` is the
success probability. A normalized target requires no rejection. -/
def CanPrepare (U : Ω → Matrix A A ℂ) (σ : Matrix A A ℂ) : Prop :=
  ∃ τ, Ensemble U τ ∧ ∑ i, τ i = σ

/-- Unnormalized data after a measurement operator `K` on the
controller and the corresponding unitary `V` on data. -/
noncomputable def branch (V K : Matrix A A ℂ) : Matrix A A ℂ :=
  let ψ := (V ⊗ₖ K) *ᵥ phiPlus A
  partialTraceRight (vecMulVec ψ (star ψ))

theorem branch_eq (V K : Matrix A A ℂ) :
    branch V K = (Fintype.card A : ℝ)⁻¹ • (V * (Kᴴ * K)ᵀ * Vᴴ) := by
  have h : schmidtCoeffMatrix ((V ⊗ₖ K) *ᵥ phiPlus A) = amp A • (V * Kᵀ) := by
    ext i j
    rw [schmidtCoeffMatrix_apply, kronecker_mulVec_phiPlus, bellOf_apply,
      ← transpose_apply (K * Vᵀ), transpose_mul, transpose_transpose, Matrix.smul_apply,
      smul_eq_mul, mul_comm]
  unfold branch
  rw [partialTraceRight_vecMulVec_eq, h, conjTranspose_smul, star_amp,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, amp_mul_amp, conjTranspose_mul, transpose_mul,
    transpose_conjTranspose, conjTranspose_transpose, ← Complex.coe_smul, Complex.ofReal_inv,
    Complex.ofReal_natCast]
  simp only [Matrix.mul_assoc]

omit [Fintype A] [DecidableEq A] in
private theorem transpose_mono {X Y : Matrix A A ℂ} (h : X ≤ Y) : Xᵀ ≤ Yᵀ := by
  rw [← sub_nonneg, ← transpose_sub]
  exact (nonneg_iff_posSemidef.mp (sub_nonneg.mpr h)).transpose.nonneg

private theorem undo_branch {V : Matrix A A ℂ} (hv : V ∈ unitaryGroup A ℂ) (K : Matrix A A ℂ) :
    Vᴴ * branch V K * V = (Fintype.card A : ℝ)⁻¹ • (Kᴴ * K)ᵀ := by
  have h : Vᴴ * V = 1 := hv.1
  rw [branch_eq, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h,
    Matrix.one_mul, Matrix.mul_assoc, h, Matrix.mul_one]

/-- **Physical realization.** A single Kraus operator per successful
message suffices. The leftover effect is the failure outcome. -/
theorem ensemble_iff [Nonempty A] :
    Ensemble U τ ↔ (∀ i, U i ∈ unitaryGroup A ℂ) ∧
      ∃ K : Ω → Matrix A A ℂ, ∑ i, (K i)ᴴ * K i ≤ 1 ∧ ∀ i, branch (U i) (K i) = τ i := by
  constructor
  · intro h
    let E i := (Fintype.card A : ℝ) • ((U i)ᴴ * τ i * U i)ᵀ
    have hp (i) : 0 ≤ E i :=
      (((h.positive i).conjTranspose_mul_mul_same (U i)).transpose.smul
        (Nat.cast_nonneg (Fintype.card A) : (0 : ℝ) ≤ _)).nonneg
    let K i := CFC.sqrt (E i)
    have hk (i) : (K i)ᴴ * K i = E i := by
      rw [show (K i)ᴴ = K i from (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq]
      exact CFC.sqrt_mul_sqrt_self _ (hp i)
    have ha : (Fintype.card A : ℝ) ≠ 0 := by positivity
    refine ⟨h.unitary, K, ?_, fun i => ?_⟩
    · simp only [hk, E, ← Finset.smul_sum, ← transpose_sum]
      have hl := smul_le_smul_of_nonneg_left (transpose_mono h.marginal)
        (Nat.cast_nonneg (Fintype.card A) : (0 : ℝ) ≤ _)
      rwa [transpose_smul, transpose_one, smul_inv_smul₀ ha] at hl
    · have hu : U i * (U i)ᴴ = 1 := (h.unitary i).2
      rw [branch_eq, hk]
      unfold E
      rw [transpose_smul, transpose_transpose,
        Matrix.mul_smul, Matrix.smul_mul, inv_smul_smul₀ ha, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, hu, Matrix.one_mul, Matrix.mul_assoc, hu, Matrix.mul_one]
  · rintro ⟨hu, K, hk, hb⟩
    refine ⟨hu, fun i => ?_, ?_⟩
    · rw [← hb, branch_eq]
      exact ((posSemidef_conjTranspose_mul_self _).transpose.mul_mul_conjTranspose_same _).smul
        (by positivity)
    · simp only [← hb, undo_branch (hu _), ← Finset.smul_sum, ← transpose_sum]
      apply smul_le_smul_of_nonneg_left _ (by positivity)
      simpa only [transpose_one] using transpose_mono hk

/-- A single successful label cannot increase any eigenvalue above
the uniform eigenvalue of the data marginal. -/
theorem Ensemble.le_uniform (h : Ensemble U τ) (i : Ω) :
    τ i ≤ (Fintype.card A : ℝ)⁻¹ • (1 : Matrix A A ℂ) := by
  have hi : (U i)ᴴ * τ i * U i ≤ (Fintype.card A : ℝ)⁻¹ • (1 : Matrix A A ℂ) :=
    (single_le_sum (f := fun j => (U j)ᴴ * τ j * U j)
      (fun j _ => ((h.positive j).conjTranspose_mul_mul_same _).nonneg)
      (mem_univ i)).trans h.marginal
  have hu : U i * (U i)ᴴ = 1 := (h.unitary i).2
  have hl := star_right_conjugate_le_conjugate hi (U i)
  rw [Matrix.star_eq_conjTranspose, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hu, Matrix.one_mul,
    Matrix.mul_assoc, hu, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, hu] at hl
  exact hl

/-- Bell preparation is an instance of the feedback converse.
Fixing any message leaves the same reference, the maximally
mixed state. -/
theorem Ensemble.feedback {a : ℝ} (h : Ensemble U τ)
    (ha : 0 < a) (ha' : a ≤ 1) (ht : σ.trace = 1) (hs : ∑ i, τ i = a • σ) :
    FeedbackOutput σ {(Fintype.card A : ℝ)⁻¹ • (1 : Matrix A A ℂ)} τ (fun _ => 1) a :=
  ⟨ha, ha', ht, hs, fun i => ⟨_, rfl,
    (FeedbackPath.start (PosSemidef.one.smul (by positivity))).select
      (h.positive i) (h.le_uniform i)⟩⟩

theorem CanPrepare.posSemidef (h : CanPrepare U σ) : σ.PosSemidef := by
  obtain ⟨τ, hτ, rfl⟩ := h
  exact posSemidef_sum _ fun i _ => hτ.positive i

/-- **Spectral cap for arbitrary unitary corrections.** With `M`
different corrections, the subnormalized state is at most
`(M / D) I` in the positive semidefinite order. -/
theorem CanPrepare.le_cap (h : CanPrepare U σ) :
    σ ≤ ((Fintype.card Ω : ℝ) / Fintype.card A) • (1 : Matrix A A ℂ) := by
  obtain ⟨τ, hτ, rfl⟩ := h
  refine (sum_le_sum fun i (_ : i ∈ univ) => hτ.le_uniform i).trans_eq ?_
  rw [sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, div_eq_mul_inv]

/-- A normalized ensemble admits a complete measurement preserving
each branch, including those of weight zero. -/
theorem Ensemble.realize [Nonempty A] (hτ : Ensemble U τ) (ht : (∑ i, τ i).trace = 1) :
    ∃ K : Ω → Matrix A A ℂ, ∑ i, (K i)ᴴ * K i = 1 ∧ ∀ i, branch (U i) (K i) = τ i := by
  obtain ⟨hu, K, hk, hb⟩ := ensemble_iff.mp hτ
  refine ⟨K, ?_, hb⟩
  have he (i) : (τ i).trace = (Fintype.card A : ℂ)⁻¹ * ((K i)ᴴ * K i).trace := by
    have hu' : (U i)ᴴ * U i = 1 := (hu i).1
    rw [← hb, branch_eq, trace_smul, trace_mul_comm, ← Matrix.mul_assoc, hu',
      Matrix.one_mul, trace_transpose, ← Complex.coe_smul, Complex.ofReal_inv,
      Complex.ofReal_natCast, smul_eq_mul]
  rw [trace_sum] at ht
  simp_rw [he] at ht
  have ha : (Fintype.card A : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [← Finset.mul_sum, inv_mul_eq_iff_eq_mul₀ ha, mul_one] at ht
  apply Eq.symm
  rw [← sub_eq_zero, ← (le_iff.mp hk).trace_eq_zero_iff, trace_sub,
    trace_one, trace_sum, ht, sub_self]

/-- A normalized output admits a complete measurement with exactly
the prescribed alphabet. Zero effects are allowed. -/
theorem CanPrepare.realize [Nonempty A] (h : CanPrepare U σ) (ht : σ.trace = 1) :
    ∃ K : Ω → Matrix A A ℂ, ∑ i, (K i)ᴴ * K i = 1 ∧
      ∑ i, branch (U i) (K i) = σ := by
  obtain ⟨τ, hτ, rfl⟩ := h
  obtain ⟨K, hk, hb⟩ := hτ.realize ht
  exact ⟨K, hk, sum_congr rfl fun i _ => hb i⟩

end BellPair
