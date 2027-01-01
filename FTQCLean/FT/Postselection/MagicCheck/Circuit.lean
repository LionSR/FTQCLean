/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Postselection.MagicCheck.Steane

/-!
# The `T` layers of the `H_XY` check, and single faults

`tN = T^{⊗ 7}` with `T = diag(1, ω)`. Then `H_XY^{⊗ 7} = tN X^{⊗ 7} tN†` (`hxyN_eq`), so the
state `tN† |m̄⟩` between the two `T` layers is fixed by `X^{⊗ 7}` (`xAll_mulVec_v`).

A data Pauli `F` between the layers acts after them as `tN F tN†`, an operator with the support
of `F` (`isSupportedOn_conj`). If that support carries no nonzero vector of the Hamming kernel
of `tri7`, the code detects it (`detects_of_noKernel`), so the code part of the output has no
component orthogonal to the magic state (`wrong_eq_zero`).
-/

open Matrix Finset Pauli Cultivation ColorCode2D

namespace CheckCircuit

/-- The phase of `T = diag(1, ω)` at a bit. -/
noncomputable def tb (b : F2) : ℂ := if b = 0 then 1 else omega

theorem star_tb_mul (b : F2) : star (tb b) * tb b = 1 := by
  rcases F2.eq_zero_or_eq_one b with rfl | rfl
  · simp [tb]
  · simp [tb, star_omega, inv_mul_cancel₀ omega_ne_zero]

/-- **`T^{⊗ 7}`**. -/
noncomputable def tN : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ := diagonal fun x => ∏ i, tb (x i)

theorem tN_unitary : tNᴴ * tN = 1 := by
  rw [tN, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext x
  simp only [Pi.star_apply, star_prod, ← prod_mul_distrib]
  exact prod_eq_one fun i _ => star_tb_mul _

/-- `X` on every data qubit. -/
def xAll : Pauli (Fin 7) := ⟨1, 0, 0⟩

theorem prod_tb (x : Fin 7 → F2) : ∏ i, tb (x i) = omega ^ hammingNorm x := by
  classical
  rw [show (fun i => tb (x i)) = fun i => if x i ≠ 0 then omega else 1 from
    funext fun i => by rcases F2.eq_zero_or_eq_one (x i) with h | h <;> simp [tb, h],
    prod_ite, prod_const_one, mul_one, prod_const, hammingNorm]

/-- **`H_XY^{⊗ 7} = T^{⊗ 7} X^{⊗ 7} T^{†⊗ 7}`**, with no phase. -/
theorem hxyN_eq : hxyN (Fin 7) = tN * toMatrix xAll * tNᴴ := by
  ext r s
  rw [CheckSteane.hxyN_apply, tN, diagonal_conjTranspose, mul_diagonal, diagonal_mul,
    toMatrix_apply, prod_tb, Pi.star_apply, prod_tb]
  simp only [xAll, ZMod.val_zero, pow_zero, zero_dotProduct, one_mul, star_pow, star_omega]
  split_ifs with h1 h2 h2
  · have hn := hammingNorm_add_one r
    rw [Fintype.card_fin] at hn ⊢
    have h7 : omega⁻¹ ^ 7 = omega⁻¹ ^ hammingNorm (r + 1) * omega⁻¹ ^ hammingNorm r := by
      rw [← pow_add, hn]
    rw [← h1, h7, ← omega_sq, ← pow_mul]
    field_simp [omega_ne_zero]
    rw [pow_mul, sq]
    rw [← mul_pow, one_div, ← mul_assoc, inv_mul_cancel₀ omega_ne_zero, one_mul]
  · exact absurd (by rw [← h1, add_assoc, show (1 : Fin 7 → F2) + 1 = 0 from
      funext fun _ => rfl, add_zero]) h2
  · exact absurd (by rw [h2, add_assoc, show (1 : Fin 7 → F2) + 1 = 0 from
      funext fun _ => rfl, add_zero]) h1
  · simp

/-- The magic state of `tri7`. -/
noncomputable abbrev mag : (Fin 7 → F2) → ℂ := magic tri7.toCSSCode

/-- **The state between the `T` layers is fixed by `X^{⊗ 7}`.** -/
theorem xAll_mulVec_v : toMatrix xAll *ᵥ (tNᴴ *ᵥ mag) = tNᴴ *ᵥ mag := by
  have h : (tN * toMatrix xAll * tNᴴ) *ᵥ mag = mag := by
    rw [← hxyN_eq, mag, magic, Matrix.mulVec_add, Matrix.mulVec_smul,
      hxyN_mulVec_cosetState_zero tri7.toCSSCode tri7_isDoublyEven,
      hxyN_mulVec_cosetState_one tri7.toCSSCode tri7_isDoublyEven, smul_smul, inv_pow,
      mul_inv_cancel₀ (pow_ne_zero _ omega_ne_zero), one_smul, add_comm]
  have key : tNᴴ *ᵥ ((tN * toMatrix xAll * tNᴴ) *ᵥ mag) = toMatrix xAll *ᵥ (tNᴴ *ᵥ mag) := by
    rw [mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, tN_unitary, Matrix.one_mul,
      ← mulVec_mulVec]
  rw [← key, h]

/-! ### Single faults between the `T` layers -/

/-- **Conjugation by `T^{⊗ 7}` preserves the support.** -/
theorem isSupportedOn_conj {A : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ} {S : Finset (Fin 7)}
    (hA : A.IsSupportedOn (X := fun _ => F2) S) :
    (tN * A * tNᴴ).IsSupportedOn (X := fun _ => F2) S := by
  have he : ∀ σ τ : Fin 7 → F2, (tN * A * tNᴴ) σ τ = A σ τ * ∏ i, tb (σ i) * star (tb (τ i)) :=
    fun σ τ => by
      rw [tN, diagonal_conjTranspose, mul_diagonal, diagonal_mul, prod_mul_distrib]
      simp only [Pi.star_apply, star_prod]
      ring
  constructor
  · intro σ τ h; rw [he, hA.1 σ τ h, zero_mul]
  · intro σ τ σ' τ' h1 h2 h3 h4
    rw [he σ τ, he σ' τ', hA.2 σ τ σ' τ' h1 h2 h3 h4]
    refine congrArg _ (prod_congr rfl fun i _ => ?_)
    by_cases hi : i ∈ S
    · rw [h1 i hi, h2 i hi]
    · rw [h3 i hi, h4 i hi, mul_comm, star_tb_mul, mul_comm, star_tb_mul]

/-- **Operators on a set without a nonzero Hamming codeword are detected by `tri7`.** -/
theorem detects_of_noKernel {S : Finset (Fin 7)}
    (hS : ∀ x : Fin 7 → F2, (∀ i ∉ S, x i = 0) → tri7.checkMatrix *ᵥ x = 0 → x = 0) :
    QCode.Detects tri7.toStabCode.codeSpace (supportedOperators (fun _ : Fin 7 => F2) S) := by
  have hspan := GenPauli.span_toMatrix_support_subset (φ := F2.toPhase) phaseChar
    isPrimitive_phaseChar_toPhase (K := F2) S
  have : (supportedOperators (fun _ : Fin 7 => F2) S : Set (Matrix _ _ ℂ)) =
      ((Submodule.span ℂ (toMatrix '' {P : Pauli (Fin 7) | P.support ⊆ S}) :
        Submodule ℂ _) : Set (Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ)) := by
    rw [hspan]; rfl
  rw [this, QCode.detects_span_iff]
  rintro _ ⟨P, hP, rfl⟩
  refine StabCode.toMatrix_mem_detectable_iff.2 fun hN => ?_
  have hN' := (CSSCode.mem_normalizer_ofCheck _ _ _).1 hN
  have h0 : ∀ i ∉ S, P.x i = 0 ∧ P.z i = 0 := fun i hi => by
    have h' : GenPauli.toSymp P (Sum.inl i) = 0 ∧ GenPauli.toSymp P (Sum.inr i) = 0 := by
      simpa [GenPauli.support_def, Symp.mem_support] using fun h => hi (hP h)
    exact h'
  have hx := hS _ (fun i hi => (h0 i hi).1) hN'.1
  have hz := hS _ (fun i hi => (h0 i hi).2) hN'.2
  exact CSSCode.mem_hat_toStabCode.2 ⟨by simp [hx], by simp [hz]⟩

theorem mag_mem : mag ∈ tri7.toStabCode.codeSpace :=
  Submodule.add_mem _ (CSSCode.cosetState_mem_codeSpace (zero_mem _))
    (Submodule.smul_mem _ _ (CSSCode.cosetState_mem_codeSpace
      (one_mem_dual_C_Z _ tri7.isSelfDual tri7_isDoublyEven)))

/-- **A single fault between the `T` layers leaves no wrong magic component**, when the support
of the frame `F` or of `F X^{⊗ 7}` carries no nonzero Hamming codeword. -/
theorem wrong_eq_zero (F : Pauli (Fin 7)) {S : Finset (Fin 7)}
    (hFS : F.support ⊆ S ∨ (F * xAll).support ⊆ S)
    (hS : ∀ x : Fin 7 → F2, (∀ i ∉ S, x i = 0) → tri7.checkMatrix *ᵥ x = 0 → x = 0)
    {φ : (Fin 7 → F2) → ℂ} (hφ : φ ∈ tri7.toStabCode.codeSpace) (hφm : star φ ⬝ᵥ mag = 0) :
    star φ ⬝ᵥ (tN *ᵥ (toMatrix F *ᵥ (tNᴴ *ᵥ mag))) = 0 := by
  obtain ⟨F', hF', hv⟩ : ∃ F' : Pauli (Fin 7), F'.support ⊆ S ∧
      toMatrix F *ᵥ (tNᴴ *ᵥ mag) = toMatrix F' *ᵥ (tNᴴ *ᵥ mag) := by
    rcases hFS with h | h
    · exact ⟨F, h, rfl⟩
    · exact ⟨F * xAll, h, by rw [map_mul, ← mulVec_mulVec, xAll_mulVec_v]⟩
  obtain ⟨c, hc⟩ := detects_of_noKernel hS
    (isSupportedOn_conj ((Pauli.isSupportedOn_toMatrix F').mono hF'))
  have := hc φ hφ mag mag_mem
  rw [hφm, mul_zero, ← mulVec_mulVec, ← mulVec_mulVec] at this
  rw [hv, this]

end CheckCircuit
