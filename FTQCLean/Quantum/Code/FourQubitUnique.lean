/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.MagicTwirl
import FTQCLean.Codes.Quantum.Small
import FTQCLean.Codes.Quantum.SteaneTransversalClifford
import FTQCLean.Quantum.Code.Equivalence
import FTQCLean.Stabilizer.Hilbert.AncillaMeasurement
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import FTQCLean.Quantum.Code.FourQubitProduct

/-!
# Every `((4, 4, 2))` code is the `[[4, 2, 2]]` code up to single-qubit unitaries

Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Section 8.2.2, p. 134, states that the five-qubit code is unique up to single-qubit unitaries.
The proof for general codes uses the classification of the `((4, 4, 2))` codes (E. M. Rains,
*Quantum codes of minimum distance two*, IEEE Trans. Inform. Theory 45 (1999)), which this file
completes from `Code442.exists_maxEntangled_span`: an orthonormal basis of maximally entangled
two-qubit vectors is carried to the four Bell vectors, up to scalars, by a unitary on each
qubit, and the span of the four products of a Bell vector with itself is the code space of the
`[[4, 2, 2]]` code of Section 5.1.

The file also determines the products of one-qubit reflections that fix the `[[4, 2, 2]]`
code: only `± X⊗X⊗X⊗X`, `± Y⊗Y⊗Y⊗Y`, `± Z⊗Z⊗Z⊗Z` with the signs distributed over the factors.
This is what makes the one-qubit frames of the slices of a `((5, 2, 3))` code rigid.

## Main definitions

* `Code442.bell`: the four Bell vectors `|00⟩ ± |11⟩`, `|01⟩ ± |10⟩` (not normalized).
* `Code442.pauliMat`: the Pauli matrices `X`, `Y`, `Z` indexed by `Fin 3`.
* `Code442.IsReflection M`: `M` is a Hermitian `2 × 2` matrix of trace zero and square one.

## Main statements

* `Code442.exists_localUnitary_bell`: the Bell lemma.
* `Code442.span_pairProd_bell`: the span of `bell s ⊗ bell s` is the `[[4, 2, 2]]` code space.
* `Code442.exists_localUnitary_eq_code422`: every `((4, 4, 2))` code is the `[[4, 2, 2]]` code
  up to a unitary on each qubit.
* `Code442.eq_pauliMat_of_fix_code422`: the product reflections fixing the `[[4, 2, 2]]` code.
-/

open Matrix Module MagicTwirl SteaneTransversal
open scoped ComplexOrder

namespace Code442

attribute [local simp] F2.add_self

/-- **The four Bell vectors** `|00⟩ + |11⟩`, `|00⟩ - |11⟩`, `|01⟩ + |10⟩`, `|01⟩ - |10⟩`,
not normalized. -/
def bell : Fin 4 → (Fin 2 → F2) → ℂ
  | 0 => fun x => if x 0 = x 1 then 1 else 0
  | 1 => fun x => if x 0 = x 1 then (-1) ^ (x 0).val else 0
  | 2 => fun x => if x 0 = x 1 then 0 else 1
  | 3 => fun x => if x 0 = x 1 then 0 else (-1) ^ (x 0).val

/-- The Pauli matrices `X`, `Y`, `Z`, in this order. -/
noncomputable def pauliMat : Fin 3 → Matrix F2 F2 ℂ :=
  ![sigmaX, sigmaY, sigmaZ]

/-- **A one-qubit reflection**: a Hermitian matrix of trace zero and square one, that is,
`n_x X + n_y Y + n_z Z` for a real unit vector `n`. -/
def IsReflection (M : Matrix F2 F2 ℂ) : Prop :=
  M.IsHermitian ∧ M.trace = 0 ∧ M * M = 1

/-- The splitting of a configuration of four qubits into its restrictions to the pairs `{0, 1}`
and `{2, 3}`. -/
def pairSplit : (Fin 4 → F2) ≃ (Fin 2 → F2) × (Fin 2 → F2) where
  toFun x := (![x 0, x 1], ![x 2, x 3])
  invFun p := ![p.1 0, p.1 1, p.2 0, p.2 1]
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv p := by
    obtain ⟨a, b⟩ := p
    ext i <;> fin_cases i <;> rfl

/-- A product of four one-qubit matrices acts on a product of two pairs through its two
halves. -/
theorem piKron_mulVec_pairProd (W : Fin 4 → Matrix F2 F2 ℂ) (β γ : (Fin 2 → F2) → ℂ) :
    piKron W *ᵥ pairProd β γ =
      pairProd (piKron ![W 0, W 1] *ᵥ β) (piKron ![W 2, W 3] *ᵥ γ) := by
  ext x
  simp only [mulVec, dotProduct, pairProd]
  rw [Finset.sum_mul_sum, ← Finset.sum_product', Finset.univ_product_univ]
  refine Fintype.sum_equiv pairSplit _ _ fun y => ?_
  simp only [pairSplit, Equiv.coe_fn_mk, piKron_apply, Fin.prod_univ_four, Fin.prod_univ_two]
  simp
  ring

/-- Scalars pull out of the two factors of a product of pairs. -/
theorem pairProd_smul (c c' : ℂ) (β γ : (Fin 2 → F2) → ℂ) :
    pairProd (c • β) (c' • γ) = (c * c') • pairProd β γ := by
  ext x
  simp only [pairProd, Pi.smul_apply, smul_eq_mul]
  ring

/-- For traceless `2 × 2` matrices, `A B + B A = tr (A B)`. -/
theorem mul_add_mul_of_trace_eq_zero {A B : Matrix F2 F2 ℂ} (hA : A.trace = 0)
    (hB : B.trace = 0) : A * B + B * A = (A * B).trace • (1 : Matrix F2 F2 ℂ) := by
  simp only [Matrix.trace, Matrix.diag, F2.sum_eq] at hA hB ⊢
  have hA' : A 1 1 = -A 0 0 := by linear_combination hA
  have hB' : B 1 1 = -B 0 0 := by linear_combination hB
  ext i j
  rcases F2.eq_zero_or_eq_one i with rfl | rfl <;> rcases F2.eq_zero_or_eq_one j with rfl | rfl <;>
    simp [Matrix.mul_apply, F2.sum_eq, hA', hB'] <;> ring

/-- A traceless unitary `2 × 2` matrix squares to a nonzero scalar `κ`, and its adjoint is
`κ⁻¹ P`. -/
theorem exists_mul_self_eq_smul {P : Matrix F2 F2 ℂ} (hu : Pᴴ * P = 1) (ht : P.trace = 0) :
    ∃ κ : ℂ, κ ≠ 0 ∧ P * P = κ • (1 : Matrix F2 F2 ℂ) ∧ Pᴴ = κ⁻¹ • P := by
  have h := mul_add_mul_of_trace_eq_zero ht ht
  set κ := (P * P).trace / 2
  have hsq : P * P = κ • (1 : Matrix F2 F2 ℂ) := by
    have : (2 : ℂ) • (P * P) = (2 * κ) • (1 : Matrix F2 F2 ℂ) := by
      rw [two_smul, h, show 2 * κ = (P * P).trace by simp [κ]; ring]
    rw [mul_smul] at this
    exact smul_right_injective _ two_ne_zero this
  have hκ : κ ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hsq
    have : P = 0 := by rw [← Matrix.one_mul P, ← hu, Matrix.mul_assoc, hsq, Matrix.mul_zero]
    rw [this, Matrix.mul_zero] at hu
    exact zero_ne_one hu
  refine ⟨κ, hκ, hsq, ?_⟩
  calc Pᴴ = Pᴴ * (κ⁻¹ • (P * P)) := by
        rw [hsq, smul_smul, inv_mul_cancel₀ hκ, one_smul, Matrix.mul_one]
    _ = κ⁻¹ • P := by rw [Matrix.mul_smul, ← Matrix.mul_assoc, hu, Matrix.one_mul]

/-- Every `2 × 2` complex matrix has a unit eigenvector. -/
theorem exists_unit_eigenvector (M : Matrix F2 F2 ℂ) :
    ∃ μ : ℂ, ∃ e : F2 → ℂ, star e ⬝ᵥ e = 1 ∧ M *ᵥ e = μ • e := by
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue M.mulVecLin
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hMv : M *ᵥ v = μ • v := by
    rw [← Matrix.mulVecLin_apply]; exact Module.End.mem_eigenspace_iff.1 hv.1
  have hr0 : star v ⬝ᵥ v ≠ 0 := fun h => hv.2 (dotProduct_star_self_eq_zero.1 h)
  have hpos := dotProduct_star_self_nonneg v
  have hre : star v ⬝ᵥ v = ((star v ⬝ᵥ v).re : ℂ) :=
    (Complex.ext rfl (by simp [(Complex.nonneg_iff.1 hpos).2.symm]))
  set s : ℂ := (Real.sqrt (star v ⬝ᵥ v).re : ℂ)
  have hs : star s * s = star v ⬝ᵥ v := by
    rw [hre]
    simp only [s, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
    rw [Real.mul_self_sqrt (Complex.nonneg_iff.1 hpos).1]
  have hs0 : s ≠ 0 := by
    intro h; rw [h, mul_zero] at hs; exact hr0 hs.symm
  refine ⟨μ, s⁻¹ • v, ?_, ?_⟩
  · rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← hs, star_inv₀]
    have : star s ≠ 0 := star_ne_zero.2 hs0
    field_simp
  · rw [mulVec_smul, hMv, smul_comm]

/-- Moving a matrix across the inner product `⟨u, v⟩ = star u ⬝ᵥ v`. -/
theorem star_mulVec_dotProduct (M : Matrix F2 F2 ℂ) (u v : F2 → ℂ) :
    star (M *ᵥ u) ⬝ᵥ v = star u ⬝ᵥ (Mᴴ *ᵥ v) := by
  rw [star_mulVec, dotProduct_mulVec]

/-- The matrix whose rows are the conjugates of the vectors `e 0`, `e 1`. -/
def frameMat (e : F2 → F2 → ℂ) : Matrix F2 F2 ℂ :=
  Matrix.of fun i a => star (e i a)

/-- Conjugating by `frameMat e` gives the matrix of inner products `⟨e i, M e j⟩`. -/
theorem frameMat_mul_mul (e : F2 → F2 → ℂ) (M : Matrix F2 F2 ℂ) :
    frameMat e * M * (frameMat e)ᴴ = Matrix.of fun i j => star (e i) ⬝ᵥ (M *ᵥ e j) := by
  ext i j
  simp only [frameMat, Matrix.mul_apply, conjTranspose_apply, of_apply, star_star, dotProduct,
    mulVec, Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

/-- **A unitary frame for two anticommuting traceless unitaries**: they become nonzero
multiples of `Z` and `X`. -/
theorem exists_frame {P₁ P₂ : Matrix F2 F2 ℂ} (hu₁ : P₁ᴴ * P₁ = 1) (hu₂ : P₂ᴴ * P₂ = 1)
    (ht₂ : P₂.trace = 0) (hanti : P₁ * P₂ = -(P₂ * P₁)) :
    ∃ W : Matrix F2 F2 ℂ, W * Wᴴ = 1 ∧ ∃ μ ν : ℂ, μ ≠ 0 ∧ ν ≠ 0 ∧
      W * P₁ * Wᴴ = μ • xzMat 0 1 ∧ W * P₂ * Wᴴ = ν • xzMat 1 0 := by
  obtain ⟨κ, hκ, hsq, -⟩ := exists_mul_self_eq_smul hu₂ ht₂
  obtain ⟨ν, hν⟩ := IsAlgClosed.exists_pow_nat_eq κ two_pos
  obtain ⟨μ, e₀, he₀, hP₁e₀⟩ := exists_unit_eigenvector P₁
  set f := P₂ *ᵥ e₀ with hf
  have hff : star f ⬝ᵥ f = 1 := by
    rw [star_mulVec_dotProduct, mulVec_mulVec, hu₂, one_mulVec, he₀]
  have hP₂f : P₂ *ᵥ f = κ • e₀ := by
    rw [hf, mulVec_mulVec, hsq, smul_mulVec, one_mulVec]
  have hP₁f : P₁ *ᵥ f = -μ • f := by
    rw [hf, mulVec_mulVec, hanti, neg_mulVec, ← mulVec_mulVec, hP₁e₀, mulVec_smul, neg_smul]
  have hμ : star μ * μ = 1 := by
    have h := star_mulVec_dotProduct P₁ e₀ (P₁ *ᵥ e₀)
    rw [mulVec_mulVec, hu₁, one_mulVec, he₀, hP₁e₀, star_smul, smul_dotProduct,
      dotProduct_smul, he₀] at h
    simpa [mul_comm] using h
  have hκ1 : star κ * κ = 1 := by
    have h : star (P₂ *ᵥ f) ⬝ᵥ (P₂ *ᵥ f) = 1 := by
      rw [star_mulVec_dotProduct, mulVec_mulVec, hu₂, one_mulVec, hff]
    rw [hP₂f, star_smul, smul_dotProduct, dotProduct_smul, he₀] at h
    simpa [mul_comm] using h
  have hν1 : star ν * ν = 1 := by
    have h1 : (Complex.normSq κ : ℂ) = 1 := by rw [Complex.normSq_eq_conj_mul_self]; exact hκ1
    have h2 : Complex.normSq ν ^ 2 = 1 := by
      rw [← map_pow, hν]; exact_mod_cast h1
    have h3 := (pow_eq_one_iff_of_nonneg (Complex.normSq_nonneg ν) two_ne_zero).1 h2
    rw [show star ν = (starRingEnd ℂ) ν from rfl, ← Complex.normSq_eq_conj_mul_self, h3,
      Complex.ofReal_one]
  have hν0 : ν ≠ 0 := by rintro rfl; simp at hν1
  have hμ0 : μ ≠ 0 := by rintro rfl; simp at hμ
  have ht : star e₀ ⬝ᵥ f = 0 := by
    have hadj : P₁ᴴ *ᵥ e₀ = star μ • e₀ := by
      have h : μ • (P₁ᴴ *ᵥ e₀) = e₀ := by
        rw [← mulVec_smul, ← hP₁e₀, mulVec_mulVec, hu₁, one_mulVec]
      calc P₁ᴴ *ᵥ e₀ = (star μ * μ) • (P₁ᴴ *ᵥ e₀) := by rw [hμ, one_smul]
        _ = star μ • e₀ := by rw [mul_smul, h]
    have h := star_mulVec_dotProduct P₁ᴴ e₀ f
    rw [conjTranspose_conjTranspose, hadj, hP₁f, star_smul, smul_dotProduct, dotProduct_smul,
      star_star, smul_eq_mul, smul_eq_mul] at h
    have h2 : (2 * μ) * (star e₀ ⬝ᵥ f) = 0 := by linear_combination h
    exact (mul_eq_zero.1 h2).resolve_left (mul_ne_zero two_ne_zero hμ0)
  set e₁ := ν⁻¹ • f with he₁
  have o01 : star e₀ ⬝ᵥ e₁ = 0 := by rw [he₁, dotProduct_smul, ht, smul_zero]
  have o10 : star e₁ ⬝ᵥ e₀ = 0 := by rw [star_dotProduct, o01, star_zero]
  have o11 : star e₁ ⬝ᵥ e₁ = 1 := by
    rw [he₁, star_smul, smul_dotProduct, dotProduct_smul, hff, smul_eq_mul, smul_eq_mul,
      star_inv₀, mul_one, ← mul_inv, hν1, inv_one]
  have hP₂e₀ : P₂ *ᵥ e₀ = ν • e₁ := by rw [he₁, smul_smul, mul_inv_cancel₀ hν0, one_smul]
  have hP₂e₁ : P₂ *ᵥ e₁ = ν • e₀ := by
    rw [he₁, mulVec_smul, hP₂f, smul_smul, ← hν]
    congr 1
    field_simp
  have hP₁e₁ : P₁ *ᵥ e₁ = -μ • e₁ := by rw [he₁, mulVec_smul, hP₁f, smul_comm]
  refine ⟨frameMat fun i => if i = 0 then e₀ else e₁, ?_, μ, ν, hμ0, hν0, ?_, ?_⟩
  · have h := frameMat_mul_mul (fun i => if i = 0 then e₀ else e₁) 1
    rw [Matrix.mul_one] at h
    rw [h]
    ext i j
    rcases F2.eq_zero_or_eq_one i with rfl | rfl <;> rcases F2.eq_zero_or_eq_one j with rfl | rfl
      <;>
      simp [he₀, o01, o10, o11]
  · rw [frameMat_mul_mul]
    ext i j
    rcases F2.eq_zero_or_eq_one i with rfl | rfl <;> rcases F2.eq_zero_or_eq_one j with rfl | rfl
      <;>
      simp [hP₁e₀, hP₁e₁, he₀, o01, o10, o11, xzMat_apply]
  · rw [frameMat_mul_mul]
    ext i j
    rcases F2.eq_zero_or_eq_one i with rfl | rfl <;> rcases F2.eq_zero_or_eq_one j with rfl | rfl
      <;>
      simp [hP₂e₀, hP₂e₁, he₀, o01, o10, o11, xzMat_apply]

/-- A unitary `2 × 2` matrix trace-orthogonal to `1`, `Z` and `X` is a nonzero multiple of
`X Z`. -/
theorem exists_eq_smul_xzMat_one_one {Q : Matrix F2 F2 ℂ} (hu : Qᴴ * Q = 1)
    (ht : Q.trace = 0) (hz : (Qᴴ * xzMat 0 1).trace = 0) (hx : (Qᴴ * xzMat 1 0).trace = 0) :
    ∃ l : ℂ, l ≠ 0 ∧ Q = l • xzMat 1 1 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, F2.sum_eq, conjTranspose_apply,
    xzMat_apply] at ht hz hx
  simp only [RCLike.star_def, add_zero, ↓reduceIte, mul_zero, ZMod.val_zero, pow_zero, mul_one,
    one_ne_zero, zero_ne_one, (ZMod.val_one 2), pow_one, mul_neg, zero_add,
      (F2.add_self 1)] at hz hx
  have hz' : Q 0 0 - Q 1 1 = 0 := by
    have := congrArg (starRingEnd ℂ) hz; simp at this; linear_combination this
  have hx' : Q 1 0 + Q 0 1 = 0 := by
    have := congrArg (starRingEnd ℂ) hx; simp at this; linear_combination this
  have h00 : Q 0 0 = 0 := by linear_combination (ht + hz') / 2
  have h11 : Q 1 1 = 0 := by linear_combination (ht - hz') / 2
  have heq : Q = (-Q 0 1) • xzMat 1 1 := by
    ext i j
    rcases F2.eq_zero_or_eq_one i with rfl | rfl <;> rcases F2.eq_zero_or_eq_one j with rfl | rfl
      <;>
      simp [xzMat_apply, h00, h11]
    linear_combination hx'
  refine ⟨-Q 0 1, fun h => ?_, heq⟩
  rw [h, zero_smul] at heq
  rw [heq, Matrix.mul_zero] at hu
  exact zero_ne_one hu

/-- The matrix of coefficients of `(U 0 ⊗ U 1) β` is `U 0 B (U 1)ᵀ`. -/
theorem coeffMatrix_piKron_mulVec (U : Fin 2 → Matrix F2 F2 ℂ) (β : (Fin 2 → F2) → ℂ) :
    coeffMatrix (piKron U *ᵥ β) = U 0 * coeffMatrix β * (U 1)ᵀ := by
  ext a c
  simp only [coeffMatrix, of_apply, mulVec, dotProduct, piKron_apply, Fin.prod_univ_two,
    Matrix.mul_apply, transpose_apply, Finset.sum_mul]
  rw [← Fintype.sum_equiv (piFinTwoEquiv fun _ => F2).symm (fun p => U 0 a p.1 * U 1 c p.2 *
    β ![p.1, p.2]) _ (fun p => rfl)]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

/-- The inner product of two two-qubit vectors is the trace pairing of their matrices of
coefficients. -/
theorem star_dotProduct_eq_trace (β β' : (Fin 2 → F2) → ℂ) :
    star β ⬝ᵥ β' = ((coeffMatrix β)ᴴ * coeffMatrix β').trace := by
  simp only [dotProduct, Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply,
    coeffMatrix, of_apply, Pi.star_apply]
  rw [← Fintype.sum_equiv (piFinTwoEquiv fun _ => F2).symm (fun p => star (β ![p.1, p.2]) *
    β' ![p.1, p.2]) _ (fun p => rfl), Fintype.sum_prod_type, Finset.sum_comm]

/-- A two-qubit vector is determined by its matrix of coefficients. -/
theorem eq_of_coeffMatrix_eq {β β' : (Fin 2 → F2) → ℂ} (h : coeffMatrix β = coeffMatrix β') :
    β = β' := by
  funext x
  have hx : ![x 0, x 1] = x := by funext i; fin_cases i <;> rfl
  have := congrFun (congrFun h (x 0)) (x 1)
  simpa only [coeffMatrix, of_apply, hx] using this

/-- The matrix of coefficients of a multiple. -/
theorem coeffMatrix_smul (c : ℂ) (β : (Fin 2 → F2) → ℂ) :
    coeffMatrix (c • β) = c • coeffMatrix β := rfl

/-- The matrices of coefficients of the Bell vectors: `1`, `Z`, `X` and `-X Z`. -/
theorem coeffMatrix_bell :
    coeffMatrix (bell 0) = 1 ∧ coeffMatrix (bell 1) = xzMat 0 1 ∧
      coeffMatrix (bell 2) = xzMat 1 0 ∧ coeffMatrix (bell 3) = -xzMat 1 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · ext a c
    rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rcases F2.eq_zero_or_eq_one c with rfl | rfl
      <;>
      simp [coeffMatrix, bell, xzMat_apply]

/-- Conjugation by a unitary preserves the trace pairing. -/
theorem trace_conj_pairing {W A B : Matrix F2 F2 ℂ} (hW : Wᴴ * W = 1) :
    ((W * A * Wᴴ)ᴴ * (W * B * Wᴴ)).trace = (Aᴴ * B).trace := by
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
  calc (W * (Aᴴ * Wᴴ) * (W * B * Wᴴ)).trace = (W * (Aᴴ * (Wᴴ * W) * B) * Wᴴ).trace := by
        simp only [Matrix.mul_assoc]
    _ = (Aᴴ * B).trace := by
        rw [hW, Matrix.mul_one, Matrix.trace_mul_cycle, hW, Matrix.one_mul]

/-- **The Bell lemma.** Four pairwise orthogonal maximally entangled two-qubit vectors are
carried to the four Bell vectors, in the given order and up to nonzero scalars, by a unitary on
each of the two qubits. -/
theorem exists_localUnitary_bell (β : Fin 4 → (Fin 2 → F2) → ℂ)
    (hβ : ∀ s, IsMaxEntangled (β s)) (horth : ∀ s t, s ≠ t → star (β s) ⬝ᵥ β t = 0) :
    ∃ U : Fin 2 → Matrix F2 F2 ℂ, (∀ i, U i ∈ Matrix.unitaryGroup F2 ℂ) ∧
      ∀ s, ∃ c : ℂ, c ≠ 0 ∧ piKron U *ᵥ β s = c • bell s := by
  set B := fun s => coeffMatrix (β s) with hBdef
  have hB : ∀ s, B s * (B s)ᴴ = (2⁻¹ : ℂ) • 1 := hβ
  have hB' : ∀ s, (B s)ᴴ * B s = (2⁻¹ : ℂ) • 1 := fun s => by
    have h : ((2 : ℂ) • B s) * (B s)ᴴ = 1 := by
      rw [Matrix.smul_mul, hB, smul_smul]; norm_num
    rw [mul_eq_one_comm, Matrix.mul_smul] at h
    rw [← h, smul_smul]; norm_num
  have hor : ∀ s t, s ≠ t → ((B s)ᴴ * B t).trace = 0 := fun s t hst => by
    rw [← star_dotProduct_eq_trace]; exact horth s t hst
  set P := fun s => (2 : ℂ) • (B s * (B 0)ᴴ) with hPdef
  have hPadj : ∀ s, (P s)ᴴ = (2 : ℂ) • (B 0 * (B s)ᴴ) := fun s => by
    simp [hPdef, conjTranspose_smul, conjTranspose_mul]
  have hPu : ∀ s, (P s)ᴴ * P s = 1 := fun s => by
    rw [hPadj]
    simp only [hPdef, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (B s)ᴴ, hB', Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, hB,
      smul_smul, smul_smul]
    norm_num
  have hPt : ∀ s, s ≠ 0 → (P s).trace = 0 := fun s hs => by
    simp only [hPdef, Matrix.trace_smul, smul_eq_mul]
    rw [Matrix.trace_mul_comm, hor 0 s (Ne.symm hs), mul_zero]
  have hPo : ∀ s t, s ≠ t → ((P s)ᴴ * P t).trace = 0 := fun s t hst => by
    rw [hPadj]
    simp only [hPdef, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    have : (B 0 * (B s)ᴴ * (B t * (B 0)ᴴ)).trace = (2⁻¹ : ℂ) * ((B s)ᴴ * B t).trace := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        hB']
      simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
    rw [this, hor s t hst]
    ring
  have hP0 : P 0 = 1 := by
    simp only [hPdef, hB, smul_smul]; norm_num
  -- the anticommutation of `P 1` and `P 2`
  obtain ⟨κ, hκ, -, hadj⟩ := exists_mul_self_eq_smul (hPu 1) (hPt 1 (by decide))
  have hanti : P 1 * P 2 = -(P 2 * P 1) := by
    have h12 : (P 1 * P 2).trace = 0 := by
      have h := hPo 1 2 (by decide)
      rw [hadj, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul] at h
      exact (mul_eq_zero.1 h).resolve_left (inv_ne_zero hκ)
    have h := mul_add_mul_of_trace_eq_zero (hPt 1 (by decide)) (hPt 2 (by decide))
    rw [h12, zero_smul] at h
    exact eq_neg_of_add_eq_zero_left h
  obtain ⟨W, hW, μ, ν, hμ, hν, hW1, hW2⟩ :=
    exists_frame (hPu 1) (hPu 2) (hPt 2 (by decide)) hanti
  have hW' : Wᴴ * W = 1 := mul_eq_one_comm.1 hW
  obtain ⟨l, hl, hW3⟩ : ∃ l : ℂ, l ≠ 0 ∧ W * P 3 * Wᴴ = l • xzMat 1 1 := by
    refine exists_eq_smul_xzMat_one_one ?_ ?_ ?_ ?_
    · rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Wᴴ W, hW', Matrix.one_mul, ← Matrix.mul_assoc (P 3)ᴴ, hPu,
        Matrix.one_mul, hW]
    · rw [Matrix.trace_mul_cycle, hW', Matrix.one_mul, hPt 3 (by decide)]
    · have h := trace_conj_pairing (A := P 3) (B := P 1) hW'
      rw [hW1, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, hPo 3 1 (by decide)] at h
      exact (mul_eq_zero.1 h).resolve_left hμ
    · have h := trace_conj_pairing (A := P 3) (B := P 2) hW'
      rw [hW2, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, hPo 3 2 (by decide)] at h
      exact (mul_eq_zero.1 h).resolve_left hν
  set r : ℂ := ((Real.sqrt 2 : ℝ) : ℂ) with hr
  have hrr : r * r = 2 := by
    rw [hr, ← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two, Complex.ofReal_ofNat]
  have hr0 : r ≠ 0 := by rintro h; rw [h, zero_mul] at hrr; norm_num at hrr
  have hrs : star r = r := Complex.conj_ofReal _
  set V := r • ((B 0)ᴴ * Wᴴ) with hV
  refine ⟨![W, Vᵀ], fun i => ?_, ?_⟩
  · fin_cases i
    · exact mem_unitaryGroup_iff.2 (by rw [star_eq_conjTranspose]; exact hW)
    · refine transpose_mem_unitaryGroup_iff.2 (mem_unitaryGroup_iff.2 ?_)
      rw [star_eq_conjTranspose, hV, conjTranspose_smul, conjTranspose_mul,
        conjTranspose_conjTranspose, conjTranspose_conjTranspose, hrs, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, hrr, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, hW',
        Matrix.one_mul, hB', smul_smul]
      norm_num
  have key : ∀ s, coeffMatrix (piKron ![W, Vᵀ] *ᵥ β s) = (r / 2) • (W * P s * Wᴴ) := fun s => by
    rw [coeffMatrix_piKron_mulVec]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, transpose_transpose, hV, hPdef,
      Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
    congr 1
    field_simp
  have h0 : ∃ c : ℂ, c ≠ 0 ∧ piKron ![W, Vᵀ] *ᵥ β 0 = c • bell 0 :=
    ⟨r / 2, div_ne_zero hr0 two_ne_zero, eq_of_coeffMatrix_eq (by
      rw [key, coeffMatrix_smul, coeffMatrix_bell.1, hP0, Matrix.mul_one, hW])⟩
  have h1 : ∃ c : ℂ, c ≠ 0 ∧ piKron ![W, Vᵀ] *ᵥ β 1 = c • bell 1 :=
    ⟨r / 2 * μ, mul_ne_zero (div_ne_zero hr0 two_ne_zero) hμ, eq_of_coeffMatrix_eq (by
      rw [key, coeffMatrix_smul, coeffMatrix_bell.2.1, hW1, smul_smul])⟩
  have h2 : ∃ c : ℂ, c ≠ 0 ∧ piKron ![W, Vᵀ] *ᵥ β 2 = c • bell 2 :=
    ⟨r / 2 * ν, mul_ne_zero (div_ne_zero hr0 two_ne_zero) hν, eq_of_coeffMatrix_eq (by
      rw [key, coeffMatrix_smul, coeffMatrix_bell.2.2.1, hW2, smul_smul])⟩
  have h3 : ∃ c : ℂ, c ≠ 0 ∧ piKron ![W, Vᵀ] *ᵥ β 3 = c • bell 3 :=
    ⟨-(r / 2 * l), neg_ne_zero.2 (mul_ne_zero (div_ne_zero hr0 two_ne_zero) hl),
      eq_of_coeffMatrix_eq (by
        rw [key, coeffMatrix_smul, coeffMatrix_bell.2.2.2, hW3, smul_smul, neg_smul_neg])⟩
  intro s
  fin_cases s
  exacts [h0, h1, h2, h3]


/-- The Bell vectors, with integer coefficients. -/
def bellInt : Fin 4 → (Fin 2 → F2) → ℤ
  | 0 => fun x => if x 0 = x 1 then 1 else 0
  | 1 => fun x => if x 0 = x 1 then (-1) ^ (x 0).val else 0
  | 2 => fun x => if x 0 = x 1 then 0 else 1
  | 3 => fun x => if x 0 = x 1 then 0 else (-1) ^ (x 0).val

/-- The Bell vectors have integer coefficients. -/
theorem bell_eq_cast (s : Fin 4) : bell s = fun x => (bellInt s x : ℂ) := by
  funext x
  fin_cases s <;> simp only [bell, bellInt] <;> split_ifs <;> push_cast <;> rfl

/-- The products `bell s ⊗ bell s`, with integer coefficients. -/
def bellPairInt (s : Fin 4) : (Fin 4 → F2) → ℤ :=
  fun t => bellInt s ![t 0, t 1] * bellInt s ![t 2, t 3]

/-- The products `bell s ⊗ bell s` have integer coefficients. -/
theorem pairProd_bell_eq_cast (s : Fin 4) :
    pairProd (bell s) (bell s) = fun t => (bellPairInt s t : ℂ) := by
  funext t
  simp [pairProd, bellPairInt, bell_eq_cast]

/-- The products `bell s ⊗ bell s` are fixed by the four operators `X^x Z^z ⊗ ⋯ ⊗ X^x Z^z`. -/
theorem intAct_bellPairInt (x z : F2) (s : Fin 4) :
    AncillaMeas.intAct (⟨fun _ => x, fun _ => z, 0⟩ : Pauli (Fin 4)) (bellPairInt s) =
      bellPairInt s := by
  revert x z s
  decide

/-- The products `bell s ⊗ bell s` are pairwise orthogonal, of squared norm `4`. -/
theorem dotProduct_bellPairInt (s t : Fin 4) :
    bellPairInt s ⬝ᵥ bellPairInt t = if s = t then 4 else 0 := by
  revert s t
  decide

/-- The products `bell s ⊗ bell s` are pairwise orthogonal, of squared norm `4`. -/
theorem star_dotProduct_pairProd_bell (s t : Fin 4) :
    star (pairProd (bell s) (bell s)) ⬝ᵥ pairProd (bell t) (bell t) =
      if s = t then 4 else 0 := by
  have h := congrArg (Int.cast : ℤ → ℂ) (dotProduct_bellPairInt s t)
  rw [pairProd_bell_eq_cast, pairProd_bell_eq_cast]
  simp only [dotProduct, Int.cast_sum, Int.cast_mul] at h
  simp only [dotProduct, Pi.star_apply, star_intCast, h]
  split_ifs <;> simp

/-- The span of `1111` over `F2` consists of `0000` and `1111`. -/
theorem mem_span_one {x : Fin 4 → F2} :
    x ∈ Submodule.span F2 {(1 : Fin 4 → F2)} ↔ x = 0 ∨ x = 1 := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> simp
  · rintro (rfl | rfl)
    · exact ⟨0, zero_smul _ _⟩
    · exact ⟨1, one_smul _ _⟩

/-- The stabilizer of the `[[4, 2, 2]]` code: the operators `X^x Z^z` with `x, z ∈ {0000, 1111}`
and phase `0`. -/
theorem mem_code422 {P : Pauli (Fin 4)} :
    P ∈ Code422.code ↔ (P.x = 0 ∨ P.x = 1) ∧ (P.z = 0 ∨ P.z = 1) ∧ P.phase = 0 := by
  rw [Code422.code, CSSCode.mem_toStabCode, Code422.css, CSSCode.ofWeaklySelfDual_C_X,
    CSSCode.ofWeaklySelfDual_C_Z, Code422.classicalCode_eq_span, mem_span_one, mem_span_one]

/-- A vector equal to `0000` or `1111` is constant. -/
theorem exists_eq_const {x : Fin 4 → F2} (h : x = 0 ∨ x = 1) : ∃ a : F2, x = fun _ => a := by
  rcases h with rfl | rfl
  exacts [⟨0, rfl⟩, ⟨1, rfl⟩]

/-- The Pauli operator `X^x Z^z ⊗ X^x Z^z ⊗ X^x Z^z ⊗ X^x Z^z`. -/
def uniformPauli (x z : F2) : Pauli (Fin 4) := ⟨fun _ => x, fun _ => z, 0⟩

/-- The matrix of `uniformPauli x z` is the fourth tensor power of `X^x Z^z`. -/
theorem toMatrix_uniformPauli (x z : F2) :
    Pauli.toMatrix (uniformPauli x z) = piKron fun _ : Fin 4 => xzMat x z := by
  rw [FaceDistillation.toMatrix_eq_smul_piKron]
  simp [uniformPauli]

/-- Each `uniformPauli x z` lies in the stabilizer of the `[[4, 2, 2]]` code. -/
theorem uniformPauli_mem (x z : F2) : uniformPauli x z ∈ Code422.code := by
  have h : ∀ a : F2, (fun _ : Fin 4 => a) = 0 ∨ (fun _ : Fin 4 => a) = 1 := fun a => by
    rcases F2.eq_zero_or_eq_one a with rfl | rfl
    exacts [Or.inl rfl, Or.inr rfl]
  exact mem_code422.2 ⟨h x, h z, rfl⟩

/-- The stabilizer of the `[[4, 2, 2]]` code has the four elements `uniformPauli x z`. -/
theorem stabFinset_code422 : stabFinset Code422.code =
    {uniformPauli 0 0, uniformPauli 1 0, uniformPauli 0 1, uniformPauli 1 1} := by
  ext P
  rw [mem_stabFinset]
  constructor
  · intro hP
    obtain ⟨hx, hz, hph⟩ := mem_code422.1 hP
    obtain ⟨a, ha⟩ := exists_eq_const hx
    obtain ⟨b, hb⟩ := exists_eq_const hz
    have hP' : P = uniformPauli a b := GenPauli.ext ha hb hph
    subst hP'
    rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rcases F2.eq_zero_or_eq_one b with rfl | rfl
      <;> simp
  · intro hP
    simp only [Finset.mem_insert, Finset.mem_singleton] at hP
    rcases hP with rfl | rfl | rfl | rfl <;> exact uniformPauli_mem _ _

/-- A sum over the stabilizer of the `[[4, 2, 2]]` code, written out. -/
theorem sum_stabFinset_code422 (f : Pauli (Fin 4) → ℂ) :
    ∑ P ∈ stabFinset Code422.code, f P = f (uniformPauli 0 0) + f (uniformPauli 1 0) +
      f (uniformPauli 0 1) + f (uniformPauli 1 1) := by
  rw [stabFinset_code422, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)]
  ring

/-- The four products of a Bell vector with itself span the code space of the `[[4, 2, 2]]`
code, the space fixed by `X⊗X⊗X⊗X` and `Z⊗Z⊗Z⊗Z`. -/
theorem span_pairProd_bell :
    Submodule.span ℂ (Set.range fun s => pairProd (bell s) (bell s)) =
      Code422.code.codeSpace := by
  have hli : LinearIndependent ℂ fun s => pairProd (bell s) (bell s) := by
    refine Fintype.linearIndependent_iff.2 fun g hg t => ?_
    have h := congrArg (fun v => star (pairProd (bell t) (bell t)) ⬝ᵥ v) hg
    simp only [dotProduct_sum, dotProduct_smul, star_dotProduct_pairProd_bell, smul_eq_mul,
      mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, dotProduct_zero] at h
    simpa using h
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨s, rfl⟩
    refine StabCode.mem_codeSpace.2 fun P hP => ?_
    obtain ⟨hx, hz, hph⟩ := mem_code422.1 hP
    obtain ⟨a, ha⟩ := exists_eq_const hx
    obtain ⟨b, hb⟩ := exists_eq_const hz
    have hP' : P = ⟨fun _ => a, fun _ => b, 0⟩ := GenPauli.ext ha hb hph
    dsimp only
    rw [hP', pairProd_bell_eq_cast, AncillaMeas.toMatrix_mulVec_intCast rfl, intAct_bellPairInt]
  · rw [finrank_span_eq_card hli, StabCode.finrank_codeSpace, Code422.numLogical_code]
    simp

/-- A span does not change when its generators are multiplied by nonzero scalars. -/
theorem span_range_smul {ι M : Type*} [AddCommGroup M] [Module ℂ M] (d : ι → ℂ)
    (hd : ∀ i, d i ≠ 0) (w : ι → M) :
    Submodule.span ℂ (Set.range fun i => d i • w i) = Submodule.span ℂ (Set.range w) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨i, rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rintro _ ⟨i, rfl⟩
    have : w i = (d i)⁻¹ • (d i • w i) := by rw [smul_smul, inv_mul_cancel₀ (hd i), one_smul]
    rw [SetLike.mem_coe, this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- **Every `((4, 4, 2))` code is the `[[4, 2, 2]]` code up to a unitary on each qubit** (Rains
1999; the step of the uniqueness of the five-qubit code, Gottesman, Section 8.2.2, that
concerns the slices at one qubit). -/
theorem exists_localUnitary_eq_code422 (C : QCode (Fin 4 → F2))
    (h : QCode.HasParams (X := fun _ : Fin 4 => F2) C 4 2) :
    ∃ U : Fin 4 → Matrix F2 F2 ℂ, (∀ i, U i ∈ Matrix.unitaryGroup F2 ℂ) ∧
      QCode.localUnitary U C = Code422.code.codeSpace := by
  obtain ⟨β, γ, hβ, hγ, hβo, hγo, rfl⟩ := exists_maxEntangled_span C h
  obtain ⟨U₁, hU₁, hc₁⟩ := exists_localUnitary_bell β hβ hβo
  obtain ⟨U₂, hU₂, hc₂⟩ := exists_localUnitary_bell γ hγ hγo
  choose c hc0 hc using hc₁
  choose c' hc0' hc' using hc₂
  refine ⟨![U₁ 0, U₁ 1, U₂ 0, U₂ 1], fun i => ?_, ?_⟩
  · fin_cases i
    exacts [hU₁ 0, hU₁ 1, hU₂ 0, hU₂ 1]
  set U : Fin 4 → Matrix F2 F2 ℂ := ![U₁ 0, U₁ 1, U₂ 0, U₂ 1] with hU
  have e₁ : ![U 0, U 1] = U₁ := by funext i; fin_cases i <;> rfl
  have e₂ : ![U 2, U 3] = U₂ := by funext i; fin_cases i <;> rfl
  rw [QCode.localUnitary, Submodule.map_span, ← Set.range_comp, ← span_pairProd_bell,
    ← span_range_smul (fun s => c s * c' s) (fun s => mul_ne_zero (hc0 s) (hc0' s))
      fun s => pairProd (bell s) (bell s)]
  refine congrArg (fun S => Submodule.span ℂ (Set.range S)) (funext fun s => ?_)
  rw [Function.comp_apply, mulVecLin_apply, piKron_mulVec_pairProd, e₁, e₂, hc, hc',
    pairProd_smul]

/-- The fourth tensor powers of `X`, `Y`, `Z` are the matrices of elements of the stabilizer of
the `[[4, 2, 2]]` code. -/
theorem piKron_pauliMat_eq (i : Fin 3) : piKron (fun _ : Fin 4 => pauliMat i) =
    Pauli.toMatrix (uniformPauli (if i = 2 then 0 else 1) (if i = 0 then 0 else 1)) := by
  rw [toMatrix_uniformPauli]
  fin_cases i
  · rfl
  · change piKron (fun _ => Complex.I • xzMat 1 1) = piKron fun _ => xzMat 1 1
    rw [SteaneTransversal.piKron_smul (fun _ => Complex.I)]
    simp
  · rfl

/-- Each of `X⊗X⊗X⊗X`, `Y⊗Y⊗Y⊗Y`, `Z⊗Z⊗Z⊗Z` fixes the code space of the `[[4, 2, 2]]`
code. -/
theorem piKron_pauliMat_mulVec_of_mem_code422 (i : Fin 3) {ψ : (Fin 4 → F2) → ℂ}
    (hψ : ψ ∈ Code422.code.codeSpace) : piKron (fun _ : Fin 4 => pauliMat i) *ᵥ ψ = ψ := by
  rw [piKron_pauliMat_eq]
  exact StabCode.mem_codeSpace.1 hψ _ (uniformPauli_mem _ _)

/-- A reflection with a nonzero Bloch coordinate is, up to sign, the corresponding Pauli
matrix. -/
theorem eq_pauliMat_of_bloch_ne_zero {ρ : Matrix F2 F2 ℂ} (hρ : IsReflection ρ)
    (hxy : blochX ρ ^ 2 * blochY ρ ^ 2 = 0) (hyz : blochY ρ ^ 2 * blochZ ρ ^ 2 = 0)
    (hxz : blochX ρ ^ 2 * blochZ ρ ^ 2 = 0) :
    (blochX ρ ≠ 0 → ρ = pauliMat 0 ∨ ρ = -pauliMat 0) ∧
      (blochY ρ ≠ 0 → ρ = pauliMat 1 ∨ ρ = -pauliMat 1) ∧
      (blochZ ρ ≠ 0 → ρ = pauliMat 2 ∨ ρ = -pauliMat 2) := by
  obtain ⟨hH, htr, hsq⟩ := hρ
  have hn := bloch_norm hH htr hsq
  have he := eq_bloch hH htr
  set a := blochX ρ
  set b := blochY ρ
  set c := blochZ ρ
  have sq0 : ∀ r : ℝ, r ^ 2 = 0 → r = 0 := fun r h => pow_eq_zero_iff (n := 2) two_ne_zero |>.1 h
  have pm : ∀ r : ℝ, r ^ 2 = 1 → r = 1 ∨ r = -1 := fun r h => by
    have h' : (r - 1) * (r + 1) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.1 h' with h' | h'
    exacts [Or.inl (by linarith), Or.inr (by linarith)]
  refine ⟨fun ha => ?_, fun hb => ?_, fun hc => ?_⟩
  · have hb : b = 0 := sq0 _ ((mul_eq_zero.1 hxy).resolve_left (pow_ne_zero 2 ha))
    have hc : c = 0 := sq0 _ ((mul_eq_zero.1 hxz).resolve_left (pow_ne_zero 2 ha))
    rw [hb, hc] at he
    rcases pm a (by rw [hb, hc] at hn; linarith) with h | h <;> rw [h] at he
    · left; rw [he]; simp [pauliMat, sigmaX]
    · right; rw [he]; simp [pauliMat, sigmaX]
  · have ha : a = 0 := sq0 _ ((mul_eq_zero.1 hxy).resolve_right (pow_ne_zero 2 hb))
    have hc : c = 0 := sq0 _ ((mul_eq_zero.1 hyz).resolve_left (pow_ne_zero 2 hb))
    rw [ha, hc] at he
    rcases pm b (by rw [ha, hc] at hn; linarith) with h | h <;> rw [h] at he
    · right; rw [he]; simp [pauliMat, sigmaY]
    · left; rw [he]; simp [pauliMat, sigmaY]
  · have ha : a = 0 := sq0 _ ((mul_eq_zero.1 hxz).resolve_right (pow_ne_zero 2 hc))
    have hb : b = 0 := sq0 _ ((mul_eq_zero.1 hyz).resolve_right (pow_ne_zero 2 hc))
    rw [ha, hb] at he
    rcases pm c (by rw [ha, hb] at hn; linarith) with h | h <;> rw [h] at he
    · left; rw [he]; simp [pauliMat, sigmaZ]
    · right; rw [he]; simp [pauliMat, sigmaZ]

/-- **The product reflections that fix the `[[4, 2, 2]]` code.** If a product of four one-qubit
reflections fixes every vector of the code space, then all four are, up to signs, the same
Pauli matrix. -/
theorem eq_pauliMat_of_fix_code422 (r : Fin 4 → Matrix F2 F2 ℂ) (hr : ∀ q, IsReflection (r q))
    (hfix : ∀ ψ ∈ Code422.code.codeSpace, piKron r *ᵥ ψ = ψ) :
    ∃ i : Fin 3, ∀ q, r q = pauliMat i ∨ r q = -pauliMat i := by
  set Pr := Code422.code.codeSpace.projMatrix
  have hHPr : piKron r * Pr = Pr := by
    refine Matrix.mulVecLin_injective (LinearMap.ext fun ψ => ?_)
    simp only [Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec]
    exact hfix _ (Submodule.projMatrix_mulVec_mem _ ψ)
  have hsum : ∑ P ∈ stabFinset Code422.code, (piKron r * Pauli.toMatrix P).trace =
      ∑ P ∈ stabFinset Code422.code, (1 * Pauli.toMatrix P).trace := by
    have h1 := trace_mul_projMatrix Code422.code (piKron r)
    have h2 := trace_mul_projMatrix Code422.code 1
    rw [hHPr, ← Matrix.one_mul Pr, h2] at h1
    have hN : (Nat.card Code422.code : ℂ)⁻¹ ≠ 0 := by
      rw [StabCode.card_eq]; simp
    exact (mul_left_cancel₀ hN h1).symm
  simp only [sum_stabFinset_code422, toMatrix_uniformPauli, piKron_mul, trace_piKron,
    Matrix.one_mul] at hsum
  have hb := fun q => trace_mul_xzMat (hr q).1 (hr q).2.1
  simp only [xzMat_zero_zero, Matrix.mul_one, (hr _).2.1, trace_xzMat, (hb _).1, (hb _).2.1,
    (hb _).2.2, Fin.prod_univ_four] at hsum
  set X := fun q => blochX (r q)
  set Y := fun q => blochY (r q)
  set Z := fun q => blochZ (r q)
  have hI : Complex.I ^ 4 = 1 := Complex.I_pow_four
  have key : ((∏ q, X q + ∏ q, Y q + ∏ q, Z q : ℝ) : ℂ) = 1 := by
    simp only [Fin.prod_univ_four, Matrix.trace_one] at hsum ⊢
    norm_num at hsum
    push_cast
    linear_combination (1 / 16 : ℂ) * hsum - (Y 0 * Y 1 * Y 2 * Y 3 : ℂ) * hI
  have hs : ∏ q, X q + ∏ q, Y q + ∏ q, Z q = 1 := by exact_mod_cast key
  have hm := amgm_four (A := Finset.univ) (by simp) X Y Z
    (fun q _ => bloch_norm (hr q).1 (hr q).2.1 (hr q).2.2) (by simpa using hs)
  have F := fun q => eq_pauliMat_of_bloch_ne_zero (hr q) (hm q (Finset.mem_univ _)).1
    (hm q (Finset.mem_univ _)).2.1 (hm q (Finset.mem_univ _)).2.2
  by_cases hX : ∏ q, X q = 0
  · by_cases hY : ∏ q, Y q = 0
    · have hZ : ∏ q, Z q ≠ 0 := by rw [hX, hY] at hs; linarith
      exact ⟨2, fun q => (F q).2.2 (Finset.prod_ne_zero_iff.1 hZ q (Finset.mem_univ _))⟩
    · exact ⟨1, fun q => (F q).2.1 (Finset.prod_ne_zero_iff.1 hY q (Finset.mem_univ _))⟩
  · exact ⟨0, fun q => (F q).1 (Finset.prod_ne_zero_iff.1 hX q (Finset.mem_univ _))⟩


end Code442
