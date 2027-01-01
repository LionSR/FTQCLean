/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.Models.NoiseModels
import FTQCLean.FT.Transversal.LogicalClifford
import FTQCLean.Quantum.Code.Enumerators.ImpureCodeQuditShadow
import FTQCLean.Quantum.Exchange.AndRouting

/-!
# Entangling gates spread errors in both directions

A gate `U` turns an error `E` before it into the error `U E U†` after it. For an entangling gate
on two qubits, some one-qubit error on the first qubit becomes an error on both qubits, and so
does some one-qubit error on the second qubit; in both cases the error can be taken among the
Pauli errors `X` and `Z`. The gate that exchanges the two qubits is not entangling, and moves
every one-qubit error to the other qubit without spreading it.

## Main definitions

* `GateSpread.IsEntangling U`: `U` sends some product state to a state that is not a product.
* `GateSpread.HasWeightOne E`: the two-qubit error `E` acts on a single qubit.

## Main statements

* `GateSpread.mul_mulVec_eq`: `U (E ψ) = (U E U†) (U ψ)`, eq. (10.1) for any unitary gate.
* `GateSpread.IsEntangling.exists_spread_fst`, `GateSpread.IsEntangling.exists_spread_snd`: an
  entangling gate spreads `X` or `Z` on the first qubit, and `X` or `Z` on the second, to both.
* `GateSpread.isEntangling_cnot`: the controlled-NOT is entangling.
* `GateSpread.swapMatrix_mul_kronecker_mul_swapMatrix`,
  `GateSpread.not_isEntangling_swapMatrix`: the swap gate exchanges the errors of the two qubits,
  and is not entangling.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 10.1.2, eq. (10.1), p. 162.
-/

open Matrix
open scoped Kronecker ComplexOrder

namespace GateSpread

/-- Operators of two qubits. -/
abbrev Op2 : Type := Matrix (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) ℂ

/-- **An error before a gate becomes the conjugated error after it** (Gottesman, eq. (10.1),
p. 162). -/
theorem mul_mulVec_eq {n : Type*} [Fintype n] [DecidableEq n] {U : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (E : Matrix n n ℂ) (ψ : n → ℂ) :
    U *ᵥ (E *ᵥ ψ) = (U * E * Uᴴ) *ᵥ (U *ᵥ ψ) := by
  rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc (U * E), show Uᴴ * U = 1 from
    mem_unitaryGroup_iff'.mp hU, Matrix.mul_one]

/-- The product state `a ⊗ b` of two qubits. -/
def prodState (a b : ZMod 2 → ℂ) : ZMod 2 × ZMod 2 → ℂ := fun p ↦ a p.1 * b p.2

/-- A two-qubit gate is **entangling** when it sends some product state to a state that is not a
product state. -/
def IsEntangling (U : Op2) : Prop :=
  ∃ a b, ¬ ExchangeUniversality.IsProductState (U *ᵥ prodState a b)

/-- A two-qubit error of weight at most one: it acts as `A ⊗ 1` or as `1 ⊗ B`. -/
def HasWeightOne (E : Op2) : Prop :=
  (∃ A : Matrix (ZMod 2) (ZMod 2) ℂ, E = A ⊗ₖ 1) ∨ ∃ B : Matrix (ZMod 2) (ZMod 2) ℂ, E = 1 ⊗ₖ B

/-- A two-qubit vector whose coefficient matrix has determinant zero is a product state. -/
theorem isProductState_of_det {ψ : ZMod 2 × ZMod 2 → ℂ}
    (h : ψ (0, 0) * ψ (1, 1) = ψ (0, 1) * ψ (1, 0)) : ExchangeUniversality.IsProductState ψ := by
  by_cases h0 : ψ (0, 0) = 0
  · by_cases h1 : ψ (0, 1) = 0
    · refine ⟨fun i ↦ if i = 0 then 0 else 1, fun j ↦ ψ (1, j), fun i j ↦ ?_⟩
      rcases F2.eq_zero_or_eq_one i with rfl | rfl <;> rcases F2.eq_zero_or_eq_one j with rfl | rfl
        <;>
        simp [h0, h1]
    · refine ⟨fun i ↦ ψ (i, 1) / ψ (0, 1), fun j ↦ ψ (0, j), fun i j ↦ ?_⟩
      rw [h0, zero_mul] at h
      have h2 : ψ (1, 0) = 0 := (mul_eq_zero.mp h.symm).resolve_left h1
      rcases F2.eq_zero_or_eq_one i with rfl | rfl <;> rcases F2.eq_zero_or_eq_one j with rfl | rfl
        <;>
        simp [h0, h1, h2]
  · refine ⟨fun i ↦ ψ (i, 0) / ψ (0, 0), fun j ↦ ψ (0, j), fun i j ↦ ?_⟩
    rcases F2.eq_zero_or_eq_one i with rfl | rfl <;> rcases F2.eq_zero_or_eq_one j with rfl | rfl
    · field_simp
    · field_simp
    · field_simp
    · field_simp
      linear_combination h

/-- Every one-qubit operator is a combination of `1`, `X`, `Z` and `X Z`. -/
theorem exists_eq_comb (K : Matrix (ZMod 2) (ZMod 2) ℂ) :
    ∃ a b c d : ℂ, K = a • 1 + b • pauliX + c • pauliZ + d • (pauliX * pauliZ) := by
  refine ⟨(K 0 0 + K 1 1) / 2, (K 0 1 + K 1 0) / 2, (K 0 0 - K 1 1) / 2,
    (K 1 0 - K 0 1) / 2, ?_⟩
  refine qubit_ext ?_ ?_ ?_ ?_ <;>
    simp [Matrix.mul_apply, sum_zmod_two] <;> ring

/-- If a map `f` of one-qubit operators is linear and multiplicative, and sends `X` and `Z` to
errors `A ⊗ 1`, it sends every operator to an error `A ⊗ 1`; here `emb` is `A ↦ A ⊗ 1` or
`B ↦ 1 ⊗ B`. -/
theorem forall_exists_of_pauli (emb : Matrix (ZMod 2) (ZMod 2) ℂ →ₐ[ℂ] Op2)
    (f : Matrix (ZMod 2) (ZMod 2) ℂ →ₐ[ℂ] Op2) (hX : ∃ A, f pauliX = emb A)
    (hZ : ∃ A, f pauliZ = emb A) (K : Matrix (ZMod 2) (ZMod 2) ℂ) : ∃ A, f K = emb A := by
  obtain ⟨A, hA⟩ := hX
  obtain ⟨B, hB⟩ := hZ
  obtain ⟨a, b, c, d, rfl⟩ := exists_eq_comb K
  refine ⟨a • 1 + b • A + c • B + d • (A * B), ?_⟩
  simp only [map_add, map_smul, map_mul, map_one, hA, hB]

/-- The embedding `A ↦ A ⊗ 1`. -/
def embFst : Matrix (ZMod 2) (ZMod 2) ℂ →ₐ[ℂ] Op2 where
  toFun A := A ⊗ₖ 1
  map_one' := one_kronecker_one
  map_mul' A B := by rw [← mul_kronecker_mul, Matrix.one_mul]
  map_zero' := zero_kronecker _
  map_add' A B := add_kronecker _ _ _
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_kronecker,
      one_kronecker_one]

/-- The embedding `B ↦ 1 ⊗ B`. -/
def embSnd : Matrix (ZMod 2) (ZMod 2) ℂ →ₐ[ℂ] Op2 where
  toFun B := 1 ⊗ₖ B
  map_one' := one_kronecker_one
  map_mul' A B := by rw [← mul_kronecker_mul, Matrix.one_mul]
  map_zero' := kronecker_zero _
  map_add' A B := kronecker_add _ _ _
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, kronecker_smul,
      one_kronecker_one]

@[simp] theorem embFst_apply (A : Matrix (ZMod 2) (ZMod 2) ℂ) : embFst A = A ⊗ₖ 1 := rfl
@[simp] theorem embSnd_apply (B : Matrix (ZMod 2) (ZMod 2) ℂ) : embSnd B = 1 ⊗ₖ B := rfl

theorem embFst_mul_embSnd_comm (A B : Matrix (ZMod 2) (ZMod 2) ℂ) :
    embFst A * embSnd B = embSnd B * embFst A := by
  rw [embFst_apply, embSnd_apply, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]

/-- Conjugation of the embedded one-qubit operators by a unitary. -/
def conjEmb {U : Op2} (hU : U ∈ Matrix.unitaryGroup (ZMod 2 × ZMod 2) ℂ)
    (e : Matrix (ZMod 2) (ZMod 2) ℂ →ₐ[ℂ] Op2) : Matrix (ZMod 2) (ZMod 2) ℂ →ₐ[ℂ] Op2 where
  toFun K := U * e K * Uᴴ
  map_one' := by rw [map_one, Matrix.mul_one]; exact mem_unitaryGroup_iff.mp hU
  map_mul' A B := by
    have h : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp hU
    calc U * e (A * B) * Uᴴ = U * e A * (Uᴴ * U) * (e B * Uᴴ) := by
          rw [h, Matrix.mul_one, map_mul]
          simp only [Matrix.mul_assoc]
      _ = U * e A * Uᴴ * (U * e B * Uᴴ) := by simp only [Matrix.mul_assoc]
  map_zero' := by rw [map_zero, Matrix.mul_zero, Matrix.zero_mul]
  map_add' A B := by rw [map_add, Matrix.mul_add, Matrix.add_mul]
  commutes' r := by
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, show U * Uᴴ = 1 from mem_unitaryGroup_iff.mp hU]

theorem conjEmb_apply {U : Op2} (hU : U ∈ Matrix.unitaryGroup (ZMod 2 × ZMod 2) ℂ)
    (e : Matrix (ZMod 2) (ZMod 2) ℂ →ₐ[ℂ] Op2) (K : Matrix (ZMod 2) (ZMod 2) ℂ) :
    conjEmb hU e K = U * e K * Uᴴ := rfl

/-- A two-qubit vector that a singular operator of one qubit multiplies by a nonzero scalar is a
product state. -/
theorem isProductState_of_kronecker_one {A : Matrix (ZMod 2) (ZMod 2) ℂ} (hA : A.det = 0) {c : ℂ}
    (hc : c ≠ 0) {ψ : ZMod 2 × ZMod 2 → ℂ} (h : embFst A *ᵥ ψ = c • ψ ∨ embSnd A *ᵥ ψ = c • ψ) :
    ExchangeUniversality.IsProductState ψ := by
  have hd : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 0 := by
    rw [← hA]
    exact (det_fin_two A).symm
  refine isProductState_of_det (mul_left_cancel₀ (mul_ne_zero hc hc) ?_)
  rcases h with h | h
  · have hv : ∀ i j, A i 0 * ψ (0, j) + A i 1 * ψ (1, j) = c * ψ (i, j) := by
      intro i j
      have := congrFun h (i, j)
      rw [embFst_apply, Pi.smul_apply, smul_eq_mul] at this
      rw [← this]
      simp [mulVec, dotProduct, Fintype.sum_prod_type, sum_zmod_two, kroneckerMap_apply,
        Matrix.one_apply]
    linear_combination (-(c * ψ (1, 1))) * hv 0 0 -
      (A 0 0 * ψ (0, 0) + A 0 1 * ψ (1, 0)) * hv 1 1 +
      c * ψ (1, 0) * hv 0 1 + (A 0 0 * ψ (0, 1) + A 0 1 * ψ (1, 1)) * hv 1 0 +
      (ψ (0, 0) * ψ (1, 1) - ψ (0, 1) * ψ (1, 0)) * hd
  · have hv : ∀ i j, A j 0 * ψ (i, 0) + A j 1 * ψ (i, 1) = c * ψ (i, j) := by
      intro i j
      have := congrFun h (i, j)
      rw [embSnd_apply, Pi.smul_apply, smul_eq_mul] at this
      rw [← this]
      simp [mulVec, dotProduct, Fintype.sum_prod_type, sum_zmod_two, kroneckerMap_apply,
        Matrix.one_apply]
    linear_combination (-(c * ψ (1, 1))) * hv 0 0 -
      (A 0 0 * ψ (0, 0) + A 0 1 * ψ (0, 1)) * hv 1 1 +
      c * ψ (0, 1) * hv 1 0 + (A 0 0 * ψ (1, 0) + A 0 1 * ψ (1, 1)) * hv 0 1 +
      (ψ (0, 0) * ψ (1, 1) - ψ (0, 1) * ψ (1, 0)) * hd

/-- The determinant of a two-qubit operator `A ⊗ 1` or `1 ⊗ A` is `det A ^ 2`. -/
theorem det_emb (A : Matrix (ZMod 2) (ZMod 2) ℂ) :
    (embFst A).det = A.det ^ 2 ∧ (embSnd A).det = A.det ^ 2 := by
  constructor
  · rw [embFst_apply, det_kronecker, det_one, one_pow, mul_one]
    rfl
  · rw [embSnd_apply, det_kronecker, det_one, one_pow, one_mul]
    rfl

/-- **The main step.** Let `e` be one of the embeddings `A ↦ A ⊗ 1`, `B ↦ 1 ⊗ B`. If the
conjugation by `U` sends `e X` and `e Z` to errors on one qubit, then `U` maps product states to
product states. -/
theorem not_isEntangling_of_hasWeightOne {U : Op2}
    (hU : U ∈ Matrix.unitaryGroup (ZMod 2 × ZMod 2) ℂ)
    {e : Matrix (ZMod 2) (ZMod 2) ℂ →ₐ[ℂ] Op2} (he : e = embFst ∨ e = embSnd)
    (hX : HasWeightOne (U * e pauliX * Uᴴ)) (hZ : HasWeightOne (U * e pauliZ * Uᴴ)) :
    ¬ IsEntangling U := by
  have hU1 : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp hU
  have hdet : ∀ A, (e A).det = A.det ^ 2 := by
    rcases he with rfl | rfl
    exacts [fun A ↦ (det_emb A).1, fun A ↦ (det_emb A).2]
  -- the anticommutation of `X` and `Z` excludes images on different qubits
  have hmixed : conjEmb hU e pauliX * conjEmb hU e pauliZ ≠
      conjEmb hU e pauliZ * conjEmb hU e pauliX := by
    intro h
    rw [← map_mul, ← map_mul, pauliX_mul_pauliZ, map_neg, neg_eq_iff_add_eq_zero, ← two_smul ℂ,
      smul_eq_zero] at h
    have h0 := h.resolve_left two_ne_zero
    have hsq : conjEmb hU e (pauliZ * pauliX * (pauliX * pauliZ)) = 0 := by
      rw [map_mul, h0, Matrix.zero_mul]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc pauliX pauliX, pauliX_mul_self, Matrix.one_mul,
      pauliZ_mul_self, map_one] at hsq
    exact one_ne_zero hsq
  have hall : ∃ e' : Matrix (ZMod 2) (ZMod 2) ℂ →ₐ[ℂ] Op2, (e' = embFst ∨ e' = embSnd) ∧
      ∀ K, ∃ A, conjEmb hU e K = e' A := by
    rcases hX with ⟨A, hA⟩ | ⟨A, hA⟩ <;> rcases hZ with ⟨B, hB⟩ | ⟨B, hB⟩
    · exact ⟨embFst, .inl rfl, forall_exists_of_pauli _ _ ⟨A, hA⟩ ⟨B, hB⟩⟩
    · refine absurd ?_ hmixed
      rw [conjEmb_apply, conjEmb_apply, hA, hB]
      exact embFst_mul_embSnd_comm A B
    · refine absurd ?_ hmixed
      rw [conjEmb_apply, conjEmb_apply, hA, hB]
      exact (embFst_mul_embSnd_comm B A).symm
    · exact ⟨embSnd, .inr rfl, forall_exists_of_pauli _ _ ⟨A, hA⟩ ⟨B, hB⟩⟩
  obtain ⟨e', he', hall⟩ := hall
  rintro ⟨a, b, hab⟩
  refine hab ?_
  -- the vector of the qubit on which `e` acts, and the projector onto it
  obtain ⟨v, hv⟩ : ∃ v : ZMod 2 → ℂ, e (vecMulVec v (star v)) *ᵥ prodState a b =
      (star v ⬝ᵥ v) • prodState a b ∧ (v = 0 → prodState a b = 0) := by
    rcases he with rfl | rfl
    · refine ⟨a, ?_, fun h ↦ by subst h; funext p; simp [prodState]⟩
      funext ⟨i, j⟩
      simp [mulVec, dotProduct, Fintype.sum_prod_type, sum_zmod_two, kroneckerMap_apply,
        Matrix.one_apply, prodState, vecMulVec_apply]
      ring
    · refine ⟨b, ?_, fun h ↦ by subst h; funext p; simp [prodState]⟩
      funext ⟨i, j⟩
      simp [mulVec, dotProduct, Fintype.sum_prod_type, sum_zmod_two, kroneckerMap_apply,
        Matrix.one_apply, prodState, vecMulVec_apply]
      ring
  by_cases hv0 : v = 0
  · rw [hv.2 hv0, mulVec_zero]
    exact ⟨0, 0, fun i j ↦ by simp⟩
  obtain ⟨A, hA⟩ := hall (vecMulVec v (star v))
  have hdetP : (vecMulVec v (star v)).det = 0 := by
    have := det_fin_two (vecMulVec v (star v) : Matrix (Fin 2) (Fin 2) ℂ)
    refine this.trans ?_
    change v 0 * star (v 0) * (v 1 * star (v 1)) - v 0 * star (v 1) * (v 1 * star (v 0)) = 0
    ring
  have hdA : A.det = 0 := by
    have h1 := congrArg Matrix.det hA
    rw [conjEmb_apply, det_mul, det_mul, hdet, hdetP] at h1
    have h2 : (e' A).det = A.det ^ 2 := by
      rcases he' with rfl | rfl
      exacts [(det_emb A).1, (det_emb A).2]
    rw [h2] at h1
    exact pow_eq_zero_iff two_ne_zero |>.mp (by rw [← h1]; ring)
  have hvec : e' A *ᵥ (U *ᵥ prodState a b) = (star v ⬝ᵥ v) • (U *ᵥ prodState a b) := by
    rw [← hA, conjEmb_apply, ← mul_mulVec_eq hU, hv.1, mulVec_smul]
  have hc : star v ⬝ᵥ v ≠ 0 := by
    rw [ne_eq, dotProduct_star_self_eq_zero]
    exact hv0
  refine isProductState_of_kronecker_one hdA hc ?_
  rcases he' with rfl | rfl
  exacts [.inl hvec, .inr hvec]

/-- **An entangling gate spreads errors from the first qubit to the second** (Gottesman,
Section 10.1.2, p. 162): one of the errors `X ⊗ 1`, `Z ⊗ 1` before the gate becomes an error on
both qubits after it. -/
theorem IsEntangling.exists_spread_fst {U : Op2} (hU : U ∈ Matrix.unitaryGroup (ZMod 2 × ZMod 2) ℂ)
    (h : IsEntangling U) : ∃ P ∈ ({pauliX, pauliZ} : Set (Matrix (ZMod 2) (ZMod 2) ℂ)),
      ¬ HasWeightOne (U * (P ⊗ₖ 1) * Uᴴ) := by
  by_contra! hc
  exact not_isEntangling_of_hasWeightOne hU (.inl rfl) (hc _ (.inl rfl)) (hc _ (.inr rfl)) h

/-- **An entangling gate spreads errors from the second qubit to the first** (Gottesman,
Section 10.1.2, p. 162): one of the errors `1 ⊗ X`, `1 ⊗ Z` before the gate becomes an error on
both qubits after it. -/
theorem IsEntangling.exists_spread_snd {U : Op2} (hU : U ∈ Matrix.unitaryGroup (ZMod 2 × ZMod 2) ℂ)
    (h : IsEntangling U) : ∃ P ∈ ({pauliX, pauliZ} : Set (Matrix (ZMod 2) (ZMod 2) ℂ)),
      ¬ HasWeightOne (U * (1 ⊗ₖ P) * Uᴴ) := by
  by_contra! hc
  exact not_isEntangling_of_hasWeightOne hU (.inr rfl) (hc _ (.inl rfl)) (hc _ (.inr rfl)) h

/-- The controlled-NOT is entangling: it sends `(|0⟩ + |1⟩) ⊗ |0⟩` to `|00⟩ + |11⟩`. -/
theorem isEntangling_cnot : IsEntangling BiasedNoise.cnot := by
  refine ⟨fun _ ↦ 1, fun j ↦ if j = 0 then 1 else 0, ?_⟩
  refine ExchangeUniversality.not_isProductState_of_det ?_
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  simp [mulVec, dotProduct, Fintype.sum_prod_type, prodState, BiasedNoise.cnot,
    BiasedNoise.cnotPerm, h11]

/-! ### The swap gate -/

theorem swapMatrix_mulVec (ψ : ZMod 2 × ZMod 2 → ℂ) :
    Matrix.swapOp (ZMod 2) *ᵥ ψ = fun p ↦ ψ p.swap := by
  funext p
  rw [mulVec, dotProduct, Finset.sum_eq_single p.swap]
  · simp [Matrix.swapOp]
  · intro q _ hq
    have : p ≠ q.swap := fun h ↦ hq (by rw [h, Prod.swap_swap])
    simp [Matrix.swapOp, this]
  · simp

/-- **The swap gate moves the errors of the two qubits without spreading them** (Gottesman,
Section 10.1.2, p. 162): `SWAP (A ⊗ B) SWAP† = B ⊗ A`. -/
theorem swapMatrix_mul_kronecker_mul_swapMatrix (A B : Matrix (ZMod 2) (ZMod 2) ℂ) :
    Matrix.swapOp (ZMod 2) * (A ⊗ₖ B) * (Matrix.swapOp (ZMod 2))ᴴ = B ⊗ₖ A := by
  have h : Matrix.swapOp (ZMod 2) * (A ⊗ₖ B) = (B ⊗ₖ A) * Matrix.swapOp (ZMod 2) :=
    swapOp_mul_kronecker A B
  rw [h, Matrix.mul_assoc, QuditShadow.conjTranspose_swapMatrix, QuditShadow.swapMatrix_mul_self,
    Matrix.mul_one]

/-- **The swap gate is not entangling** (Gottesman, Section 10.1.2, p. 162). -/
theorem not_isEntangling_swapMatrix : ¬ IsEntangling (Matrix.swapOp (ZMod 2)) := by
  rintro ⟨a, b, h⟩
  refine h ⟨b, a, fun i j ↦ ?_⟩
  rw [swapMatrix_mulVec]
  exact mul_comm _ _

end GateSpread
