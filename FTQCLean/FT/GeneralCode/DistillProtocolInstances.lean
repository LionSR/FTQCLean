/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.DistillationCorrect
import FTQCLean.Codes.Quantum.FaceDistillationLogicalR
import FTQCLean.FT.GeneralCode.DistillProtocol

/-!
# The distillation protocols of Section 13.5

The protocols of Gottesman's Section 13.5 as instances of `Distillation.Protocol`, from their Kraus
operators in `FTQCLean.Codes.Quantum.DistillationHilbert`,
`FTQCLean.Codes.Quantum.DistillationCorrect` and `FTQCLean.Codes.Quantum.Distillation`.

| protocol | inputs | state | bad inputs tolerated | perfect inputs accepted |
|---|---|---|---|---|
| 13.2, 15-qubit code, teleportation | 15 | `|T⟩` | 2 | always |
| 13.3, 15-qubit code, full syndrome | 15 | `|T⟩` | 2 | `2⁻¹⁰` |
| 13.2 with correction, no rejection | 15 | `|T⟩` | 1 | always |
| 13.5, 5-qubit code | 5 | `|R₊⟩` | 1 | `1/6` |

The magic-state factories of the threshold theorems (`DistillTower.Fac.step`) use the third one,
which never rejects: the Kraus operators of the circuit `DistillCircuit.prog` are those of
`Distillation.protocol132Correct` (`DistillTower.gadget_eq_protocol132Correct`).

## Main definitions

* `Distillation.protocol132`, `Distillation.protocol133`, `Distillation.protocol132Correct`,
  `Distillation.protocol135`: the four protocols.
* `Distillation.magicStateR`: the state `|R₊⟩`.
* `Distillation.protocol135Kraus`: the Kraus operator of Protocol 13.5.

## Main statements

* `Distillation.exists_mulVec_eq_smul_of_ofZ`: an operator that takes the magic states with
  phase errors on `E` to a multiple of a state does so for arbitrary errors on `E`.
* `Distillation.protocol135Output_eq_kraus`: the output `FaceDistillation.protocol135Output` is the
  Kraus operator applied to the twirled inputs.

By `Distillation.Protocol.exists_out_eq_smul`, `n` rounds of these protocols tolerate fewer than
`3 ^ n`, `3 ^ n`, `2 ^ n` and `2 ^ n` bad raw states.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Protocols 13.2, 13.3 and 13.5.
-/

open Finset Matrix QCode MagicTwirl GateTeleportation DistillationHilbert
open scoped ComplexOrder

namespace Distillation

local notation "Q15" => {x : Fin 4 → ZMod 2 // x ≠ 0}

/-! ### Protocols for the state `|T⟩` -/

section StateT

variable {J : Type} [Fintype J] [DecidableEq J]

/-- The perfect inputs of a protocol for `|T⟩`. -/
theorem blockVec_magicStateT :
    blockVec (fun _ : J => magicStateT) = magicState (Clifford.transversalT J) := by
  rw [magicState_transversalT]
  rfl

theorem magicStateT_apply_ne_zero (a : F2) : magicStateT a ≠ 0 := by
  rw [magicStateT_apply]
  exact mul_ne_zero (Complex.exp_ne_zero _) (by simp)

/-- **Phase errors are enough**: if an operator takes the magic states with every phase error on
`E` to a multiple of the state `w`, it does so for arbitrary errors on `E`, also entangled ones. -/
theorem exists_mulVec_eq_smul_of_ofZ {L' : Type*} {K : Matrix L' (J → F2) ℂ} {w : L' → ℂ}
    {E : Finset J}
    (h : ∀ f : J → F2, (∀ j ∉ E, f j = 0) → ∃ c : ℂ, K *ᵥ (Pauli.toMatrix (Pauli.ofZ f) *ᵥ
      magicState (Clifford.transversalT J)) = c • w)
    {φ : (J → F2) → ℂ} (hφ : φ ∈ perfectOff magicStateT E) : ∃ c : ℂ, K *ᵥ φ = c • w := by
  classical
  refine exists_mulVec_eq_smul (fun χ hχ => ?_) hφ
  have hT := magicStateT_apply_ne_zero
  let d : (J → F2) → ℂ := fun x => ∏ j, χ j (x j) / magicStateT (x j)
  have hd : ∀ x x' : J → F2, (∀ j ∈ E, x j = x' j) → d x = d x' := fun x x' hx =>
    prod_congr rfl fun j _ => by
      by_cases hj : j ∈ E
      · rw [hx j hj]
      · obtain ⟨c, hc⟩ := hχ j hj
        simp only [hc, Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ (hT _)]
  have hχd : blockVec χ = Matrix.diagonal d *ᵥ magicState (Clifford.transversalT J) := by
    funext x
    rw [Matrix.mulVec_diagonal, magicState_transversalT, blockVec_apply, ← prod_mul_distrib]
    exact prod_congr rfl fun j _ => (div_mul_cancel₀ _ (hT _)).symm
  have hterm : ∀ f, ∃ c : ℂ, K *ᵥ ((zCoeff d f • Pauli.toMatrix (Pauli.ofZ f)) *ᵥ
      magicState (Clifford.transversalT J)) = c • w := fun f => by
    rw [Matrix.smul_mulVec, Matrix.mulVec_smul]
    by_cases hf : ∀ j ∉ E, f j = 0
    · obtain ⟨c, hc⟩ := h f hf
      exact ⟨zCoeff d f * c, by rw [hc, smul_smul]⟩
    · push Not at hf
      obtain ⟨j, hj, hfj⟩ := hf
      exact ⟨0, by rw [zCoeff_eq_zero hd hj hfj, zero_smul, zero_smul]⟩
  choose c hc using hterm
  exact ⟨∑ f, c f, by
    rw [hχd, diagonal_eq_sum_zCoeff d, Matrix.sum_mulVec, Matrix.mulVec_sum, sum_smul]
    exact sum_congr rfl fun f _ => hc f⟩

end StateT

/-- A protocol with the 15-qubit code that rejects the phase errors with a syndrome tolerates two
bad inputs: a phase error on at most two qubits without syndrome is a stabilizer, since the code has
distance three. -/
theorem exists_smul_magicStateT_of_card_le_two {K : Matrix F2 (Q15 → F2) ℂ}
    {κ : (Q15 → F2) → ℂ}
    (h : ∀ f ∈ QRM15.C_X.dual, K *ᵥ (Pauli.toMatrix (Pauli.ofZ f) *ᵥ
      magicState (Clifford.transversalT Q15)) = κ f • (xzMat 0 (f ⬝ᵥ 1) *ᵥ magicStateT))
    (h0 : ∀ f ∉ QRM15.C_X.dual, K *ᵥ (Pauli.toMatrix (Pauli.ofZ f) *ᵥ
      magicState (Clifford.transversalT Q15)) = 0)
    {E : Finset Q15} (hE : E.card ≤ 2) {φ : (Q15 → F2) → ℂ} (hφ : φ ∈ perfectOff magicStateT E) :
    ∃ c : ℂ, K *ᵥ φ = c • magicStateT := by
  refine exists_mulVec_eq_smul_of_ofZ (fun f hf => ?_) hφ
  by_cases hX : f ∈ QRM15.C_X.dual
  · have h1 : f ⬝ᵥ 1 = 0 := by
      by_contra hne
      have h3 := QRM15.three_le_hammingNorm_logicalZ hX fun hZ => hne (QRM15.mem_C_Z_iff.1 hZ).2
      have := hammingNorm_le_card_of_forall_notMem hf
      omega
    exact ⟨κ f, by rw [h f hX, h1, xzMat_zero_zero, Matrix.one_mulVec]⟩
  · exact ⟨0, by rw [h0 f hX, zero_smul]⟩

/-- The perfect inputs have the trivial phase error. -/
theorem blockVec_magicStateT_eq_ofZ : blockVec (fun _ : Q15 => magicStateT) =
    Pauli.toMatrix (Pauli.ofZ 0) *ᵥ magicState (Clifford.transversalT Q15) := by
  funext x
  rw [Pauli.toMatrix_ofZ_mulVec_apply, zero_dotProduct, blockVec_magicStateT]
  simp

open Classical in
/-- **Protocol 13.2**: 15-to-1 distillation with the teleported gate and the measurement of the four
`X`-type generators, rejected unless their outcomes are trivial. The branches are the outcomes of
the teleportation. -/
noncomputable def protocol132 : Protocol Q15 F2 (Q15 → F2) where
  magic := magicStateT
  norm_magic := star_magicStateT_dotProduct
  kraus := protocol132Kraus
  tol := 2
  sound b _ hE _ hφ := exists_smul_magicStateT_of_card_le_two
    (fun f hf => (protocol132Kraus_mulVec_ofZ b f).trans (ite_eq_left hf))
    (fun f hf => (protocol132Kraus_mulVec_ofZ b f).trans (ite_eq_right hf)) hE hφ
  accept := 1
  accept_pos := one_pos
  sum_accept := by
    have h := congrArg Matrix.trace (sum_protocol132Kraus_ketBra 0)
    rw [ite_eq_left (Submodule.zero_mem _), ite_eq_left (Submodule.zero_mem _)] at h
    simp only [Matrix.trace_sum, ketBra, Matrix.trace_vecMulVec] at h
    rw [Complex.ofReal_one, ← star_magicStateT_dotProduct, dotProduct_comm, ← h,
      blockVec_magicStateT_eq_ofZ]
    exact sum_congr rfl fun b _ => dotProduct_comm _ _

open Classical in
/-- **Protocol 13.3**: 15-to-1 distillation by the measurement of all 14 generators on the magic
states, rejected unless the syndrome is trivial. Even perfect inputs are accepted only with
probability `2⁻¹⁰`. -/
noncomputable def protocol133 : Protocol Q15 F2 Unit where
  magic := magicStateT
  norm_magic := star_magicStateT_dotProduct
  kraus _ := protocol133Kraus
  tol := 2
  sound _ _ hE _ hφ := exists_smul_magicStateT_of_card_le_two
    (κ := fun _ => (32 : ℂ)⁻¹)
    (fun f hf => (protocol133Kraus_mulVec_ofZ f).trans (ite_eq_left hf))
    (fun f hf => (protocol133Kraus_mulVec_ofZ f).trans (ite_eq_right hf)) hE hφ
  accept := (2 ^ 10 : ℝ)⁻¹
  accept_pos := by positivity
  sum_accept := by
    rw [Fintype.sum_unique, blockVec_magicStateT_eq_ofZ, protocol133Kraus_mulVec_ofZ,
      ite_eq_left (Submodule.zero_mem _), zero_dotProduct, xzMat_zero_zero, Matrix.one_mulVec,
      star_smul, smul_dotProduct, dotProduct_smul, star_magicStateT_dotProduct]
    norm_num

/-- **Protocol 13.2 with correction instead of rejection**: the outcomes of the four `X`-type
generators locate one phase error, which is corrected, and every branch is accepted. The branches
are the outcomes of the teleportation and of the generators. -/
noncomputable def protocol132Correct : Protocol Q15 F2 ((Q15 → F2) × (Fin 4 → F2)) where
  magic := magicStateT
  norm_magic := star_magicStateT_dotProduct
  kraus b := DistillCorrect.kraus b.1 b.2
  tol := 1
  sound b E hE _ hφ := exists_mulVec_eq_smul_of_ofZ (fun f hf => by
    rw [DistillCorrect.kraus_mulVec_ofZ]
    split_ifs with h
    · exact ⟨_, by rw [← h, ← DistillCorrect.eq_corr_syn hE hf, F2.vec_add_self,
        zero_dotProduct, xzMat_zero_zero, Matrix.one_mulVec]⟩
    · exact ⟨0, (zero_smul ℂ _).symm⟩) hφ
  accept := 1
  accept_pos := one_pos
  sum_accept := by
    rw [Fintype.sum_prod_type, DistillCorrect.sum_star_kraus_mulVec, blockVec_magicStateT,
      star_magicState_dotProduct Clifford.transversalT_mem_unitaryGroup, Complex.ofReal_one]

/-! ### Protocol 13.5 -/

section StateR

open FaceDistillation FiveQubit513

/-- **The state `|R₊⟩`** (Gottesman, Section 13.5.3): the eigenvector of the gate `R` with the
projector `MagicTwirl.projRPlus`, normalized with a positive amplitude on `|0⟩`. -/
noncomputable def magicStateR (a : F2) : ℂ :=
  ((Real.sqrt ((1 + (Real.sqrt 3)⁻¹) / 2) : ℝ) : ℂ)⁻¹ * projRPlus a 0

theorem ketBra_magicStateR : ketBra magicStateR = projRPlus := by
  have h0 : projRPlus 0 0 = (((1 + (Real.sqrt 3)⁻¹) / 2 : ℝ) : ℂ) := by
    simp [projRPlus, faceState, invSqrt3, sigmaSum, sigmaX, sigmaY, sigmaZ, xzMat_apply]
    ring
  have hp : (0 : ℝ) < (1 + (Real.sqrt 3)⁻¹) / 2 := by positivity
  have hs : (((Real.sqrt ((1 + (Real.sqrt 3)⁻¹) / 2) : ℝ) : ℂ)⁻¹) *
      ((Real.sqrt ((1 + (Real.sqrt 3)⁻¹) / 2) : ℝ) : ℂ)⁻¹ * projRPlus 0 0 = 1 := by
    rw [h0, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hp.le,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 hp.ne')]
  have hH : projRPlusᴴ = projRPlus := isSpectralFamily_projR.conjTranspose_eq false
  have hr := mul_mul_eq_trace_smul projRPlus (Matrix.single 0 0 1) projRPlus_mul_self
    trace_projRPlus
  ext a b
  have h1 : star (projRPlus b 0) = projRPlus 0 b := by
    conv_rhs => rw [← hH]
    rfl
  have h2 : projRPlus a 0 * projRPlus 0 b = projRPlus 0 0 * projRPlus a b := by
    have h := congrFun (congrFun hr a) b
    simpa [Matrix.mul_apply, Matrix.single_apply, Matrix.trace, F2.sum_eq] using h
  rw [ketBra, Matrix.vecMulVec_apply, Pi.star_apply]
  simp only [magicStateR, star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal]
  rw [← Complex.star_def, h1]
  linear_combination (((Real.sqrt ((1 + (Real.sqrt 3)⁻¹) / 2) : ℝ) : ℂ)⁻¹) *
    ((Real.sqrt ((1 + (Real.sqrt 3)⁻¹) / 2) : ℝ) : ℂ)⁻¹ * h2 + projRPlus a b * hs

theorem star_magicStateR_dotProduct : star magicStateR ⬝ᵥ magicStateR = 1 := by
  rw [← trace_projRPlus, ← ketBra_magicStateR, ketBra, Matrix.trace_vecMulVec, dotProduct_comm]

theorem projRPlus_mulVec_magicStateR : projRPlus *ᵥ magicStateR = magicStateR := by
  rw [← ketBra_magicStateR, ketBra, Matrix.vecMulVec_mulVec, star_magicStateR_dotProduct]
  simp

/-- **The Kraus operator of Protocol 13.5** in the accepted branch: the projection onto the
five-qubit code, the decoding of the transversal logical frame, and `Y H`. The twirl of the inputs
is a separate step (`protocol135Output_eq_kraus`). -/
noncomputable def protocol135Kraus (z : cyclicTransversalFrame.ZeroState) :
    Matrix F2 (Fin 5 → F2) ℂ :=
  corrYH * ((cyclicTransversalFrame.encoderMatrix z)ᴴ * cyclic.projector).submatrix
    logicalEquiv.symm id

/-- The output of Protocol 13.5 is its Kraus operator applied to five twirled inputs. -/
theorem protocol135Output_eq_kraus (z : cyclicTransversalFrame.ZeroState) (ρ : Matrix F2 F2 ℂ) :
    protocol135Output z ρ = protocol135Kraus z * Matrix.piKron (fun _ : Fin 5 => twirlR ρ) *
      (protocol135Kraus z)ᴴ := by
  have hPH : cyclic.projectorᴴ = cyclic.projector := by
    rw [StabCode.projector_eq_projMatrix, Submodule.conjTranspose_projMatrix]
  set E := cyclicTransversalFrame.encoderMatrix z
  set A := Matrix.piKron (fun _ : Fin 5 => twirlR ρ)
  have h : toQubit (Eᴴ * (cyclic.projector * A * cyclic.projector) * E) =
      (Eᴴ * cyclic.projector).submatrix logicalEquiv.symm id * A *
        ((Eᴴ * cyclic.projector).submatrix logicalEquiv.symm id)ᴴ := by
    have h1 : Eᴴ * (cyclic.projector * A * cyclic.projector) * E =
        Eᴴ * cyclic.projector * A * (Eᴴ * cyclic.projector)ᴴ := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hPH]
      simp only [Matrix.mul_assoc]
    rw [h1]
    rfl
  rw [protocol135Output, h, protocol135Kraus, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]
  rfl

theorem twirlR_projRPlus : twirlR projRPlus = projRPlus := by
  rw [twirlR_eq_pinch, projRPlus_mul_self, projRPlus_mul_self, projRMinus_mul_projRPlus,
    Matrix.zero_mul, add_zero]

/-- On five perfect inputs, Protocol 13.5 outputs `|R₊⟩` with probability `1/6`. -/
theorem protocol135Kraus_mul_piKron (z : cyclicTransversalFrame.ZeroState) :
    protocol135Kraus z * Matrix.piKron (fun _ : Fin 5 => projRPlus) * (protocol135Kraus z)ᴴ =
      (6 : ℂ)⁻¹ • projRPlus := by
  have h := protocol135Output_eq z trace_projRPlus (ε := 0)
    (by rw [projRPlus_mul_self, trace_projRPlus]; simp)
  rw [protocol135Output_eq_kraus, twirlR_projRPlus, acc5_zero, err5_zero] at h
  simpa using h

/-- One wrong input `|R₋⟩` is always rejected (eq. (13.42)). -/
theorem protocol135Kraus_mul_oneError (z : cyclicTransversalFrame.ZeroState) (k : Fin 5) :
    protocol135Kraus z * Matrix.piKron (fun j => if j = k then projRMinus else projRPlus) = 0 := by
  have h : ((cyclicTransversalFrame.encoderMatrix z)ᴴ * cyclic.projector).submatrix
      logicalEquiv.symm id * Matrix.piKron (fun j => if j = k then projRMinus else projRPlus) =
      ((cyclicTransversalFrame.encoderMatrix z)ᴴ * (cyclic.projector *
        Matrix.piKron (fun j => if j = k then projRMinus else projRPlus))).submatrix
          logicalEquiv.symm id := by
    rw [← Matrix.mul_assoc]
    rfl
  rw [protocol135Kraus, Matrix.mul_assoc, h, projector_mul_oneError_eq_zero, Matrix.mul_zero]
  exact Matrix.mul_zero _

/-- An accepted output of Protocol 13.5 on the state `|R₊⟩^{⊗5}` is `|R₊⟩`. -/
theorem projRMinus_mul_protocol135Kraus (z : cyclicTransversalFrame.ZeroState) :
    projRMinus * (protocol135Kraus z * Matrix.piKron (fun _ : Fin 5 => projRPlus)) = 0 := by
  have hA : Matrix.piKron (fun _ : Fin 5 => projRPlus) *
      (Matrix.piKron (fun _ : Fin 5 => projRPlus))ᴴ =
        Matrix.piKron (fun _ : Fin 5 => projRPlus) := by
    have hH : projRPlusᴴ = projRPlus := isSpectralFamily_projR.conjTranspose_eq false
    simp only [Matrix.piKron_conjTranspose, Matrix.piKron_mul, hH, projRPlus_mul_self]
  rw [← Matrix.trace_mul_conjTranspose_self_eq_zero_iff, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul]
  have h : projRMinus * (protocol135Kraus z * Matrix.piKron (fun _ : Fin 5 => projRPlus)) *
      ((Matrix.piKron (fun _ : Fin 5 => projRPlus))ᴴ * (protocol135Kraus z)ᴴ * projRMinusᴴ) =
      projRMinus * (protocol135Kraus z * (Matrix.piKron (fun _ : Fin 5 => projRPlus) *
        (Matrix.piKron (fun _ : Fin 5 => projRPlus))ᴴ) * (protocol135Kraus z)ᴴ) * projRMinusᴴ := by
    simp only [Matrix.mul_assoc]
  rw [h, hA, protocol135Kraus_mul_piKron, Matrix.mul_smul, projRMinus_mul_projRPlus, smul_zero,
    Matrix.zero_mul, Matrix.trace_zero]

/-- **Protocol 13.5**: 5-to-1 distillation of `|R₊⟩` with the five-qubit code, rejected unless the
syndrome is trivial. It tolerates one arbitrary bad input, and accepts perfect inputs with
probability `1/6`. -/
noncomputable def protocol135 (z : cyclicTransversalFrame.ZeroState) :
    Protocol (Fin 5) F2 Unit where
  magic := magicStateR
  norm_magic := star_magicStateR_dotProduct
  kraus _ := protocol135Kraus z
  tol := 1
  sound _ E hE φ hφ := exists_mulVec_eq_smul (fun χ hχ => by
    obtain ⟨k, hk⟩ := Finset.card_le_one_iff_subset_singleton.1 hE
    have hχ' : ∀ j, j ≠ k → projRPlus *ᵥ χ j = χ j := fun j hj => by
      obtain ⟨c, hc⟩ := hχ j fun h => hj (Finset.mem_singleton.1 (hk h))
      rw [hc, Matrix.mulVec_smul, projRPlus_mulVec_magicStateR]
    have hdec : blockVec χ = Matrix.piKron (fun _ : Fin 5 => projRPlus) *ᵥ blockVec χ +
        Matrix.piKron (fun j => if j = k then projRMinus else projRPlus) *ᵥ blockVec χ := by
      have hs : χ k = projRPlus *ᵥ χ k + projRMinus *ᵥ χ k := by
        rw [← Matrix.add_mulVec, projRPlus_add_projRMinus, Matrix.one_mulVec]
      have h1 (x : Fin 5 → F2) : ∏ j ∈ univ.erase k, (projRPlus *ᵥ χ j) (x j) =
          ∏ j ∈ univ.erase k, χ j (x j) :=
        prod_congr rfl fun j hj => by rw [hχ' j (Finset.ne_of_mem_erase hj)]
      have h2 (x : Fin 5 → F2) : ∏ j ∈ univ.erase k,
          ((if j = k then projRMinus else projRPlus) *ᵥ χ j) (x j) =
            ∏ j ∈ univ.erase k, χ j (x j) :=
        prod_congr rfl fun j hj => by
          rw [ite_eq_right (Finset.ne_of_mem_erase hj), hχ' j (Finset.ne_of_mem_erase hj)]
      rw [piKron_mulVec_blockVec, piKron_mulVec_blockVec]
      funext x
      rw [Pi.add_apply, blockVec_apply, blockVec_apply, blockVec_apply,
        ← mul_prod_erase univ _ (mem_univ k), ← mul_prod_erase univ _ (mem_univ k),
        ← mul_prod_erase univ (fun j => ((if j = k then projRMinus else projRPlus) *ᵥ χ j) (x j))
          (mem_univ k), h1, h2, ite_eq_left rfl, ← add_mul]
      exact congrArg (· * _) (congrFun hs (x k))
    set v := protocol135Kraus z *ᵥ blockVec χ
    have hv : projRPlus *ᵥ v = v := by
      have h0 : projRMinus *ᵥ v = 0 := by
        change projRMinus *ᵥ (protocol135Kraus z *ᵥ blockVec χ) = 0
        rw [hdec, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
          protocol135Kraus_mul_oneError, Matrix.zero_mulVec, add_zero, Matrix.mulVec_mulVec,
          projRMinus_mul_protocol135Kraus, Matrix.zero_mulVec]
      conv_rhs => rw [← Matrix.one_mulVec v, ← projRPlus_add_projRMinus, Matrix.add_mulVec, h0,
        add_zero]
    refine ⟨star magicStateR ⬝ᵥ v, ?_⟩
    conv_lhs => rw [← hv, ← ketBra_magicStateR, ketBra_mulVec]) hφ
  accept := 1 / 6
  accept_pos := by norm_num
  sum_accept := by
    have h := congrArg Matrix.trace (protocol135Kraus_mul_piKron z)
    rw [Matrix.trace_smul, trace_projRPlus, ← ketBra_magicStateR, piKron_ketBra,
      mul_ketBra_mul_conjTranspose, ketBra, Matrix.trace_vecMulVec] at h
    have hb : (blockVec fun _ : Fin 5 => magicStateR) = fun y => ∏ j, magicStateR (y j) := rfl
    rw [Fintype.sum_unique, dotProduct_comm, hb]
    simpa using h

end StateR

end Distillation
