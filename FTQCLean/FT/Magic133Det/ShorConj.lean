/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HilbertShorEC
import FTQCLean.FT.LogicalClifford
import FTQCLean.FT.Magic133.MagicFrame

/-!
# The magic ancilla and the encoded magic state

Gottesman, *Surviving as a Quantum Computer in a Classical World*, §13.2.2 and §13.3. The gate
`T_j` is teleported through the state `(I ⊗ T̄_j)|Φ̄⟩`, for the encoded Bell state
`|Φ̄⟩ ∝ ∑ₐ |ā⟩|ā⟩` of two blocks. The teleportation gadget of the library uses the vector
`(I ⊗ T̄_j)∑ₐ |ā⟩*|ā⟩`, with the complex conjugate of the encoder on the first block, which is
adapted to a Bell measurement of the physical qubits. The two vectors differ by a Pauli operator
on the first block: complex conjugation maps every Pauli operator to itself up to a sign, and a
Pauli operator can be chosen that corrects the signs of the generators and of the logical
operators.

## Main statements

* `StabCode.LogicalFrame.exists_pauli_conj_encoderMatrix`: the complex conjugate of the encoder
  of a stabilizer code is a Pauli operator times the encoder, up to a scalar.
* `StabProtocol.Multi.Magic133.Det.exists_pauli_magicAnc`: the ancilla of the gate `T_j` is a
  Pauli operator applied to the encoded state `(I ⊗ T_j) ∑ₐ |a⟩|a⟩` of two blocks.
* `StabProtocol.Multi.Magic133.Det.toMatrix_mulVec_mem_nearSpace_mulVec`: a Pauli operator maps
  the states within `s` errors of `|ζ⟩` to the states within `s` errors of its image.
-/

open Finset Matrix

namespace PauliFrame.AncCircuit

open PauliFrame.ECCircuit

/-- **Two Pauli matrices commute up to the sign of their symplectic form.** -/
theorem toMatrix_mul_toMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (P R : Pauli ι) :
    Pauli.toMatrix P * Pauli.toMatrix R =
      sgn (Symp.form P.toSymp R.toSymp) • (Pauli.toMatrix R * Pauli.toMatrix P) := by
  rcases F2.eq_zero_or_eq_one (Symp.form P.toSymp R.toSymp) with h | h
  · rw [h, sgn_zero, one_smul]
    exact Pauli.toMatrix_mul_eq_iff.2 h
  · rw [h, sgn_one, neg_one_smul]
    exact Pauli.toMatrix_mul_eq_neg_iff.2 h

end PauliFrame.AncCircuit

namespace Pauli

variable {ι : Type*} [Fintype ι]

/-- **The conjugation sign of a Pauli operator**: `0` when its phase is real and `1` when it is
imaginary, for the operator written as a phase times `X`'s times `Z`'s. -/
def conjSign (P : Pauli ι) : F2 := ZMod.castHom (show 2 ∣ 4 by decide) F2 P.phase

/-- The complex conjugate of a Pauli operator is the operator up to its conjugation sign. -/
theorem starMulEquiv_eq (P : Pauli ι) :
    starMulEquiv P = GenPauli.scalar (F2.toPhase P.conjSign) * P := by
  have h : ∀ a : ZMod 4, -a = F2.toPhase (ZMod.castHom (show 2 ∣ 4 by decide) F2 a) + a := by
    decide
  ext1
  · simp
  · simp
  · simpa [conjSign] using h P.phase

/-- **Moving a Pauli operator past a complex conjugate**: if the commutation sign of `P` with `R`
is the conjugation sign of `P`, then `P* R = R P`. -/
theorem toMatrix_starMulEquiv_mul [DecidableEq ι] {P R : Pauli ι}
    (h : Symp.form P.toSymp R.toSymp = P.conjSign) :
    toMatrix (starMulEquiv P) * toMatrix R = toMatrix R * toMatrix P := by
  rw [starMulEquiv_eq, map_mul, toMatrix_scalar, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul,
    PauliFrame.AncCircuit.toMatrix_mul_toMatrix P R, h, smul_smul]
  exact (congrArg (· • _) (PauliFrame.ECCircuit.sgn_mul_self P.conjSign)).trans (one_smul _ _)

end Pauli

namespace StabCode.LogicalFrame

open Pauli (toMatrix scalar)

variable {ι lam : Type*} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]
  {S : StabCode ι}

omit [DecidableEq ι] [DecidableEq lam] in
/-- There is a Pauli operator with prescribed commutation signs with the elements of a basis of
the stabilizer and with the logical operators `X̄_j` and `Z̄_j` (Gottesman, Proposition 3.16). -/
theorem exists_pauli_form_eq (L : S.LogicalFrame lam) {κ : Type*} {M : κ → Pauli ι}
    (hM : S.IsBasis M) (s : κ → F2) (a b : lam → F2) :
    ∃ R : Pauli ι, (∀ i, Symp.form (M i).toSymp R.toSymp = s i) ∧
      (∀ j, Symp.form (L.xbar j).toSymp R.toSymp = a j) ∧
      ∀ j, Symp.form (L.zbar j).toSymp R.toSymp = b j := by
  classical
  obtain ⟨E, hE⟩ := hM.exists_syndrome_eq s
  let a' : lam → F2 := fun j => a j + Symp.form (L.xbar j).toSymp E.toSymp
  let b' : lam → F2 := fun j => b j + Symp.form (L.zbar j).toSymp E.toSymp
  have hc : ∀ u v : F2, u + (v + u) = v := by decide
  refine ⟨E * L.toHom (GenPauli.ofX b' * GenPauli.ofZ a'), fun i => ?_, fun j => ?_, fun j => ?_⟩
  · have h1 : Symp.form (M i).toSymp E.toSymp = s i := congrFun hE i
    have h2 := StabCode.mem_normalizer_iff_toSymp.1
      (L.toHom_mem_normalizer (GenPauli.ofX b' * GenPauli.ofZ a')) _
        (StabCode.toSymp_mem_hat (hM.isGeneratedBy.mem i))
    rw [GenPauli.toSymp_mul, map_add, h1, h2, add_zero]
  · have h : Symp.form (L.xbar j).toSymp
        (L.toHom (GenPauli.ofX b' * GenPauli.ofZ a')).toSymp = a' j := by
      rw [← L.toHom_X, L.form_toHom]
      simp [Symp.form_apply]
    rw [GenPauli.toSymp_mul, map_add, h]
    exact hc _ _
  · have h : Symp.form (L.zbar j).toSymp
        (L.toHom (GenPauli.ofX b' * GenPauli.ofZ a')).toSymp = b' j := by
      rw [← L.toHom_Z, L.form_toHom]
      simp [Symp.form_apply]
    rw [GenPauli.toSymp_mul, map_add, h]
    exact hc _ _

/-- A matrix commuting with every `X_j` and every `Z_j` is scalar. -/
theorem _root_.Pauli.exists_eq_smul_one_of_commute {T : Matrix (lam → F2) (lam → F2) ℂ}
    (hX : ∀ j, toMatrix (Pauli.X j) * T = T * toMatrix (Pauli.X j))
    (hZ : ∀ j, toMatrix (Pauli.Z j) * T = T * toMatrix (Pauli.Z j)) : ∃ c : ℂ, T = c • 1 := by
  let H : Subgroup (Pauli lam) :=
    { carrier := {Q | Commute (toMatrix Q) T}
      one_mem' := by simp
      mul_mem' := fun {Q R} hQ hR => by
        change Commute (toMatrix (Q * R)) T
        rw [map_mul]
        exact Commute.mul_left hQ hR
      inv_mem' := fun {Q} hQ => by
        change Commute (toMatrix Q⁻¹) T
        have h1 : toMatrix Q⁻¹ * toMatrix Q = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
        have h2 : toMatrix Q * toMatrix Q⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
        have hQ' : toMatrix Q * T = T * toMatrix Q := hQ
        calc toMatrix Q⁻¹ * T = toMatrix Q⁻¹ * (T * toMatrix Q) * toMatrix Q⁻¹ := by
              rw [Matrix.mul_assoc, Matrix.mul_assoc, h2, Matrix.mul_one]
          _ = T * toMatrix Q⁻¹ := by
              rw [← hQ', ← Matrix.mul_assoc, h1, Matrix.one_mul] }
  have htop : (⊤ : Subgroup (Pauli lam)) ≤ H := by
    rw [← Pauli.closure_generators, Subgroup.closure_le]
    rintro Q ((rfl | ⟨j, rfl⟩) | ⟨j, rfl⟩)
    · change Commute (toMatrix (scalar 1)) T
      rw [Pauli.toMatrix_scalar]
      exact (Commute.one_left T).smul_left _
    · exact hX j
    · exact hZ j
  have hspan : ∀ N : Matrix (lam → F2) (lam → F2) ℂ, N * T = T * N := fun N => by
    have hN : N ∈ Submodule.span ℂ (Set.range fun v : Symp lam F2 => toMatrix (Pauli.herm v)) := by
      rw [Pauli.span_range_toMatrix_herm]; trivial
    induction hN using Submodule.span_induction with
    | mem N hN =>
      obtain ⟨v, rfl⟩ := hN
      exact htop (Subgroup.mem_top (Pauli.herm v))
    | zero => rw [Matrix.zero_mul, Matrix.mul_zero]
    | add A B _ _ hA hB => rw [Matrix.add_mul, Matrix.mul_add, hA, hB]
    | smul c A _ hA => rw [Matrix.smul_mul, Matrix.mul_smul, hA]
  obtain ⟨c, hc⟩ := (Matrix.mem_range_scalar_iff_commute_single' (M := T)).2 fun i j => hspan _
  exact ⟨c, by rw [← hc, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]⟩

/-- **The complex conjugate of the encoder** of a stabilizer code is a Pauli operator times the
encoder, up to a scalar (Section 3.4.2): conjugation maps the stabilizer generators and the
logical operators to themselves up to signs, which a Pauli operator corrects. -/
theorem exists_pauli_conj_encoderMatrix (L : S.LogicalFrame lam) (z : L.ZeroState) :
    ∃ (R : Pauli ι) (c : ℂ), c ≠ 0 ∧ (L.encoderMatrix z).map (starRingEnd ℂ) =
      c • (toMatrix R * L.encoderMatrix z) := by
  obtain ⟨M, hM⟩ := S.exists_isBasis
  obtain ⟨R, hRM, hRX, hRZ⟩ := L.exists_pauli_form_eq hM (fun i => (M i).conjSign)
    (fun j => (L.xbar j).conjSign) (fun j => (L.zbar j).conjSign)
  set E := L.encoderMatrix z with hE
  set E' := E.map (starRingEnd ℂ) with hE'
  have hR1 : toMatrix R⁻¹ * toMatrix R = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have hR2 : toMatrix R * toMatrix R⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  -- moving `R` to the other side
  have hmove : ∀ P : Pauli ι, Symp.form P.toSymp R.toSymp = P.conjSign →
      toMatrix P * toMatrix R⁻¹ = toMatrix R⁻¹ * toMatrix (Pauli.starMulEquiv P) := fun P hP => by
    calc toMatrix P * toMatrix R⁻¹
        = toMatrix R⁻¹ * (toMatrix R * toMatrix P) * toMatrix R⁻¹ := by
          rw [← Matrix.mul_assoc, hR1, Matrix.one_mul]
      _ = toMatrix R⁻¹ * toMatrix (Pauli.starMulEquiv P) := by
          rw [← Pauli.toMatrix_starMulEquiv_mul hP, Matrix.mul_assoc, Matrix.mul_assoc, hR2,
            Matrix.mul_one]
  have hint : ∀ (P : Pauli ι) (Q : Pauli lam), Symp.form P.toSymp R.toSymp = P.conjSign →
      toMatrix P * E = E * toMatrix Q →
      toMatrix P * (toMatrix R⁻¹ * E') =
        toMatrix R⁻¹ * E' * toMatrix (Pauli.starMulEquiv Q) := by
    intro P Q hP h
    have h1 := congrArg (fun A => A.map (starRingEnd ℂ)) h
    rw [Matrix.map_mul, Matrix.map_mul, ← Pauli.toMatrix_starMulEquiv,
      ← Pauli.toMatrix_starMulEquiv] at h1
    rw [← Matrix.mul_assoc, hmove P hP, Matrix.mul_assoc, h1, Matrix.mul_assoc]
  -- the columns lie in the code space
  have hcode : E * (Eᴴ * (toMatrix R⁻¹ * E')) = toMatrix R⁻¹ * E' := by
    refine Matrix.mulVec_injective <| funext <| fun x => ?_
    rw [← Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    refine L.encoderMatrix_mul_conjTranspose_mulVec z ?_
    refine hM.isGeneratedBy.mem_codeSpace_iff.2 fun i => ?_
    have hEi : toMatrix (M i) * E = E * toMatrix 1 := by
      rw [map_one, Matrix.mul_one]
      refine Matrix.mulVec_injective <| funext <| fun x => ?_
      rw [← Matrix.mulVec_mulVec]
      exact StabCode.mem_codeSpace.1 (L.range_encoderMatrix z ▸
        LinearMap.mem_range_self (L.encoderMatrix z).mulVecLin x) _ (hM.isGeneratedBy.mem i)
    have h := hint (M i) 1 (hRM i) hEi
    rw [map_one, map_one, Matrix.mul_one] at h
    have h' := congrArg (· *ᵥ x) h
    rwa [← Matrix.mulVec_mulVec] at h'
  -- the logical matrix is scalar
  have hcomm : ∀ (P : Pauli lam), Pauli.starMulEquiv P = P →
      Symp.form (L.toHom P).toSymp R.toSymp = (L.toHom P).conjSign →
      toMatrix P * (Eᴴ * (toMatrix R⁻¹ * E')) = Eᴴ * (toMatrix R⁻¹ * E') * toMatrix P := by
    intro P hP hf
    have h := hint (L.toHom P) P hf (L.toMatrix_toHom_mul_encoderMatrix z P)
    rw [hP] at h
    have h2 : toMatrix P * Eᴴ * E = Eᴴ * toMatrix (L.toHom P) * E := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, L.toMatrix_toHom_mul_encoderMatrix z P,
        L.conjTranspose_encoderMatrix_mul_self z, ← Matrix.mul_assoc,
        L.conjTranspose_encoderMatrix_mul_self z, Matrix.mul_one, Matrix.one_mul]
    calc toMatrix P * (Eᴴ * (toMatrix R⁻¹ * E'))
        = toMatrix P * Eᴴ * E * (Eᴴ * (toMatrix R⁻¹ * E')) := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, hcode]
      _ = Eᴴ * toMatrix (L.toHom P) * (E * (Eᴴ * (toMatrix R⁻¹ * E'))) := by
          rw [h2, Matrix.mul_assoc]
      _ = Eᴴ * (toMatrix R⁻¹ * E') * toMatrix P := by
          rw [hcode, Matrix.mul_assoc, h, ← Matrix.mul_assoc]
  obtain ⟨c, hc⟩ := Pauli.exists_eq_smul_one_of_commute
    (fun j => hcomm (Pauli.X j) (Pauli.starMulEquiv_X j) (by rw [L.toHom_X]; exact hRX j))
    (fun j => hcomm (Pauli.Z j) (Pauli.starMulEquiv_Z j) (by rw [L.toHom_Z]; exact hRZ j))
  have hfin : E' = c • (toMatrix R * E) := by
    rw [hc, Matrix.mul_smul, Matrix.mul_one] at hcode
    rw [← Matrix.mul_smul, hcode, ← Matrix.mul_assoc, hR2, Matrix.one_mul]
  refine ⟨R, c, fun h0 => ?_, hfin⟩
  have hE0 : E = 0 := by
    ext a b
    have := congrFun (congrFun hfin a) b
    simpa [h0, hE'] using this
  have h1 := L.conjTranspose_encoderMatrix_mul_self z
  rw [← hE, hE0, Matrix.mul_zero] at h1
  simpa using congrFun (congrFun h1 0) 0

end StabCode.LogicalFrame

namespace StabProtocol.Multi.Magic133.Det

open QCode PauliFrame PauliFrame.ECCircuit PauliFrame.Ancilla StabCode.LogicalFrame

/-! ### Pauli operators and the states near a state -/

/-- **A Pauli operator maps the states within `s` Pauli errors of `|ζ⟩` to the states within `s`
Pauli errors of its image** (Definition 10.1). -/
theorem toMatrix_mulVec_mem_nearSpace_mulVec {Q : Type*} [Fintype Q] [DecidableEq Q]
    (P : Pauli Q) {ζ ψ : (Q → F2) → ℂ} {s : ℕ} (hψ : ψ ∈ nearSpace ζ s) :
    Pauli.toMatrix P *ᵥ ψ ∈ nearSpace (Pauli.toMatrix P *ᵥ ζ) s := by
  induction hψ using Submodule.span_induction with
  | mem φ hφ =>
    obtain ⟨E, hE, rfl⟩ := hφ
    rw [Matrix.mulVec_mulVec, AncCircuit.toMatrix_mul_toMatrix P E, Matrix.smul_mulVec,
      ← Matrix.mulVec_mulVec]
    exact Submodule.smul_mem _ _ (toMatrix_mulVec_mem_nearSpace hE _)
  | zero => rw [Matrix.mulVec_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [Matrix.mulVec_add]; exact add_mem hx hy
  | smul c x _ hx => rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ c hx

/-! ### The magic ancilla -/

variable {ι : Type} [Fintype ι] [DecidableEq ι] {lam : Type} [Fintype lam] [DecidableEq lam]
  {S : StabCode ι}

/-- The product encoder of two blocks maps the vectorization of a logical matrix `A` to that of
`E A Eᵀ`, for the encoder `E` of a block (Section 11.2.2). -/
theorem blockPowerEnc_mulVec_vecState (L : S.LogicalFrame lam) (z : L.ZeroState)
    (A : Matrix (lam → F2) (lam → F2) ℂ) :
    L.blockPowerEnc z (Fin 2) *ᵥ vecState A =
      vecState (L.encoderMatrix z * A * (L.encoderMatrix z)ᵀ) := by
  funext u
  let e := ((qubitBlocks (Fin 2) lam).trans (piFinTwoEquiv fun _ => lam → F2)).symm
  refine (e.sum_comp _).symm.trans ?_
  rw [Fintype.sum_prod_type]
  simp only [vecState, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [blockPowerEnc, Matrix.submatrix_apply, Matrix.piKron_apply, Fin.prod_univ_two]
  change L.encoderMatrix z (fun i => u (0, i)) a * L.encoderMatrix z (fun i => u (1, i)) b *
    A b a = _
  ring

/-- **The ancilla of a gate and the encoded state of the gate** (Section 13.2.2): for a gate `U`
on the logical qubits of a block, the ancilla `(I ⊗ Ū)|Φ̄⟩` of the teleportation gadget is a Pauli
operator applied to the encoded state `(I ⊗ U)∑ₐ |a⟩|a⟩` of two blocks, up to a scalar. -/
theorem exists_pauli_cliffordAncState {κ : Type*} (F : S.Frame lam κ)
    (z : F.toLogicalFrame.ZeroState) :
    ∃ (R : Pauli (Fin 2 × ι)) (c : ℂ), c ≠ 0 ∧ ∀ U : Matrix (lam → F2) (lam → F2) ℂ,
      Pauli.toMatrix R *ᵥ (F.toLogicalFrame.blockPowerEnc z (Fin 2) *ᵥ vecState U) =
        c • cliffordAncState S (encodedGate F z U) := by
  obtain ⟨R, c, hc, h⟩ := F.toLogicalFrame.exists_pauli_conj_encoderMatrix z
  set E := F.toLogicalFrame.encoderMatrix z with hE
  obtain ⟨d, hd, hR⟩ : ∃ d : ℂ, d ≠ 0 ∧
      Pauli.toMatrix (GenPauli.ofSymp R.toSymp) = d • Pauli.toMatrix R := by
    refine ⟨(Pauli.phaseChar R.phase)⁻¹, inv_ne_zero (GenPauli.addChar_ne_zero _ _), ?_⟩
    have h1 : Pauli.toMatrix R = Pauli.phaseChar R.phase •
        Pauli.toMatrix (GenPauli.ofSymp R.toSymp) := by
      conv_lhs => rw [GenPauli.eq_scalar_mul_ofSymp R]
      rw [map_mul, GenPauli.toMatrix_scalar, Matrix.smul_mul, Matrix.one_mul]
    rw [h1, smul_smul, inv_mul_cancel₀ (GenPauli.addChar_ne_zero _ _), one_smul]
  have hpr : Eᴴ * S.projector = Eᴴ := by
    have h1 : S.projector * E = E := Matrix.mulVec_injective <| funext <| fun v => by
      rw [← Matrix.mulVec_mulVec, StabCode.projector_eq_projMatrix]
      exact Submodule.projMatrix_mulVec_of_mem _ (encoderMatrix_mulVec_mem_codeSpace F z v)
    have h2 := congrArg Matrix.conjTranspose h1
    rwa [Matrix.conjTranspose_mul, StabCode.projector_eq_projMatrix,
      (Submodule.projMatrix_isHermitian _).eq, ← StabCode.projector_eq_projMatrix] at h2
  have h0 : Pauli.toMatrix (GenPauli.ofSymp (0 : Symp ι F2)) = 1 := map_one _
  refine ⟨GenPauli.ofSymp (pairSymp (R.toSymp, 0)), d * c⁻¹,
    mul_ne_zero hd (inv_ne_zero hc), fun U => ?_⟩
  have hE' : Eᵀ * (Pauli.toMatrix (GenPauli.ofSymp R.toSymp))ᵀ = (d * c⁻¹) • Eᴴ := by
    have h3 : Pauli.toMatrix R * E = c⁻¹ • E.map (starRingEnd ℂ) := by
      rw [h, smul_smul, inv_mul_cancel₀ hc, one_smul]
    rw [← Matrix.transpose_mul, hR, Matrix.smul_mul, h3, smul_smul]
    rfl
  rw [blockPowerEnc_mulVec_vecState, toMatrix_pairSymp_mulVec_vecState, h0, Matrix.one_mul, ← hE,
    Matrix.mul_assoc, hE', Matrix.mul_smul, cliffordAncState, encodedGate, ← hE,
    Matrix.mul_assoc (E * U), hpr]
  rfl

end StabProtocol.Multi.Magic133.Det
