/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Gadget.TeleportedClifford.ShorConj
import FTQCLean.Stabilizer.Equivalence
import FTQCLean.Stabilizer.Hilbert.Sectors

/-!
# The code of two blocks in which the teleportation ancilla is encoded

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Theorem 13.3 (§13.3). The
ancilla of gate teleportation for a gate `U` on the logical qubits of a block is
`(I ⊗ Ū)|Φ̄⟩ ∝ ∑ₐ |a⟩ ⊗ Ū Π|a⟩`, over the basis states `a` of the physical qubits. It is the encoded
state of `(I ⊗ U)∑ₐ |a⟩|a⟩`, over the logical basis states `a`, for the code of two blocks whose
first block is the complex conjugate code. Conjugation changes a stabilizer code by a Pauli
operator, that is, by signs of the generators (Section 3.3), so this is the code of two blocks up
to signs of the generators and of the logical operators. Preparing the logical state
`(I ⊗ U)∑ₐ |a⟩|a⟩` in this code gives the ancilla of the teleportation gadget itself.

## Main definitions

* `StabCode.LogicalFrame.conjFrame`: the logical operators conjugated by a Pauli operator, for the
  conjugated stabilizer.
* `StabProtocol.Multi.Magic133.Det.AncFrame`: a code of two blocks, with a frame of least weight,
  in which the encoded states of `(I ⊗ U)∑ₐ |a⟩|a⟩` are the ancillas of gate teleportation.

## Main statements

* `StabCode.LogicalFrame.encoderMatrix_conjZeroState`: the encoder of the conjugated code is the
  Pauli operator times the encoder.
* `StabProtocol.Multi.Magic133.Det.nonempty_ancFrame`: every frame of every stabilizer code has
  such a code of two blocks.
-/

open Matrix QCode Pauli

namespace StabCode.LogicalFrame

variable {ι lam : Type*} [Fintype ι] [Fintype lam] {S : StabCode ι}

/-- Conjugation by a Pauli operator does not change the class of a Pauli operator. -/
theorem _root_.Pauli.toSymp_conj (R P : Pauli ι) : (R * P * R⁻¹).toSymp = P.toSymp := by
  rw [GenPauli.toSymp_mul, GenPauli.toSymp_mul, GenPauli.toSymp_inv]
  abel

/-- The conjugate of a Hermitian Pauli operator by a Pauli operator is Hermitian. -/
theorem _root_.Pauli.isHermitian_conj (R : Pauli ι) {P : Pauli ι} (hP : P.IsHermitian) :
    (R * P * R⁻¹).IsHermitian := by
  rw [GenPauli.isHermitian_iff_mul_self] at hP ⊢
  calc R * P * R⁻¹ * (R * P * R⁻¹) = R * (P * P) * R⁻¹ := by group
    _ = 1 := by rw [hP, mul_one, mul_inv_cancel]

/-- **The logical operators conjugated by a Pauli operator** `R`, for the stabilizer `R S R⁻¹`
(Section 3.3). -/
def conjFrame (L : S.LogicalFrame lam) (R : Pauli ι) : (S.conj R).LogicalFrame lam where
  xbar j := R * L.xbar j * R⁻¹
  zbar j := R * L.zbar j * R⁻¹
  isHermitian_xbar j := Pauli.isHermitian_conj R (L.isHermitian_xbar j)
  isHermitian_zbar j := Pauli.isHermitian_conj R (L.isHermitian_zbar j)
  xbar_mem j := by
    rw [normalizer_conj, mem_normalizer_iff_toSymp, Pauli.toSymp_conj, ← mem_normalizer_iff_toSymp]
    exact L.xbar_mem j
  zbar_mem j := by
    rw [normalizer_conj, mem_normalizer_iff_toSymp, Pauli.toSymp_conj, ← mem_normalizer_iff_toSymp]
    exact L.zbar_mem j
  isSymplecticFamily := by
    simpa only [Pauli.toSymp_conj] using L.isSymplecticFamily
  card_eq := by rw [numLogical_conj, L.card_eq]

/-- The logical Pauli operators of the conjugated code are the conjugates of those of the code. -/
theorem toHom_conjFrame [DecidableEq lam] (L : S.LogicalFrame lam) (R : Pauli ι) (P : Pauli lam) :
    (L.conjFrame R).toHom P = R * L.toHom P * R⁻¹ := by
  have h : (L.conjFrame R).toHom = (MulAut.conj R).toMonoidHom.comp L.toHom :=
    Pauli.hom_ext (by
      rw [toHom_scalar_one, MonoidHom.comp_apply, toHom_scalar_one]
      change _ = R * scalar 1 * R⁻¹
      rw [← (GenPauli.scalar_commute 1 R).eq, mul_inv_cancel_right]) (fun j => by
      rw [toHom_X, MonoidHom.comp_apply, toHom_X]; rfl) (fun j => by
      rw [toHom_Z, MonoidHom.comp_apply, toHom_Z]; rfl)
  exact DFunLike.congr_fun h P

variable [DecidableEq ι]

/-- The encoded zero state of the conjugated code. -/
noncomputable def conjZeroState (L : S.LogicalFrame lam) (z : L.ZeroState) (R : Pauli ι) :
    (L.conjFrame R).ZeroState where
  vec := toMatrix R *ᵥ z.vec
  mem_codeSpace := by
    rw [codeSpace_conj]
    exact ⟨z.vec, z.mem_codeSpace, rfl⟩
  zbar_mulVec j := by
    change toMatrix (R * L.zbar j * R⁻¹) *ᵥ (toMatrix R *ᵥ z.vec) = _
    rw [Matrix.mulVec_mulVec, ← map_mul, inv_mul_cancel_right, map_mul, ← Matrix.mulVec_mulVec,
      z.zbar_mulVec]
  norm_eq := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      conjTranspose_toMatrix, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mulVec, z.norm_eq]

/-- **The encoder of the conjugated code** `R S R⁻¹` is `R` times the encoder of the code
(Section 3.4.2). -/
theorem encoderMatrix_conjZeroState [DecidableEq lam] (L : S.LogicalFrame lam) (z : L.ZeroState)
    (R : Pauli ι) :
    (L.conjFrame R).encoderMatrix (L.conjZeroState z R) = toMatrix R * L.encoderMatrix z := by
  ext c x
  change (toMatrix ((L.conjFrame R).toHom (ofX x)) *ᵥ (toMatrix R *ᵥ z.vec)) c =
    (toMatrix R *ᵥ (toMatrix (L.toHom (ofX x)) *ᵥ z.vec)) c
  rw [toHom_conjFrame, Matrix.mulVec_mulVec, ← map_mul, inv_mul_cancel_right, map_mul,
    ← Matrix.mulVec_mulVec]

end StabCode.LogicalFrame

namespace StabProtocol.Multi.Magic133.Det

open PauliFrame PauliFrame.ECCircuit PauliFrame.Ancilla StabCode.LogicalFrame

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : StabCode ι} {lam κ : Type} [Fintype lam]
  [DecidableEq lam]

/-- **A code of two blocks in which the teleportation ancillas are encoded** (Theorem 13.3): a
stabilizer code `T` on the qubits of two blocks with a frame of least weight, whose encoder maps
the logical state `(I ⊗ U)∑ₐ |a⟩|a⟩` to a multiple of the ancilla `(I ⊗ Ū)|Φ̄⟩` of gate
teleportation, for every logical operator `U` of a block. The code differs from the code of two
blocks by signs of the generators only. -/
structure AncFrame (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState) where
  /-- The code of two blocks. -/
  T : StabCode (Fin 2 × ι)
  /-- The code differs from the code of two blocks by signs of the generators. -/
  hT : ∃ R : Pauli (Fin 2 × ι), T = (S.blockPower (Fin 2)).conj R
  /-- The frame of the code of two blocks. -/
  F₂ : T.Frame (Fin 2 × lam) (Fin T.rank)
  /-- An encoded zero state of two blocks. -/
  z₂ : F₂.toLogicalFrame.ZeroState
  /-- The decoder of the frame is of least weight. -/
  hMin₂ : F₂.IsMinWeight
  /-- The scalar between the encoded state and the ancilla. -/
  c : ℂ
  /-- The encoded state of `(I ⊗ U)∑ₐ |a⟩|a⟩` is a multiple of the ancilla `(I ⊗ Ū)|Φ̄⟩`. -/
  encoder_mulVec : ∀ U : Matrix (lam → F2) (lam → F2) ℂ,
    F₂.encoderMatrix z₂ *ᵥ vecState U = c • cliffordAncState S (encodedGate F z U)

/-- The code of the ancillas corrects as many errors as the code. -/
theorem AncFrame.distGE {F : S.Frame lam κ} {z : F.toLogicalFrame.ZeroState} (B : AncFrame F z)
    {d : ℕ} (hd : S.DistGE d) : B.T.DistGE d := by
  obtain ⟨R, hR⟩ := B.hT
  rw [hR]
  exact ((StabCode.isEquivalent_conj R _).distGE_iff d).2 (distGE_blockPower hd 2)

/-- **Every frame of a stabilizer code has a code of two blocks in which the teleportation
ancillas are encoded** (Theorem 13.3, Section 3.3). -/
theorem nonempty_ancFrame (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState) :
    Nonempty (AncFrame F z) := by
  obtain ⟨R, c, -, h⟩ := exists_pauli_cliffordAncState F z
  obtain ⟨F₀, hF₀, -⟩ := StabCode.Frame.exists_blockPower_frame F.toLogicalFrame (Fin 2)
  obtain ⟨z₀⟩ := StabCode.LogicalFrame.nonempty_zeroState F₀.toLogicalFrame
  obtain ⟨d, -, hd⟩ := F.toLogicalFrame.exists_encoderMatrix_eq_smul_blockPowerEnc z
    F₀.toLogicalFrame (fun p => by rw [hF₀]; rfl) (fun p => by rw [hF₀]; rfl) z₀
  obtain ⟨M, hM⟩ := StabCode.exists_isBasis ((S.blockPower (Fin 2)).conj R)
  obtain ⟨F₂, hF₂, -, hMin⟩ := StabCode.exists_frame hM (F₀.toLogicalFrame.conjFrame R)
  obtain ⟨z₂, hz₂⟩ : ∃ z₂ : F₂.toLogicalFrame.ZeroState, F₂.toLogicalFrame.encoderMatrix z₂ =
      Pauli.toMatrix R * F₀.toLogicalFrame.encoderMatrix z₀ := by
    rw [hF₂]
    exact ⟨_, encoderMatrix_conjZeroState _ z₀ R⟩
  refine ⟨⟨_, ⟨R, rfl⟩, F₂, z₂, hMin, d * c, fun U => ?_⟩⟩
  rw [hz₂, ← Matrix.mulVec_mulVec, hd, Matrix.smul_mulVec, Matrix.mulVec_smul, h, smul_smul]

end StabProtocol.Multi.Magic133.Det
