/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Gadget.DistThreeChain
import FTQCLean.FT.CatState
import FTQCLean.Codes.Quantum.TransversalInstances

/-!
# Level reduction for encoded chains on the Steane code

This file instantiates `FTQCLean.FT.Gadget.DistThreeChain` on the Steane `[[7, 1, 3]]` code: every
hypothesis of `FT.distThree_levelReduces` is discharged, so the encoded circuit of a chain of
transversal Hadamard and phase gates, with Shor error correction, preparation of `|0̄⟩` by Shor
error correction and transversal measurement, reduces under adversarial local stochastic noise of
rate `p` to its effective circuit under noise of rate `C(A, 2) p ^ 2`.

The classical decoder of the transversal measurement corrects the measured word to the nearest
codeword of the `[7, 4, 3]` Hamming code and reads the logical bit as its parity: an encoded basis
state `|m̄⟩` is supported on the words of the Hamming code of parity `m`, since the `Z`-type
stabilizers are the `Z`-operators of the dual code and `Z̄ = Z^{⊗7}`.

Source: R. Trivedi, NAT3045 lecture notes (2026), Part 3, §1.3 and §2.1–2.3; D. Gottesman,
*Surviving as a Quantum Computer in a Classical World*, Section 5.1 (Steane code), Section 12.1
(transversal gates), Section 13.1 (measurement and preparation).

## Main definitions

* `Steane713.frame`, `Steane713.zeroState`: a frame of least weight with the transversal logical
  operators, and an encoded `|0̄⟩`.
* `Steane713.measDecoder`: the classical decoder of the transversal measurement.
* `Steane713.cliffordGate`: transversal `H` or `S` according to a bit.

## Main statements

* `Steane713.isTransversalGate_transversalH`, `Steane713.isTransversalGate_transversalS`.
* `Steane713.isMeasDecoder_measDecoder`: the decoder corrects one error on encoded basis states.
* `Steane713.levelReduces`: level reduction for a chain of transversal gates on the Steane code.
* `Steane713.levelReduces_clifford`: the same for a chain of transversal `H` and `S` gates.
* `Steane713.totalVariationDistance_out_ideal_le`: the outcome distribution of one level of
  encoding is within `(n + 2) C(A, 2) p ^ 2` of the ideal one.
-/

open Finset Pauli Matrix FT

namespace Steane713

/-- **Transversal Hadamard is a transversal gate of the Steane code** (Trivedi, NAT3045 (2026),
Part 3, §2.1; Gottesman, Section 11.3). -/
theorem isTransversalGate_transversalH :
    IsTransversalGate code (Clifford.transversalH (Fin 7)) (PauliAut.transversalH (Fin 7)) where
  conjTranspose_mul_self := Matrix.mem_unitaryGroup_iff'.1 Clifford.transversalH_mem_unitaryGroup
  mul_toMatrix := Clifford.transversalH_mul_toMatrix
  weight_le P := (PauliAut.weight_transversalH P).le
  mapAut_eq := mapAut_transversalH

/-- **Transversal phase gate is a transversal gate of the Steane code** (Trivedi, NAT3045 (2026),
Part 3, §2.1; Gottesman, Section 11.3). -/
theorem isTransversalGate_transversalS :
    IsTransversalGate code (Clifford.transversalS (Fin 7)) (PauliAut.transversalS (Fin 7)) where
  conjTranspose_mul_self := Matrix.mem_unitaryGroup_iff'.1 Clifford.transversalS_mem_unitaryGroup
  mul_toMatrix := Clifford.transversalS_mul_toMatrix
  weight_le P := (PauliAut.weight_transversalS P).le
  mapAut_eq := mapAut_transversalS

/-- A frame of the Steane code of least weight extending the transversal logical operators
(Trivedi, NAT3045 (2026), Part 3, §2.2: the table of least-weight corrections). -/
theorem exists_minWeightFrame :
    ∃ F : code.Frame (Fin 1) (Fin code.rank), F.toLogicalFrame = logicalFrame ∧ F.IsMinWeight := by
  obtain ⟨M, hM⟩ := code.exists_isBasis
  obtain ⟨F, hL, -, hmin⟩ := StabCode.exists_frame hM logicalFrame
  exact ⟨F, hL, hmin⟩

/-- **The frame of the Steane code** used for the gadgets (Trivedi, NAT3045 (2026), Part 3,
§2.2): least-weight corrections, logical operators `X̄ = X^{⊗7}`, `Z̄ = Z^{⊗7}`. -/
noncomputable def frame : code.Frame (Fin 1) (Fin code.rank) :=
  exists_minWeightFrame.choose

/-- The frame carries the transversal logical operators (Trivedi, NAT3045 (2026), Part 3,
§2.2). -/
theorem frame_toLogicalFrame : frame.toLogicalFrame = logicalFrame :=
  exists_minWeightFrame.choose_spec.1

/-- The frame has a table of least weight (Trivedi, NAT3045 (2026), Part 3, §2.2). -/
theorem isMinWeight_frame : frame.IsMinWeight :=
  exists_minWeightFrame.choose_spec.2

/-- **The encoded `|0̄⟩` of the Steane code** (Trivedi, NAT3045 (2026), Part 3, §2.3;
Gottesman, Section 5.1). -/
noncomputable def zeroState : frame.toLogicalFrame.ZeroState :=
  Classical.choice (StabCode.LogicalFrame.nonempty_zeroState _)

/-- **The decoder of transversal measurement on the Steane code** (Trivedi, NAT3045 (2026),
Part 3, §2.3; Gottesman, Section 13.1.1): correct the measured word to a codeword of the
`[7, 4, 3]` Hamming code by its syndrome, and read the logical bit as the parity of the corrected
word. -/
def measDecoder (x : Fin 7 → F2) : Fin 1 → F2 :=
  fun _ ↦ 1 ⬝ᵥ (x + Hamming743.decoder (Hamming743.checkMatrix *ᵥ x))

private theorem eq_of_neg_one_pow_val_mul {a b : F2} {c : ℂ} (hc : c ≠ 0)
    (h : (-1 : ℂ) ^ a.val * c = (-1) ^ b.val * c) : a = b := by
  have h' := mul_right_cancel₀ hc h
  fin_cases a <;> fin_cases b
  · rfl
  · exact absurd h' (by change (-1 : ℂ) ^ 0 ≠ (-1) ^ 1; norm_num)
  · exact absurd h' (by change (-1 : ℂ) ^ 1 ≠ (-1) ^ 0; norm_num)
  · rfl

/-- **Support of encoded basis states** (Gottesman, Section 5.1): the encoded state `|m̄⟩` of the
Steane code is supported on the words `y` of the `[7, 4, 3]` Hamming code of parity `m`. -/
theorem support_encoderMatrix_mulVec {F : code.Frame (Fin 1) (Fin code.rank)}
    (hF : F.toLogicalFrame = logicalFrame) (z : F.toLogicalFrame.ZeroState) (m : Fin 1 → F2)
    {y : Fin 7 → F2} (hy : (F.encoderMatrix z *ᵥ Pi.single m 1) y ≠ 0) :
    Hamming743.checkMatrix *ᵥ y = 0 ∧ 1 ⬝ᵥ y = m 0 := by
  set w := F.encoderMatrix z *ᵥ Pi.single m 1 with hw
  have hwS : w ∈ code.codeSpace := by
    rw [← F.toLogicalFrame.range_encoderMatrix z]
    exact LinearMap.mem_range_self _ _
  refine ⟨funext fun i ↦ ?_, ?_⟩
  · change Hamming743.checkMatrix.row i ⬝ᵥ y = 0
    have hP : (ofZ (Hamming743.checkMatrix.row i) : Pauli (Fin 7)) ∈ code := by
      rw [code, CSSCode.ofZ_mem_toStabCode_iff, css, CSSCode.ofWeaklySelfDual_C_Z,
        Hamming743.dual_code]
      exact LinearCode.row_mem_ofGenerator _ i
    have h := congrFun (StabCode.mem_codeSpace.1 hwS _ hP) y
    rw [toMatrix_mulVec_apply] at h
    simp only [GenPauli.ofZ_phase, GenPauli.ofZ_x, GenPauli.ofZ_z, add_zero, ZMod.val_zero,
      pow_zero, one_mul] at h
    exact eq_of_neg_one_pow_val_mul (b := 0) hy (by simpa using h)
  · have hZ := F.toLogicalFrame.toMatrix_toHom_mul_encoderMatrix z (Z 0)
    have hzbar : F.toLogicalFrame.zbar 0 = logicalZ := by rw [hF]; rfl
    rw [StabCode.LogicalFrame.toHom_Z, hzbar] at hZ
    have hZm : toMatrix (Z 0 : Pauli (Fin 1)) *ᵥ Pi.single m 1 =
        (-1 : ℂ) ^ (m 0).val • Pi.single m 1 := by
      funext t
      rw [toMatrix_Z_mulVec_apply, Pi.smul_apply, smul_eq_mul]
      by_cases ht : t = m
      · rw [ht]
      · rw [Pi.single_eq_of_ne ht, mul_zero, mul_zero]
    have h := congrFun (congrArg (· *ᵥ Pi.single m 1) hZ) y
    simp only [← mulVec_mulVec, hZm, mulVec_smul, Pi.smul_apply, smul_eq_mul] at h
    rw [toMatrix_mulVec_apply, logicalZ] at h
    simp only [GenPauli.ofZ_phase, GenPauli.ofZ_x, add_zero, ZMod.val_zero, pow_zero,
      one_mul, GenPauli.ofZ_z] at h
    exact eq_of_neg_one_pow_val_mul hy h

private theorem hammingNorm_x_le_weight (P : Pauli (Fin 7)) : hammingNorm P.x ≤ P.weight := by
  rw [GenPauli.weight_eq_card_support, hammingNorm]
  refine Finset.card_le_card fun i hi ↦ ?_
  rw [Finset.mem_filter] at hi
  exact GenPauli.mem_support.2 (Or.inl hi.2)

/-- **The measurement decoder corrects one error** (Trivedi, NAT3045 (2026), Part 3, §2.3;
Gottesman, Section 13.1.1): on an encoded basis state `|m̄⟩` hit by a Pauli error of weight at
most one, every measured word is decoded to `m`. -/
theorem isMeasDecoder_measDecoder {F : code.Frame (Fin 1) (Fin code.rank)}
    (hF : F.toLogicalFrame = logicalFrame) (z : F.toLogicalFrame.ZeroState) :
    IsMeasDecoder F z measDecoder := by
  intro E hE m x hx
  rw [toMatrix_mulVec_apply] at hx
  obtain ⟨hH, hpar⟩ := support_encoderMatrix_mulVec hF z m (right_ne_zero_of_mul hx)
  have hxe : x = (x + E.x) + E.x := by rw [add_assoc, F2.vec_add_self, add_zero]
  have hsyn : Hamming743.checkMatrix *ᵥ x = Hamming743.checkMatrix *ᵥ E.x := by
    rw [hxe, mulVec_add, hH, zero_add]
  have hdec : Hamming743.decoder (Hamming743.checkMatrix *ᵥ x) = E.x := by
    rw [hsyn]
    exact Hamming743.isSyndromeDecoder_decoder E.x ((hammingNorm_x_le_weight E).trans hE)
  funext i
  rw [Subsingleton.elim i 0, measDecoder, hdec, ← hpar]

/-- **The stabilizer of `|0̄⟩` for the Steane code** with a frame (Trivedi, NAT3045 (2026),
Part 3, §2.3). -/
noncomputable def prepStab : StabCode (Fin 7) :=
  (frame.exists_prepStab zeroState).choose

/-- The frame of the stabilizer of `|0̄⟩` (Trivedi, NAT3045 (2026), Part 3, §2.3). -/
noncomputable def prepFrame : prepStab.Frame (Fin prepStab.numLogical) (Fin code.rank ⊕ Fin 1) :=
  (frame.exists_prepStab zeroState).choose_spec.choose

/-- The Steane stabilizer lies in the stabilizer of `|0̄⟩` (Trivedi, NAT3045 (2026), Part 3,
§2.3). -/
theorem le_prepStab : code ≤ prepStab :=
  (frame.exists_prepStab zeroState).choose_spec.choose_spec.1

/-- The stabilizer of `|0̄⟩` fixes exactly the line of `|0̄⟩` (Trivedi, NAT3045 (2026), Part 3,
§2.3). -/
theorem codeSpace_prepStab :
    prepStab.codeSpace = ℂ ∙ (frame.encoderMatrix zeroState *ᵥ Pi.single 0 1) :=
  (frame.exists_prepStab zeroState).choose_spec.choose_spec.2

/-- **Fault-tolerant gadgets on the Steane code** for a chain of transversal gates (Trivedi,
NAT3045 (2026), Part 3, §1.2 and §2.1–2.3), for `t = 1`. -/
noncomputable def gadgets (n : ℕ) {U : ℕ → Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ}
    {f : ℕ → PauliAut (Fin 7)} (hU : ∀ i, IsTransversalGate code (U i) (f i)) :=
  distThreeGadgets frame zeroState isMinWeight_frame distGE_code prepFrame le_prepStab
    codeSpace_prepStab n hU (isMeasDecoder_measDecoder frame_toLogicalFrame zeroState)

/-- **Level reduction on the Steane code** (Trivedi, NAT3045 (2026), Part 3, §1.3, with `t = 1`).
The encoded circuit of a chain of transversal gates on the Steane code, with Shor error
correction, preparation of `|0̄⟩` by Shor error correction and transversal measurement, is
simulated under adversarial local stochastic noise of rate `p` by its effective circuit under
noise of rate `C(A, 2) p ^ 2`, if every extended rectangle has at most `A` locations. -/
theorem levelReduces (n : ℕ) {U : ℕ → Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ}
    {f : ℕ → PauliAut (Fin 7)} (hU : ∀ i, IsTransversalGate code (U i) (f i)) {Loc : Type}
    [Fintype Loc] [DecidableEq Loc] (own : Loc → Slot Unit) {I : Type*} [Fintype I] {A : ℕ}
    (hA : ∀ ℓ : Fin (n + 2), #(exRec own ℓ.val) ≤ A) {p : ℝ} (hp : 0 ≤ p) :
    LevelReduces I (EncodedChain.encCircuit (gadgets n hU) own)
      ((transversalChain frame zeroState n hU).effCircuit (Fin code.rank → F2)) p
      (A.choose 2 * p ^ 2) :=
  distThree_levelReduces _ _ _ _ _ _ _ _ _ _ own hA hp

/-- Transversal `H` (for `true`) or transversal `S` (for `false`) on the Steane block
(Trivedi, NAT3045 (2026), Part 3, §2.1). -/
noncomputable def cliffordGate (b : Bool) : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ :=
  if b then Clifford.transversalH (Fin 7) else Clifford.transversalS (Fin 7)

/-- The Pauli automorphism of `cliffordGate b` (Trivedi, NAT3045 (2026), Part 3, §2.1). -/
def cliffordAut (b : Bool) : PauliAut (Fin 7) :=
  if b then PauliAut.transversalH (Fin 7) else PauliAut.transversalS (Fin 7)

/-- `cliffordGate b` is a transversal gate of the Steane code (Trivedi, NAT3045 (2026), Part 3,
§2.1). -/
theorem isTransversalGate_cliffordGate (b : Bool) :
    IsTransversalGate code (cliffordGate b) (cliffordAut b) := by
  cases b
  · exact isTransversalGate_transversalS
  · exact isTransversalGate_transversalH

/-- **Level reduction on the Steane code for transversal `H` and `S`** (Trivedi, NAT3045 (2026),
Part 3, §1.3 and §2.1, with `t = 1`): the chain applies transversal `H` or `S` at step `i`
according to the bit `b i`. -/
theorem levelReduces_clifford (n : ℕ) (b : ℕ → Bool) {Loc : Type} [Fintype Loc] [DecidableEq Loc]
    (own : Loc → Slot Unit) {I : Type*} [Fintype I] {A : ℕ}
    (hA : ∀ ℓ : Fin (n + 2), #(exRec own ℓ.val) ≤ A) {p : ℝ} (hp : 0 ≤ p) :
    LevelReduces I
      (EncodedChain.encCircuit (gadgets n fun i ↦ isTransversalGate_cliffordGate (b i)) own)
      ((transversalChain frame zeroState n fun i ↦ isTransversalGate_cliffordGate (b i)).effCircuit
        (Fin code.rank → F2)) p (A.choose 2 * p ^ 2) :=
  levelReduces n _ own hA hp

/-- **Accuracy of one level of encoding on the Steane code** (Trivedi, NAT3045 (2026), Part 3,
§1.3, the bound `δ_TV ≤ p_1 T` with `T = n + 2` locations and `p_1 = C(A, 2) p ^ 2`): under
adversarial local stochastic noise of rate `p`, the outcome distribution of the encoded chain of
transversal gates is within `(n + 2) C(A, 2) p ^ 2` of the ideal outcome distribution of the
chain. -/
theorem totalVariationDistance_out_ideal_le (n : ℕ) {U : ℕ → Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ}
    {f : ℕ → PauliAut (Fin 7)} (hU : ∀ i, IsTransversalGate code (U i) (f i)) {Loc : Type}
    [Fintype Loc] [DecidableEq Loc] (own : Loc → Slot Unit) {I : Type*} [Fintype I] {A : ℕ}
    (hA : ∀ ℓ : Fin (n + 2), #(exRec own ℓ.val) ≤ A) {p : ℝ} (hp : 0 ≤ p)
    (ν : AdvNoise (EncodedChain.encCircuit (gadgets n hU) own) I) (hν : ∀ l, ν.rate l ≤ p) :
    totalVariationDistance ν.out (transversalChain frame zeroState n hU).ideal ≤
      (n + 2 : ℕ) * (A.choose 2 * p ^ 2) := by
  obtain ⟨ν₀, hout, hrate⟩ := levelReduces n hU own hA hp ν hν
  rw [← hout]
  have h := ν₀.totalVariationDistance_out_ideal_le_card_mul hrate
  rwa [Fintype.card_fin] at h

end Steane713
