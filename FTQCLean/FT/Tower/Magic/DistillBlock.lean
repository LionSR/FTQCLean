/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.DistillationHilbert

/-!
# One faulty magic state in a 15-qubit distillation block is corrected

In the 15-to-1 distillation of Bravyi–Kitaev (quant-ph/0403025; Gottesman, Section 13.5.1,
Protocol 13.2), the transversal `R_{π/8}` is applied to the 15 qubits of an encoded state of the
`[[15, 1, 3]]` code `QRM15` by teleportation through 15 magic states. Teleportation turns any
state of the magic qubit at position `j`, however faulty, into a diagonal operator on the data
qubit `j` alone (`DistillationHilbert.teleport_error_local`): a Pauli `Z`, or the coherent
`R_{π/4}` left by a wrongly addressed phase correction, or any diagonal operator.

This file shows that one such operator is removed exactly by non-adaptive syndrome decoding: the
syndrome of the `X`-stabilizers (the simplex code, dual of the `[15, 11, 3]` Hamming code) is
measured, the `Z` on the qubit named by the syndrome is applied, and the code is decoded. Every
syndrome branch then returns the logical state `R_{-π/8} ψ`, multiplied by a scalar that depends
on the operator and the branch but not on `ψ` (`Magic.rm15_gadget_exact`). This is the
correction-based form of the distillation step: two faulty magic states in one block are needed
for a logical error, so the output error rate is `O(ε²)` (correction) rather than the `O(ε³)` of
detection (Gottesman, Section 13.5.2), which is enough for the threshold argument.

## Modelling choices

* The faulty operator is a diagonal operator acting on one position `j` only; this is the general
  form of the teleported error of one faulty magic state (`teleport_error_local`). Errors with an
  `X` component on the data never arise from the magic states, so only the `X`-stabilizer syndrome
  is used.
* The decoding is given by its Kraus operators `decodeKraus σ`, one per syndrome `σ`: projection
  onto the syndrome-`σ` eigenspace of the `X`-stabilizers, correction by `Z` at the qubit `σ`
  (none for `σ = 0`), and the decoder `E†` of the code. The syndrome is a register of junk that
  the classical output marginalizes.

## Main definitions

* `FTQCLean.Tower.Magic.synX`: the Hamming syndrome of a phase error.
* `FTQCLean.Tower.Magic.synProj`: the projection onto an `X`-stabilizer syndrome.
* `FTQCLean.Tower.Magic.synCorr`: the phase error of weight at most one with a given syndrome.
* `FTQCLean.Tower.Magic.decodeKraus`: the Kraus operator of a syndrome branch of the decoding.

## Main statements

* `FTQCLean.Tower.Magic.synProj_mulVec_ofZ_encoder`: the syndrome projection of a phase error on
  an encoded state.
* `FTQCLean.Tower.Magic.rm15_gadget_exact`: one faulty position after transversal `R_{π/8}` is
  corrected exactly in every syndrome branch.
-/

open Finset Matrix GateTeleportation DistillationHilbert

namespace FTQCLean.Tower.Magic

local notation "Q15" => {x : Fin 4 → ZMod 2 // x ≠ 0}

/-! ### Syndromes of phase errors -/

/-- The `X`-stabilizer syndrome of a phase error `Z^e`: the sum of the positions in `e`, as
vectors of `F2^4` (the check matrix of the Hamming code, whose columns are the 15 nonzero
vectors). -/
def synX (e : Q15 → F2) : Fin 4 → F2 := binaryHammingMatrix (Fin 4) *ᵥ e

/-- The `X`-stabilizer `X^{stabX a}` of the functional `a`: `q ↦ a · q`. -/
def stabX (a : Fin 4 → F2) : Q15 → F2 := fun q => a ⬝ᵥ q.1

theorem dotProduct_stabX (e : Q15 → F2) (a : Fin 4 → F2) :
    e ⬝ᵥ stabX a = a ⬝ᵥ synX e := by
  simp only [stabX, synX, dotProduct, mulVec, binaryHammingMatrix_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun q _ => sum_congr rfl fun i _ => by ring

theorem stabX_mem_C_X (a : Fin 4 → F2) : stabX a ∈ QRM15.C_X := by
  rw [QRM15.C_X_eq_dual_binaryHammingCode, LinearCode.mem_dual]
  intro e he
  rw [binaryHammingCode, LinearCode.mem_ofCheck] at he
  rw [dotProduct_stabX]
  change a ⬝ᵥ (binaryHammingMatrix (Fin 4) *ᵥ e) = 0
  rw [he, dotProduct_zero]

/-- The phase error of weight at most one with syndrome `σ`: `Z` at the position `σ`, or nothing
for `σ = 0` (Hamming decoding). -/
noncomputable def synCorr (σ : Fin 4 → F2) : Q15 → F2 :=
  if h : σ = 0 then 0 else Pi.single ⟨σ, h⟩ 1

theorem synX_single (q : Q15) : synX (Pi.single q 1) = q.1 := by
  ext i
  simp [synX, mulVec, dotProduct, Pi.single_apply]

theorem synX_synCorr (σ : Fin 4 → F2) : synX (synCorr σ) = σ := by
  unfold synCorr
  split_ifs with h
  · rw [h]
    ext i
    simp [synX]
  · exact synX_single _

theorem synCorr_synX_single (q : Q15) : synCorr (synX (Pi.single q 1)) = Pi.single q 1 := by
  rw [synX_single, synCorr, dite_eq_right q.2]

theorem synCorr_zero : synCorr 0 = 0 := by
  rw [synCorr, dite_eq_left rfl]

/-! ### Stabilizers, phase errors and the syndrome projection -/

/-- The `X`-stabilizers fix the logical basis. -/
theorem toMatrix_ofX_mulVec_logicalKet {c : Q15 → F2} (hc : c ∈ QRM15.C_X) (a : F2) :
    Pauli.toMatrix (Pauli.ofX c) *ᵥ QRM15.logicalKet a = QRM15.logicalKet a := by
  rw [QRM15.logicalKet, Matrix.mulVec_smul, CSSCode.toMatrix_ofX_mulVec_cosetState,
    CSSCode.cosetState_eq_of_sub_mem (by rwa [add_sub_cancel_left])]

/-- The `X`-stabilizers fix every encoded state. -/
theorem toMatrix_ofX_mulVec_encoder {c : Q15 → F2} (hc : c ∈ QRM15.C_X) (v : F2 → ℂ) :
    Pauli.toMatrix (Pauli.ofX c) *ᵥ (QRM15.encoder *ᵥ v) = QRM15.encoder *ᵥ v := by
  rw [QRM15.encoder_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    toMatrix_ofX_mulVec_logicalKet hc, toMatrix_ofX_mulVec_logicalKet hc]

/-- `X^c Z^e = (-1)^{e · c} Z^e X^c`. -/
theorem toMatrix_ofX_mulVec_ofZ (c e : Q15 → F2) (w : (Q15 → F2) → ℂ) :
    Pauli.toMatrix (Pauli.ofX c) *ᵥ (Pauli.toMatrix (Pauli.ofZ e) *ᵥ w) =
      (-1 : ℂ) ^ (e ⬝ᵥ c).val •
        (Pauli.toMatrix (Pauli.ofZ e) *ᵥ (Pauli.toMatrix (Pauli.ofX c) *ᵥ w)) := by
  ext y
  rw [CSSCode.toMatrix_ofX_mulVec_apply, CSSCode.toMatrix_ofZ_mulVec_apply, Pi.smul_apply,
    CSSCode.toMatrix_ofZ_mulVec_apply, CSSCode.toMatrix_ofX_mulVec_apply, dotProduct_add,
    CSSCode.neg_one_pow_val_add, smul_eq_mul]
  ring

/-- `Z^e Z^e = 1`. -/
theorem toMatrix_ofZ_mulVec_ofZ_self (e : Q15 → F2) (w : (Q15 → F2) → ℂ) :
    Pauli.toMatrix (Pauli.ofZ e) *ᵥ (Pauli.toMatrix (Pauli.ofZ e) *ᵥ w) = w := by
  ext y
  rw [CSSCode.toMatrix_ofZ_mulVec_apply, CSSCode.toMatrix_ofZ_mulVec_apply, ← mul_assoc,
    ← CSSCode.neg_one_pow_val_add, ← two_mul, show (2 : F2) = 0 from rfl, zero_mul]
  simp [show (0 : F2).val = 0 from rfl]

/-- The projection onto the `X`-stabilizer syndrome `σ`:
`Π_σ = 2^{-4} ∑_a (-1)^{a · σ} X^{stabX a}`. -/
noncomputable def synProj (σ : Fin 4 → F2) : Matrix (Q15 → F2) (Q15 → F2) ℂ :=
  (16 : ℂ)⁻¹ • ∑ a : Fin 4 → F2, (-1 : ℂ) ^ (a ⬝ᵥ σ).val • Pauli.toMatrix (Pauli.ofX (stabX a))

private theorem add_eq_zero_iff_eq' (σ s : Fin 4 → F2) : σ + s = 0 ↔ s = σ := by
  constructor
  · intro h
    ext i
    have hi := congrFun h i
    simp only [Pi.add_apply, Pi.zero_apply] at hi
    revert hi
    generalize σ i = x
    generalize s i = y
    revert x y
    decide
  · rintro rfl
    exact F2.vec_add_self _

/-- **The syndrome projection of a phase error on an encoded state**: `Π_σ Z^e E v` is `Z^e E v`
when the syndrome of `e` is `σ`, and `0` otherwise (Gottesman, eq. (13.24), syndrome by
syndrome). -/
theorem synProj_mulVec_ofZ_encoder (σ : Fin 4 → F2) (e : Q15 → F2) (v : F2 → ℂ) :
    synProj σ *ᵥ (Pauli.toMatrix (Pauli.ofZ e) *ᵥ (QRM15.encoder *ᵥ v)) =
      if synX e = σ then Pauli.toMatrix (Pauli.ofZ e) *ᵥ (QRM15.encoder *ᵥ v) else 0 := by
  set w := Pauli.toMatrix (Pauli.ofZ e) *ᵥ (QRM15.encoder *ᵥ v)
  have hterm : ∀ a : Fin 4 → F2, ((-1 : ℂ) ^ (a ⬝ᵥ σ).val •
      Pauli.toMatrix (Pauli.ofX (stabX a))) *ᵥ w =
        (-1 : ℂ) ^ (a ⬝ᵥ (σ + synX e)).val • w := by
    intro a
    rw [Matrix.smul_mulVec, toMatrix_ofX_mulVec_ofZ, toMatrix_ofX_mulVec_encoder (stabX_mem_C_X a),
      smul_smul, dotProduct_stabX, dotProduct_add, CSSCode.neg_one_pow_val_add]
  rw [synProj, Matrix.smul_mulVec, Matrix.sum_mulVec]
  simp only [hterm]
  rw [← Finset.sum_smul, HierarchyTeleportation.sum_neg_one_pow_dotProduct, smul_smul]
  simp only [add_eq_zero_iff_eq', Fintype.card_fin]
  split_ifs
  · norm_num
  · simp

/-! ### Decoding with one correction -/

/-- The Kraus operator of the syndrome branch `σ` of the decoding: project onto the syndrome `σ`,
apply the correction `Z^{synCorr σ}`, decode. -/
noncomputable def decodeKraus (σ : Fin 4 → F2) : Matrix F2 (Q15 → F2) ℂ :=
  QRM15.decoder * Pauli.toMatrix (Pauli.ofZ (synCorr σ)) * synProj σ

/-- The decoding of a phase error of weight at most one on an encoded state: in the branch of its
own syndrome it is corrected, and every other branch vanishes. -/
theorem decodeKraus_mulVec_ofZ_encoder (σ : Fin 4 → F2) {e : Q15 → F2}
    (he : synCorr (synX e) = e) (v : F2 → ℂ) :
    decodeKraus σ *ᵥ (Pauli.toMatrix (Pauli.ofZ e) *ᵥ (QRM15.encoder *ᵥ v)) =
      if e = synCorr σ then v else 0 := by
  rw [decodeKraus, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    synProj_mulVec_ofZ_encoder]
  by_cases hσ : synX e = σ
  · rw [ite_eq_left hσ, ← hσ, he, ite_eq_left rfl, toMatrix_ofZ_mulVec_ofZ_self,
      QRM15.decoder_mulVec_encoder_mulVec]
  · rw [ite_eq_right hσ, Matrix.mulVec_zero, Matrix.mulVec_zero, ite_eq_right]
    rintro rfl
    exact hσ (synX_synCorr σ)

/-- **One faulty position in a 15-qubit distillation block is corrected exactly**
(Bravyi–Kitaev, quant-ph/0403025; Gottesman, Section 13.5.1). Let `d` be a diagonal operator
acting on the position `j` only (the teleported error of one faulty magic state,
`DistillationHilbert.teleport_error_local`). After the transversal `R_{π/8}` on the encoded state
`E ψ` and the error `diag(d)`, every syndrome branch `σ` of the decoding returns the logical
`R_{-π/8} ψ` (`QRM15.transversalT_mul_encoder`, Gottesman eq. (13.22)) times the scalar
`d̂(synCorr σ)`, the coefficient of the correction `Z^{synCorr σ}` in the expansion of `diag(d)`
in phase operators. The scalars do not depend on `ψ`, so the decoded state is exact. -/
theorem rm15_gadget_exact {d : (Q15 → F2) → ℂ} {j : Q15}
    (hd : ∀ x x' : Q15 → F2, x j = x' j → d x = d x') (ψ : F2 → ℂ) (σ : Fin 4 → F2) :
    decodeKraus σ *ᵥ
        (Matrix.diagonal d *ᵥ (Clifford.transversalT Q15 *ᵥ (QRM15.encoder *ᵥ ψ))) =
      zCoeff d (synCorr σ) • (Qubit.rot (-(Real.pi / 8)) *ᵥ ψ) := by
  set v := Qubit.rot (-(Real.pi / 8)) *ᵥ ψ
  have hT : Clifford.transversalT Q15 *ᵥ (QRM15.encoder *ᵥ ψ) = QRM15.encoder *ᵥ v := by
    rw [Matrix.mulVec_mulVec, QRM15.transversalT_mul_encoder, ← Matrix.mulVec_mulVec]
  have hdE : ∀ x x' : Q15 → F2, (∀ i ∈ ({j} : Finset Q15), x i = x' i) → d x = d x' :=
    fun x x' h => hd x x' (h j (mem_singleton_self j))
  have hterm : ∀ f : Q15 → F2,
      decodeKraus σ *ᵥ ((zCoeff d f • Pauli.toMatrix (Pauli.ofZ f)) *ᵥ (QRM15.encoder *ᵥ v)) =
        if f = synCorr σ then zCoeff d f • v else 0 := by
    intro f
    rw [Matrix.smul_mulVec, Matrix.mulVec_smul]
    by_cases hz : zCoeff d f = 0
    · rw [hz, zero_smul]
      split_ifs <;> simp
    · have hf : ∀ i, i ≠ j → f i = 0 := fun i hi => by
        by_contra hfi
        exact hz (zCoeff_eq_zero hdE (by simpa using hi) hfi)
      have hcorr : synCorr (synX f) = f := by
        rcases F2.eq_zero_or_eq_one (f j) with h0 | h1
        · have : f = 0 := funext fun i => by
            by_cases hi : i = j
            · rw [hi, h0]; rfl
            · exact hf i hi
          rw [this, show synX 0 = 0 from by ext; simp [synX], synCorr_zero]
        · have : f = Pi.single j 1 := funext fun i => by
            by_cases hi : i = j
            · rw [hi, h1, Pi.single_eq_same]
            · rw [hf i hi, Pi.single_eq_of_ne hi]
          rw [this, synCorr_synX_single]
      rw [decodeKraus_mulVec_ofZ_encoder σ hcorr]
      split_ifs <;> simp
  rw [hT, diagonal_eq_sum_zCoeff, Matrix.sum_mulVec, Matrix.mulVec_sum]
  simp only [hterm]
  rw [Finset.sum_ite_eq' univ (synCorr σ) (fun f => zCoeff d f • v), ite_eq_left (mem_univ _)]

end FTQCLean.Tower.Magic
