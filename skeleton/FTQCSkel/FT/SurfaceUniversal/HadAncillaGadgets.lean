/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceUniversal.SrcFactory
import FTQCSkel.FT.SurfaceUniversal.HadAncilla
import FTQCSkel.FT.SurfaceUniversal.HadLogic

/-!
# The gadgets of the Hadamard program on the register with an ancilla

The steps of `hadProg x` are run by the gadgets of the library on the register of `|κ| + 2`
patches, read through the encoding `ancEnc` (the spare `|0̄⟩` patch is the ancilla `none`):

* the measurements of `Z_x Z_a` and `X_x X_a` are the merge-and-split of the patch of `x` with
  the ancilla patch (`MergeRecords.patchGadget`, generic in the two patches);
* the measurement of `X_a` is the rough merge of the ancilla with the spare `|+̄⟩` patch;
* the reset of the ancilla to `|0⟩` is the reset of its patch (`PrepRecords.patchGadget`);
* the reset of the ancilla to `|Y⟩` is the destructive readout of its patch followed by the
  state delivered by a source (`PatchSource.toAncGadget`), the factory of `|Y⟩` in the library.

`CliffLib.hadSteps` collects them with the common weight `U + β_S` (`U` the uniform bound,
`β_S` the weight of the source).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
Sections 17.3.2 to 17.3.4.
-/

open Finset Matrix PatchRegister

namespace SurfaceComputation

open LatticeSurgery LatticeSurgery.Seam LatticeSurgery.Seam.Time
  LatticeSurgery.Seam.Time.Detector

namespace MergeRecords

variable {d : ℕ} (R : MergeRecords d) {κ : Type} [Fintype κ] [DecidableEq κ]

-- SKEL unit=g17.had_ancilla size=S route=copy of `act_zz` with `ancPatch`, `ancEnc_mem`,
--   `mulVec_ancEnc` and `ZL_ancPatch_ancBasis` in place of the `regEnc` lemmas
/-- The smooth merge of the patch of `x` with the ancilla patch acts on encoded states as the
measurement of `Z_x Z_a` with the decoded outcome. -/
theorem act_anc_zz (alg : Selection) (x : κ) (θ : Finset (MergeSlot d) × R.Rec)
    (Ψ : (Option κ → F2) → ℂ) :
    (⟨ancPatch (some x), ancPatch none, ancPatch_ne (Option.some_ne_none x), R.step false alg⟩ :
        PairStep _ (nPatch κ) (d - 1)).lift.ideal θ *ᵥ ancEnc (d - 1) Ψ =
      ancEnc (d - 1) ((LInstr.mzz (some x) none).kraus (alg.label (R.o θ.2)) *ᵥ Ψ) := by
  sorry

-- SKEL unit=g17.had_ancilla size=S route=copy of `act_xx` with `XL_ancPatch_ancBasis` and
--   `mulVec_ancEnc` (the equivalences `Equiv.addRight (Pi.single a 1)`)
/-- The rough merge of the patch of `x` with the ancilla patch acts on encoded states as the
measurement of `X_x X_a` with the decoded outcome. -/
theorem act_anc_xx (alg : Selection) (x : κ) (θ : Finset (MergeSlot d) × R.Rec)
    (Ψ : (Option κ → F2) → ℂ) :
    (⟨ancPatch (some x), ancPatch none, ancPatch_ne (Option.some_ne_none x), R.step true alg⟩ :
        PairStep _ (nPatch κ) (d - 1)).lift.ideal θ *ᵥ ancEnc (d - 1) Ψ =
      ancEnc (d - 1) ((LInstr.mxx (some x) none).kraus (alg.label (R.o θ.2)) *ᵥ Ψ) := by
  sorry

-- SKEL unit=g17.had_ancilla size=S route=copy of `act_x` with `XL_ancPatch_ancBasis none`,
--   `XL_sparePlus_ancBasis` and `mulVec_ancEnc`
/-- The rough merge of the ancilla patch with the spare `|+̄⟩` acts on encoded states as the
measurement of `X_a` with the decoded outcome. -/
theorem act_anc_x (alg : Selection) (θ : Finset (MergeSlot d) × R.Rec)
    (Ψ : (Option κ → F2) → ℂ) :
    (⟨ancPatch none, sparePlus, ancPatch_ne_sparePlus none, R.step true alg⟩ :
        PairStep _ (nPatch κ) (d - 1)).lift.ideal θ *ᵥ ancEnc (d - 1) Ψ =
      ancEnc (d - 1) ((LInstr.mx (none : Option κ)).kraus (alg.label (R.o θ.2)) *ᵥ Ψ) := by
  sorry

end MergeRecords

namespace PrepRecords

variable {d : ℕ} (R : PrepRecords d) {κ : Type} [Fintype κ] [DecidableEq κ]

-- SKEL unit=g17.had_ancilla size=S route=copy of `act_zero` with the reset on `ancPatch none`
--   (spectator `sparePlus`): `onPatch_mul_ancMat_of_ket` with
--   `K = vecMulVec ketZero (Pi.single (R.bit θ.2) 1)` and the scalar `(nX (d - 1))⁻¹`
/-- The reset of the ancilla patch acts on encoded states as a multiple of the reset of the
ancilla to `|0⟩` with the decoded outcome. -/
theorem act_anc_zero (θ : Finset (PrepSlot d) × R.Rec) :
    ∃ c : ℂ, ∀ Ψ : (Option κ → F2) → ℂ,
      (⟨ancPatch none, sparePlus, ancPatch_ne_sparePlus none, R.step false⟩ :
          PairStep _ (nPatch κ) (d - 1)).lift.ideal θ *ᵥ ancEnc (d - 1) Ψ =
        c • ancEnc (d - 1)
          ((LInstr.prep (none : Option κ) PrepState.zero).kraus (R.bit θ.2) *ᵥ Ψ) := by
  sorry

end PrepRecords

namespace PatchSource

variable {m : ℕ} {v : F2 → ℂ} {p β : ℝ}

/-- **The reset of the ancilla from a source**: on the ancilla patch, the readout flips `X^e`,
the projection on the readout word, and the delivered state (as `resetOp`). -/
noncomputable def ancResetOp (S : PatchSource m v p β) (κ : Type) [Fintype κ]
    (F : Finset S.ResetSlot) (r : S.ResetRec) :
    Matrix (SurfReg (nPatch κ) m) (SurfReg (nPatch κ) m) ℂ :=
  onPatch (ancPatch (none : Option κ)) (vecMulVec (S.out (S.srcSlots F) r.2) (Pi.single r.1 1) *
    Pauli.toMatrix (Pauli.ofX (F2.indicator (S.readFlips F))))

/-- The reset of the ancilla from a source is complete. -/
theorem ancResetOp_complete (S : PatchSource m v p β) (κ : Type) [Fintype κ]
    (F : Finset S.ResetSlot) (Ψ : SurfReg (nPatch κ) m → ℂ) :
    ∑ r, vecNormSq (S.ancResetOp κ F r *ᵥ Ψ) = vecNormSq Ψ := by
  refine sum_vecNormSq_onPatch (ancPatch_ne_sparePlus (none : Option κ))
    (fun r : S.ResetRec => vecMulVec (S.out (S.srcSlots F) r.2) (Pi.single r.1 1) *
      Pauli.toMatrix (Pauli.ofX (F2.indicator (S.readFlips F)))) (fun φ => ?_) Ψ
  simp only [Fintype.sum_prod_type, ← Matrix.mulVec_mulVec,
    SurfaceUniversal.vecMulVec_single_mulVec, vecNormSq_smul, ← Finset.mul_sum, S.complete,
    mul_one, SurfaceUniversal.toMatrix_ofX_mulVec_apply]
  exact Fintype.sum_equiv (Equiv.addRight _) _ _ fun _ => rfl

-- SKEL unit=g17.had_ancilla size=M route=copy of `resetOp_law` with `onPatch_mul_ancMat_of_ket`
--   (patch `ancPatch none`) in place of `onPatch_mul_regMat_of_ket`; the Kraus operator is
--   `Qubit.onSite none (vecMulVec s.vec (Pi.single (S.resetBit r) 1))` as `hK` there
/-- **The law of the reset of the ancilla from a source**: unless it fails, a multiple of the
encoded reset of the ancilla to `s.vec` with the decoded outcome. -/
theorem ancResetOp_law (s : PrepState) (S : PatchSource m s.vec p β) (κ : Type) [Fintype κ]
    [DecidableEq κ] (F : Finset S.ResetSlot) (r : S.ResetRec) (h : ¬ S.resetFails (F, r)) :
    ∃ c : ℂ, ∀ Ψ : (Option κ → F2) → ℂ, S.ancResetOp κ F r *ᵥ ancEnc m Ψ =
      c • ancEnc m ((LInstr.prep (none : Option κ) s).kraus (S.resetBit r) *ᵥ Ψ) := by
  sorry

/-- **The gadget of the reset of the ancilla to `s.vec` from a source of `s.vec`.** -/
noncomputable def toAncGadget (s : PrepState) (S : PatchSource m s.vec p β) (κ : Type)
    [Fintype κ] [DecidableEq κ] (hp : 0 ≤ p) (hr : 2 * Real.exp 1 * 6 * Real.sqrt p < 1) :
    Gadget (ancEnc (κ := κ) m) (LInstr.prep (none : Option κ) s).kraus p
      (clusterBound (Fintype.card (SurfaceQubit m)) 6 (m + 1) p + β) where
  Slot := S.ResetSlot
  Rec := S.ResetRec
  bit := S.resetBit
  op := S.ancResetOp κ
  complete := S.ancResetOp_complete κ
  fails := S.resetFails
  witnessed := S.resetFails_witnessed hp hr
  law F r h := S.ancResetOp_law s κ F r h

end PatchSource

namespace CliffLib

variable {d : ℕ} {c : ℝ} {Δ : ℕ} {p : ℝ} {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The gadget of the measurement of `Z_x Z_a`. -/
noncomputable def ancZZ (C : CliffLib d c Δ p) (x : κ) :
    Gadget (ancEnc (κ := κ) (d - 1)) (LInstr.mzz (some x) none).kraus p (uniformBound c Δ p d) :=
  (MergeRecords.patchGadget C.mergeMass_pos C.merge_complete C.hd C.hΔ C.hc C.hp C.hr false C.alg
    (ancPatch (some x)) (ancPatch none) (ancPatch_ne (Option.some_ne_none x))).toGadget
    (ancEnc (d - 1)) _ (ancEnc_mem _)
    fun θ _ => ⟨1, fun Ψ => by rw [one_smul]; exact C.merge.act_anc_zz C.alg x θ Ψ⟩

/-- The gadget of the measurement of `X_x X_a`. -/
noncomputable def ancXX (C : CliffLib d c Δ p) (x : κ) :
    Gadget (ancEnc (κ := κ) (d - 1)) (LInstr.mxx (some x) none).kraus p (uniformBound c Δ p d) :=
  (MergeRecords.patchGadget C.mergeMass_pos C.merge_complete C.hd C.hΔ C.hc C.hp C.hr true C.alg
    (ancPatch (some x)) (ancPatch none) (ancPatch_ne (Option.some_ne_none x))).toGadget
    (ancEnc (d - 1)) _ (ancEnc_mem _)
    fun θ _ => ⟨1, fun Ψ => by rw [one_smul]; exact C.merge.act_anc_xx C.alg x θ Ψ⟩

/-- The gadget of the measurement of `X_a`. -/
noncomputable def ancX (C : CliffLib d c Δ p) :
    Gadget (ancEnc (κ := κ) (d - 1)) (LInstr.mx (none : Option κ)).kraus p
      (uniformBound c Δ p d) :=
  (MergeRecords.patchGadget C.mergeMass_pos C.merge_complete C.hd C.hΔ C.hc C.hp C.hr true C.alg
    (ancPatch (none : Option κ)) sparePlus (ancPatch_ne_sparePlus none)).toGadget
    (ancEnc (d - 1)) _ (ancEnc_mem _)
    fun θ _ => ⟨1, fun Ψ => by rw [one_smul]; exact C.merge.act_anc_x C.alg θ Ψ⟩

/-- The gadget of the reset of the ancilla to `|0⟩`. -/
noncomputable def ancZero (C : CliffLib d c Δ p) :
    Gadget (ancEnc (κ := κ) (d - 1)) (LInstr.prep (none : Option κ) PrepState.zero).kraus p
      (uniformBound c Δ p d) :=
  (PrepRecords.patchGadget C.prepMass_pos C.prep_complete C.hd C.hΔ C.hc C.hp C.hr false
    (ancPatch (none : Option κ)) sparePlus (ancPatch_ne_sparePlus none)).toGadget
    (ancEnc (d - 1)) _ (ancEnc_mem _) fun θ _ => C.prep.act_anc_zero θ

/-- The gadget of the reset of the ancilla to `|Y⟩` from a source `S`. -/
noncomputable def ancY (C : CliffLib d c Δ p) {βS : ℝ}
    (S : PatchSource (d - 1) PrepState.stateY.vec p βS) :
    Gadget (ancEnc (κ := κ) (d - 1)) (LInstr.prep (none : Option κ) PrepState.stateY).kraus p
      (uniformBound c Δ p d + βS) :=
  (S.toAncGadget PrepState.stateY κ C.hp C.hr6).weaken (add_le_add C.readout_le le_rfl)

/-- **The gadgets of the steps of `hadProg x`**, with the source `S` of `|Y⟩`, all of weight
`U + β_S`. -/
noncomputable def hadSteps (C : CliffLib d c Δ p) {βS : ℝ}
    (S : PatchSource (d - 1) PrepState.stateY.vec p βS) (hβS : 0 ≤ βS) (x : κ) :
    ∀ t : Fin (hadProg x).length,
      Gadget (ancEnc (d - 1)) ((hadProg x).get t).instr.kraus p (uniformBound c Δ p d + βS)
  | ⟨0, _⟩ => C.ancY S
  | ⟨1, _⟩ => (C.ancXX x).weaken (le_add_of_nonneg_right hβS)
  | ⟨2, _⟩ => C.ancY S
  | ⟨3, _⟩ => (C.ancZZ x).weaken (le_add_of_nonneg_right hβS)
  | ⟨4, _⟩ => C.ancX.weaken (le_add_of_nonneg_right hβS)
  | ⟨5, _⟩ => C.ancY S
  | ⟨6, _⟩ => (C.ancXX x).weaken (le_add_of_nonneg_right hβS)
  | ⟨7, _⟩ => C.ancZero.weaken (le_add_of_nonneg_right hβS)
  | ⟨n + 8, h⟩ => absurd h (by rw [length_hadProg]; omega)

end CliffLib

end SurfaceComputation
