/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Universal.Distillation.Factory
import FTQCLean.FT.Surface.Universal.HadAncilla
import FTQCLean.FT.Surface.Universal.HadLogic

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

`CliffLib.hadSteps` collects them, the patches that a step does not touch waiting meanwhile, with
the common weight `(1 + n) U + β_S` (`U` the uniform bound, `n` the number of patches, `β_S` the
weight of the source).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
Sections 17.3.2 to 17.3.4.
-/

open Finset Matrix PatchRegister
open ComposableFT (clusterBound)

namespace SurfaceComputation

open LatticeSurgery LatticeSurgery.Seam LatticeSurgery.Seam.Time
  LatticeSurgery.Seam.Time.Detector

namespace MergeRecords

variable {d : ℕ} (R : MergeRecords d) {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The smooth merge of the patch of `x` with the ancilla patch acts on encoded states as the
measurement of `Z_x Z_a` with the decoded outcome. -/
theorem act_anc_zz (alg : Selection) (x : κ) (θ : Finset (MergeSlot d) × R.Rec)
    (Ψ : (Option κ → F2) → ℂ) :
    (⟨ancPatch (some x), ancPatch none, ancPatch_ne (Option.some_ne_none x), R.step false alg⟩ :
        PairStep _ (nPatch κ) (d - 1)).lift.ideal θ *ᵥ ancEnc (d - 1) Ψ =
      ancEnc (d - 1) ((LInstr.mzz (some x) none).kraus (alg.label (R.o θ.2)) *ᵥ Ψ) := by
  change lift (ancPatch (some x)) (ancPatch none)
    (Split.parityProj (d - 1) (alg.label (R.o θ.2))) *ᵥ ancEnc (d - 1) Ψ = _
  rw [SurfaceCNOT.lift_parityProj_mulVec (ancPatch_ne (Option.some_ne_none x)) _
    (ancEnc_mem _ Ψ)]
  simp only [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
  rw [mulVec_ancEnc _ (Equiv.refl _) (ZL_ancPatch_ancBasis (d - 1) none),
    mulVec_ancEnc _ (Equiv.refl _) (ZL_ancPatch_ancBasis (d - 1) (some x)),
    ← map_smul, ← map_add, ← map_smul]
  congr 1
  funext u
  simp only [LInstr.kraus, zProj_mulVec, sum_single_add_single_mul, Pi.smul_apply,
    Pi.add_apply, smul_eq_mul, Equiv.refl_symm, Equiv.refl_apply, ite_mul, one_mul, zero_mul]
  exact half_sgn_mul _ _ _ _

/-- The rough merge of the patch of `x` with the ancilla patch acts on encoded states as the
measurement of `X_x X_a` with the decoded outcome. -/
theorem act_anc_xx (alg : Selection) (x : κ) (θ : Finset (MergeSlot d) × R.Rec)
    (Ψ : (Option κ → F2) → ℂ) :
    (⟨ancPatch (some x), ancPatch none, ancPatch_ne (Option.some_ne_none x), R.step true alg⟩ :
        PairStep _ (nPatch κ) (d - 1)).lift.ideal θ *ᵥ ancEnc (d - 1) Ψ =
      ancEnc (d - 1) ((LInstr.mxx (some x) none).kraus (alg.label (R.o θ.2)) *ᵥ Ψ) := by
  have hI : (R.step true alg).ideal θ =
      Pauli.measProj (Pauli.ofX (SurfaceDual.dualMask (d - 1))) (alg.label (R.o θ.2)) :=
    roughMergeSplitStep_ideal ..
  change lift (ancPatch (some x)) (ancPatch none) ((R.step true alg).ideal θ) *ᵥ
    ancEnc (d - 1) Ψ = _
  rw [hI, SurfaceCNOT.lift_roughProj_mulVec (ancPatch_ne (Option.some_ne_none x)) _
    (ancEnc_mem _ Ψ)]
  simp only [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
  rw [mulVec_ancEnc _ _ (XL_ancPatch_ancBasis (d - 1) none),
    mulVec_ancEnc _ _ (XL_ancPatch_ancBasis (d - 1) (some x)),
    ← map_smul, ← map_add, ← map_smul]
  congr 1
  funext u
  simp only [LInstr.kraus, xProj_mulVec, Pi.smul_apply, Pi.add_apply, smul_eq_mul, one_mul]
  have hneg : ∀ v : Option κ → F2, -v = v := fun v => funext fun k => ZMod.neg_eq_self_mod_two _
  simp only [Equiv.addRight_symm, Equiv.coe_addRight, hneg, one_div, add_assoc]
  rfl

/-- The rough merge of the ancilla patch with the spare `|+̄⟩` acts on encoded states as the
measurement of `X_a` with the decoded outcome. -/
theorem act_anc_x (alg : Selection) (θ : Finset (MergeSlot d) × R.Rec)
    (Ψ : (Option κ → F2) → ℂ) :
    (⟨ancPatch none, sparePlus, ancPatch_ne_sparePlus none, R.step true alg⟩ :
        PairStep _ (nPatch κ) (d - 1)).lift.ideal θ *ᵥ ancEnc (d - 1) Ψ =
      ancEnc (d - 1) ((LInstr.mx (none : Option κ)).kraus (alg.label (R.o θ.2)) *ᵥ Ψ) := by
  have hI : (R.step true alg).ideal θ =
      Pauli.measProj (Pauli.ofX (SurfaceDual.dualMask (d - 1))) (alg.label (R.o θ.2)) :=
    roughMergeSplitStep_ideal ..
  change lift (ancPatch none) sparePlus ((R.step true alg).ideal θ) *ᵥ ancEnc (d - 1) Ψ = _
  rw [hI, SurfaceCNOT.lift_roughProj_mulVec (ancPatch_ne_sparePlus none) _ (ancEnc_mem _ Ψ)]
  simp only [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
  rw [mulVec_ancEnc _ _ (XL_sparePlus_ancBasis (d - 1)),
    mulVec_ancEnc _ _ (XL_ancPatch_ancBasis (d - 1) none),
    ← map_smul, ← map_add, ← map_smul]
  congr 1
  funext u
  simp only [LInstr.kraus, xProj_mulVec, Pi.smul_apply, Pi.add_apply, smul_eq_mul, one_mul]
  have hneg : ∀ v : Option κ → F2, -v = v := fun v => funext fun k => ZMod.neg_eq_self_mod_two _
  simp only [Equiv.addRight_symm, Equiv.coe_addRight, Equiv.refl_symm, Equiv.refl_apply, hneg,
    one_div]
  rfl

end MergeRecords

/-- The reset of the qubit `i` to `φ` after the outcome `b` is the one-qubit matrix `|φ⟩⟨b|` on
the qubit `i`. -/
theorem resetOp_eq_onSite {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι) (φ : F2 → ℂ)
    (b : F2) : resetOp i φ b = Qubit.onSite i (vecMulVec φ (Pi.single b 1)) := by
  ext u w
  rw [Qubit.onSite_apply]
  simp only [resetOp, vecMulVec_apply, Pi.single_apply, mul_ite, mul_one, mul_zero]
  by_cases h1 : w i = b <;> by_cases h2 : ∀ k, k ≠ i → u k = w k <;> simp [h1, h2]

namespace PrepRecords

variable {d : ℕ} (R : PrepRecords d) {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The reset of the ancilla patch acts on encoded states as a multiple of the reset of the
ancilla to `|0⟩` with the decoded outcome. -/
theorem act_anc_zero (θ : Finset (PrepSlot d) × R.Rec) :
    ∃ c : ℂ, ∀ Ψ : (Option κ → F2) → ℂ,
      (⟨ancPatch none, sparePlus, ancPatch_ne_sparePlus none, R.step false⟩ :
          PairStep _ (nPatch κ) (d - 1)).lift.ideal θ *ᵥ ancEnc (d - 1) Ψ =
        c • ancEnc (d - 1)
          ((LInstr.prep (none : Option κ) PrepState.zero).kraus (R.bit θ.2) *ᵥ Ψ) := by
  refine ⟨(SurfaceUniversal.nX (d - 1))⁻¹, fun Ψ => ?_⟩
  have hI : (⟨ancPatch none, sparePlus, ancPatch_ne_sparePlus none, R.step false⟩ :
      PairStep _ (nPatch κ) (d - 1)).lift.ideal θ = onPatch (ancPatch none)
        (vecMulVec ((surfaceLogicalBlock (d - 1)).ket 0)
          (Pi.single (R.bit θ.2 • surfaceXLog (d - 1)) 1)) := by
    rw [onPatch_left (ancPatch_ne_sparePlus none)]
    rfl
  have hB (y : F2) : vecMulVec ((surfaceLogicalBlock (d - 1)).ket 0)
      (Pi.single (R.bit θ.2 • surfaceXLog (d - 1)) 1) *ᵥ (surfaceLogicalBlock (d - 1)).ket y =
      (SurfaceUniversal.nX (d - 1))⁻¹ • ∑ b,
        vecMulVec GateTeleportation.ketZero (Pi.single (R.bit θ.2) 1) b y •
          (surfaceLogicalBlock (d - 1)).ket b := by
    rw [SurfaceUniversal.vecMulVec_single_mulVec, SurfaceUniversal.ket_apply_smul]
    by_cases hy : y = R.bit θ.2 <;>
      simp [hy, vecMulVec_apply, GateTeleportation.ketZero, Pi.single_apply]
  simp only [hI, ancEnc, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
    onPatch_mul_ancMat_of_ket _ _ _ _ _ hB, Matrix.smul_mulVec, LInstr.kraus, PrepState.vec,
    resetOp_eq_onSite]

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
  refine sum_vecNormSq_onPatch (ancPatch (none : Option κ))
    (fun r : S.ResetRec => vecMulVec (S.out (S.srcSlots F) r.2) (Pi.single r.1 1) *
      Pauli.toMatrix (Pauli.ofX (F2.indicator (S.readFlips F)))) (fun φ => ?_) Ψ
  simp only [Fintype.sum_prod_type, ← Matrix.mulVec_mulVec,
    SurfaceUniversal.vecMulVec_single_mulVec, vecNormSq_smul, ← Finset.mul_sum, S.complete,
    mul_one, Pauli.toMatrix_ofX_mulVec_apply]
  exact Fintype.sum_equiv (Equiv.addRight _) _ _ fun _ => rfl

open SurfaceUniversal in
/-- **The one-patch operator of the reset from a source on the encoded basis.** Unless the
reset fails, the readout flips, the projection on the readout word and the delivered state send
every encoded basis state `|ā⟩` of the patch to `c ⟨b₀|a⟩ v̄`, with `b₀` the decoded outcome. -/
theorem exists_mulVec_ket_of_not_resetFails (S : PatchSource m v p β) (F : Finset S.ResetSlot)
    (r : S.ResetRec) (h : ¬ S.resetFails (F, r)) :
    ∃ c : ℂ, ∀ a, (vecMulVec (S.out (S.srcSlots F) r.2) (Pi.single r.1 1) *
      Pauli.toMatrix (Pauli.ofX (F2.indicator (S.readFlips F)))) *ᵥ
        (surfaceLogicalBlock m).ket a =
      c • ∑ b, vecMulVec v (Pi.single (S.resetBit r) 1) b a • (surfaceLogicalBlock m).ket b := by
  obtain ⟨hgood, hsrc⟩ := not_or.mp h
  obtain ⟨κ₀, hκ⟩ := S.law _ _ hsrc
  have hb : S.resetBit r = readOutcome (readProblem m).minWeightDecoder r.1 := rfl
  by_cases hs : hgpHZ (openRepCheck m) (openRepCheck m) *ᵥ
      (r.1 + F2.indicator (S.readFlips F)) = 0
  · refine ⟨κ₀ * (nX m)⁻¹, fun a => ?_⟩
    rw [← Matrix.mulVec_mulVec, vecMulVec_single_mulVec, Pauli.toMatrix_ofX_mulVec_apply,
      read_apply (readProblem_minWeight_consistent m)
        ((surfaceLogicalBlock m).ket_mem_codeSpace a) r.1 _ (not_not.mp hgood) hs,
      ← hb, ket_apply_smul, hκ]
    by_cases ha : a = S.resetBit r
    · simp only [ha, ite_true, patchState, vecMulVec_apply, Pi.single_eq_same, mul_one,
        Finset.smul_sum, smul_smul]
      exact sum_congr rfl fun _ _ => by ring_nf
    · simp [ha, vecMulVec_apply]
  · refine ⟨0, fun a => ?_⟩
    rw [← Matrix.mulVec_mulVec, vecMulVec_single_mulVec, Pauli.toMatrix_ofX_mulVec_apply,
      CSSCode.apply_eq_zero_of_mem_codeSpace _ ((surfaceLogicalBlock m).ket_mem_codeSpace a)
        fun hd => hs ((mem_surfaceCode_C_Z_dual_iff _).1 hd), zero_smul, zero_smul]

/-- **The law of the reset of the ancilla from a source**: unless it fails, a multiple of the
encoded reset of the ancilla to `s.vec` with the decoded outcome. -/
theorem ancResetOp_law (s : PrepState) (S : PatchSource m s.vec p β) (κ : Type) [Fintype κ]
    [DecidableEq κ] (F : Finset S.ResetSlot) (r : S.ResetRec) (h : ¬ S.resetFails (F, r)) :
    ∃ c : ℂ, ∀ Ψ : (Option κ → F2) → ℂ, S.ancResetOp κ F r *ᵥ ancEnc m Ψ =
      c • ancEnc m ((LInstr.prep (none : Option κ) s).kraus (S.resetBit r) *ᵥ Ψ) := by
  obtain ⟨c, hB⟩ := S.exists_mulVec_ket_of_not_resetFails F r h
  refine ⟨c, fun Ψ => ?_⟩
  simp only [ancResetOp, ancEnc, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
  rw [onPatch_mul_ancMat_of_ket m none _ _ _ hB, Matrix.smul_mulVec, LInstr.kraus,
    resetOp_eq_onSite]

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

/-- A gadget of weight at most `U + β_S` while the patches outside `T` wait. -/
noncomputable def ancStep (C : CliffLib d c Δ p) {β βS : ℝ}
    {K : F2 → Matrix (Option κ → F2) (Option κ → F2) ℂ} (g : Gadget (ancEnc (κ := κ) (d - 1)) K p β)
    (hβ : β ≤ uniformBound c Δ p d + βS) (T : Finset (Fin (nPatch κ))) :
    Gadget (ancEnc (κ := κ) (d - 1)) K p ((1 + nPatch κ) * uniformBound c Δ p d + βS) :=
  (C.idle (ancEnc_mem _) g Tᶜ).weaken (by linarith)

/-- **The gadgets of the steps of `hadProg x`**, with the source `S` of `|Y⟩`, while all patches
that a step does not touch wait; for a step whose guard fails, all patches wait. All have weight
`(1 + n) U + β_S` on the `n` patches of the register. -/
noncomputable def hadSteps (C : CliffLib d c Δ p) {βS : ℝ}
    (S : PatchSource (d - 1) PrepState.stateY.vec p βS) (hβS : 0 ≤ βS) (x : κ) :
    ∀ y : Fin (hadProg x).length × Bool, Gadget (ancEnc (d - 1)) (stepInstr (hadProg x) y).kraus p
      ((1 + nPatch κ) * uniformBound c Δ p d + βS)
  | (⟨0, _⟩, true) => C.ancStep (C.ancY S) le_rfl {ancPatch none}
  | (⟨1, _⟩, true) =>
    C.ancStep (C.ancXX x) (le_add_of_nonneg_right hβS) {ancPatch (some x), ancPatch none}
  | (⟨2, _⟩, true) => C.ancStep (C.ancY S) le_rfl {ancPatch none}
  | (⟨3, _⟩, true) =>
    C.ancStep (C.ancZZ x) (le_add_of_nonneg_right hβS) {ancPatch (some x), ancPatch none}
  | (⟨4, _⟩, true) =>
    C.ancStep C.ancX (le_add_of_nonneg_right hβS) {ancPatch none, sparePlus}
  | (⟨5, _⟩, true) => C.ancStep (C.ancY S) le_rfl {ancPatch none}
  | (⟨6, _⟩, true) =>
    C.ancStep (C.ancXX x) (le_add_of_nonneg_right hβS) {ancPatch (some x), ancPatch none}
  | (⟨7, _⟩, true) => C.ancStep C.ancZero (le_add_of_nonneg_right hβS) {ancPatch none}
  | (⟨n + 8, h⟩, true) => absurd h (by rw [length_hadProg]; omega)
  | (_, false) =>
    C.ancStep (Gadget.trivial (by simp [stepInstr, LInstr.kraus]) C.uniformBound_nonneg)
      (le_add_of_nonneg_right hβS) ∅

end CliffLib

end SurfaceComputation
