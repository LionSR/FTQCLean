/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.KitFT
import FTQCLean.FT.ExRec.HilbertMemoryDecode
import FTQCLean.FT.ExRec.StabBlockCode

/-!
# The Steane code of a block with its workspace

A block of the Steane kit has the `49` qubits of `MemEC.MQ`: seven data qubits and the workspace
of its EC gadgets and verified preparations. Its code is the Steane code on the data qubits,
the workspace carried in the syndrome register; its filters do not constrain the workspace.

## Main definitions

* `BlockCode.reindexY`: a block code read through a relabelling of its physical register.
* `SteaneKit.WS`, `eqW`: the configurations of the workspace, and a block as its data qubits
  and its workspace.
* `SteaneKit.steaneCode`: **the code of a block**.
* `SteaneKit.rdW`: the logical bit read off a readout of the block (Hamming decoding of the
  data qubits).

## Main statements

* `SteaneKit.rdW_dec`, `SteaneKit.rdW_of_ne_zero`: the readout decodes as the \*-decoder does.
* `SteaneKit.isECb_of_blkOpM`, `isGaMB_steaneCode`: the ECRP and ECCP, and the GPP and GCP,
  for the code of a block from those of the Steane code on the data qubits.
* `BlockCode.isGaMB_reindexY`, `BlockCode.IsECb.of_relabel`: the gadget properties transported
  along relabellings of the registers.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 10.7, Section 12.3, Section 14.4.2.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip

namespace BlockCode

variable {Y Y' Lb Rb : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
  [Fintype Lb] [DecidableEq Lb] [Fintype Rb] [DecidableEq Rb]

/-- **A block code read through a relabelling of its physical register.** -/
noncomputable def reindexY (Q : BlockCode Y Lb Rb) (e : Y' ≃ Y) : BlockCode Y' Lb Rb :=
  Q.relabel e (Equiv.refl _) (Equiv.refl _)

/-- The relabelling of the register of the blocks `B` by a relabelling of the register of one
block. -/
abbrev blkRel (B : Type) (e : Y' ≃ Y) : (B → Y') ≃ (B → Y) :=
  Equiv.piCongrRight fun _ => e

/-- The \*-decoder of the blocks `B` of a relabelled code is that of the code read through the
relabelling of every block. -/
theorem reindexY_gDec (Q : BlockCode Y Lb Rb) (e : Y' ≃ Y) (B : Type) [Fintype B] :
    (Q.reindexY e).gDec B = (Q.gDec B).submatrix id (blkRel B e) :=
  rfl

/-- **The decoded operator of a relabelled code** on the blocks `B` is the decoded operator of
the code for the relabelled operator. -/
theorem reindexY_gDec_conj (Q : BlockCode Y Lb Rb) (e : Y' ≃ Y) {B : Type} [Fintype B]
    [DecidableEq B] (M : Matrix (B → Y') (B → Y') ℂ) :
    (Q.reindexY e).gDec B * M * ((Q.reindexY e).gDec B)ᴴ =
      Q.gDec B * M.submatrix (blkRel B e).symm (blkRel B e).symm * (Q.gDec B)ᴴ := by
  have hM : M = (M.submatrix (blkRel B e).symm (blkRel B e).symm).submatrix (blkRel B e)
      (blkRel B e) := by
    simp [submatrix_submatrix]
  conv_lhs => rw [hM]
  rw [reindexY_gDec, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv,
    submatrix_id_id]

omit [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y'] in
/-- An operator supported on the blocks `S` stays supported on `S` when the register of every
block is relabelled. -/
theorem isSupportedOn_submatrix_blkRel {B : Type} {S : Finset B} {M : Matrix (B → Y') (B → Y') ℂ}
    (hM : Matrix.IsSupportedOn (X := fun _ : B => Y') M S) (e : Y' ≃ Y) :
    Matrix.IsSupportedOn (X := fun _ : B => Y)
      (M.submatrix (blkRel B e).symm (blkRel B e).symm) S :=
  ⟨fun _ _ ⟨v, hv, hne⟩ => hM.1 _ _ ⟨v, hv, fun h => hne (e.symm.injective h)⟩,
    fun _ _ _ _ h1 h2 h3 h4 => hM.2 _ _ _ _ (fun v hv => congrArg e.symm (h1 v hv))
      (fun v hv => congrArg e.symm (h2 v hv)) (fun v hv => congrArg e.symm (h3 v hv))
      (fun v hv => congrArg e.symm (h4 v hv))⟩

/-- **The multi-block GPP and GCP of a relabelled code** from those of the code for the
relabelled operator. -/
theorem isGaMB_reindexY (Q : BlockCode Y Lb Rb) (e : Y' ≃ Y) {B : Type} [Fintype B]
    [DecidableEq B] {t s : ℕ} {S : Finset B} {U : Matrix (B → Lb) (B → Lb) ℂ}
    {M : Matrix (B → Y') (B → Y') ℂ} (hM : Matrix.IsSupportedOn (X := fun _ : B => Y') M S)
    (h : Q.IsGaMB t S U (M.submatrix (blkRel B e).symm (blkRel B e).symm) s) :
    (Q.reindexY e).IsGaMB t S U M s := by
  refine ⟨hM, fun r hr => ?_, fun r hr => ?_⟩
  · rw [reindexY_gDec_conj]
    exact h.gpp r hr
  · rw [reindexY_gDec_conj]
    exact h.gcp r hr

/-- **The ECRP and ECCP transported along relabellings** of the physical, logical and syndrome
registers: when the \*-decoder of `Q` is that of `Q₂` read through the relabellings and the
filters correspond, an operator has the ECRP and ECCP for `Q` as soon as its relabelling has them
for `Q₂`. -/
theorem IsECb.of_relabel {Y₂ Lb₂ Rb₂ : Type} [Fintype Y₂] [DecidableEq Y₂] [Fintype Lb₂]
    [DecidableEq Lb₂] [Fintype Rb₂] [DecidableEq Rb₂] {Q : BlockCode Y Lb Rb}
    {Q₂ : BlockCode Y₂ Lb₂ Rb₂} (f : Y ≃ Y₂) (gL : Lb ≃ Lb₂) (gR : Rb ≃ Rb₂)
    (hD : Q.D = Q₂.D.submatrix (Equiv.prodCongr gL gR) f)
    (hF : ∀ r, Q.filt r = (Q₂.filt r).submatrix gR gR) {t s : ℕ} {N : Matrix Y Y ℂ}
    (h : Q₂.IsECb t (N.submatrix f.symm f.symm) s) : Q.IsECb t N s := by
  set g := Equiv.prodCongr gL gR
  have hC : Q.D * N * Q.Dᴴ = (Q₂.D * N.submatrix f.symm f.symm * Q₂.Dᴴ).submatrix g g := by
    have hN : N = (N.submatrix f.symm f.symm).submatrix f f := by simp [submatrix_submatrix]
    conv_lhs => rw [hN]
    rw [hD, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv]
  have hP : ∀ r, (1 : Matrix Lb Lb ℂ) ⊗ₖ Q.filt r =
      ((1 : Matrix Lb₂ Lb₂ ℂ) ⊗ₖ Q₂.filt r).submatrix g g := by
    intro r
    ext ⟨x, ρ⟩ ⟨x', ρ'⟩
    simp [hF, Matrix.one_apply, gL.injective.eq_iff, g]
  refine ⟨fun hs => ?_, fun r hr => ?_⟩
  · rw [hC, hP, submatrix_mul_equiv, h.ecrp hs]
  · obtain ⟨A, hA⟩ := h.eccp r hr
    refine ⟨A.submatrix gR gR, ?_⟩
    rw [hC, hP, submatrix_mul_equiv, hA]
    ext ⟨x, ρ⟩ ⟨x', ρ'⟩
    simp [Matrix.one_apply, gL.injective.eq_iff, g]

end BlockCode

namespace SteaneKit

open MemEC MemTower BlockCode EnvSlice PauliFrame.TInjection

/-- **The configurations of the workspace of a block**: the two ancilla blocks and the four
verification copies. -/
abbrev WS : Type := (Fin 7 → F2) × (Fin 7 → F2) × (Fin 2 × Fin 2 × Fin 7 → F2)

noncomputable instance : DecidableEq WS := Classical.decEq _

/-- **A block as its data qubits and its workspace** (`MemEC.eqM`). -/
def eqW : (MQ → F2) ≃ (Fin 7 → F2) × WS :=
  ((Equiv.prodPUnit (MQ → F2)).symm.trans (eqM PUnit).symm).trans
    (Equiv.prodCongr (Equiv.refl _) (Equiv.prodPUnit WS))

/-- **The code of a block of the Steane kit**: the Steane code on the data qubits with the
\*-decoder of `MemTower.sCodeF`, the workspace in the syndrome register. -/
noncomputable def steaneCode : BlockCode (MQ → F2) F2 ((κS → F2) × WS) :=
  (sCodeF.envExt WS 0).reindexY eqW

/-- **The code of a block of the Steane kit is the block code of a stabilizer code** for the frame
`DepthOne.sFrame` of the Steane code, with the workspace in the syndrome register. -/
theorem steaneCode_eq :
    steaneCode = (((Stab.blockCode DepthOne.sFrame DepthOne.sZero).relabel (Equiv.refl _) eF
      (Equiv.refl _)).envExt WS 0).reindexY eqW :=
  rfl

theorem steaneCode_filt (r : ℕ) :
    steaneCode.filt r = sCodeF.filt r ⊗ₖ (1 : Matrix WS WS ℂ) :=
  rfl

/-- **The logical bit read off a readout of a block**: the Hamming decoding of the data
qubits. -/
def rdW (σ : MQ → F2) : F2 :=
  decodeBit fun i => σ (dq i)

/-- The logical bit read off a readout is the Hamming decoding of the data qubits of `eqW`. -/
theorem rdW_eq (σ : MQ → F2) : rdW σ = decodeBit (eqW σ).1 :=
  rfl

/-- **The readout of a block decodes as the \*-decoder does**: the projector on the readouts
with Hamming-decoded bit `l` is the logical projector on `|l⟩`, for every syndrome and every
state of the workspace. -/
theorem rdW_dec (l : F2) :
    Matrix.diagonal (fun σ : MQ → F2 => if rdW σ = l then (1 : ℂ) else 0) =
      steaneCode.Dᴴ * (Matrix.diagonal (fun x : F2 => if x = l then (1 : ℂ) else 0) ⊗ₖ
        (1 : Matrix ((κS → F2) × WS) ((κS → F2) × WS) ℂ)) * steaneCode.D := by
  have hD : ∀ (x : F2) (ρ : κS → F2) (w : WS) (σ : MQ → F2), steaneCode.D (x, (ρ, w)) σ =
      star (DepthOne.sFrame.embed DepthOne.sZero (eqW σ).1 (eF x, ρ)) *
        (1 : Matrix WS WS ℂ) w (eqW σ).2 :=
    fun _ _ _ _ => rfl
  rw [← diagonal_one, diagonal_kronecker_diagonal]
  ext σ σ'
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single l (fun x _ hx => ?_) (by simp),
    Fintype.sum_prod_type, Finset.sum_comm,
    Finset.sum_eq_single (eqW σ).2 (fun w _ hw => ?_) (by simp)]
  · simp only [mul_diagonal, conjTranspose_apply, hD, star_star, one_apply_eq, mul_one,
      ↓reduceIte, ← mul_assoc]
    rw [← Finset.sum_mul, Stab.sum_embed_mul_star DepthOne.sFrame_zbar DepthOne.sFrame_xbar
      DepthOne.sFrame_dec, show (eF l) 0 = l from rfl]
    by_cases hσ : σ = σ'
    · subst hσ
      by_cases hb : decodeBit (eqW σ).1 = l <;> simp [rdW_eq, hb]
    · rw [diagonal_apply_ne _ hσ]
      by_cases h1 : (eqW σ).1 = (eqW σ').1
      · by_cases h2 : (eqW σ).2 = (eqW σ').2
        · exact absurd (eqW.injective (Prod.ext h1 h2)) hσ
        · simp [h2]
      · simp [h1]
  · simp [mul_diagonal, hD, Matrix.one_apply, hw]
  · simp [mul_diagonal, hx]

/-- **A readout on which the \*-decoder has a nonzero amplitude for the logical bit `l` is read as
`l`**. -/
theorem rdW_of_ne_zero (l : F2) (s : (κS → F2) × WS) (σ : MQ → F2)
    (h : steaneCode.D (l, s) σ ≠ 0) : rdW σ = l := by
  have h1 := congrArg (steaneCode.D * ·) (rdW_dec l)
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, steaneCode.D_unitary, Matrix.one_mul] at h1
  have h2 := congrFun (congrFun h1 (l, s)) σ
  rw [← diagonal_one, diagonal_kronecker_diagonal, mul_diagonal, diagonal_mul, ite_eq_left rfl,
    one_mul, one_mul] at h2
  by_contra hne
  rw [ite_eq_right hne, mul_zero] at h2
  exact h h2.symm

/-- The register of a block with an environment `R` (`MemEC.eqM`) as the data qubits and the
workspace of `eqW`, and the environment. -/
theorem eqM_symm_apply {R : Type} (σ : MQ → F2) (u : R) :
    (eqM R).symm (σ, u) = ((eqW σ).1, ((eqW σ).2, u)) :=
  rfl

/-- **The ECRP and ECCP for the code of a block with an environment** from those of the Steane
code on the data qubits with the workspace and the environment in the syndrome register
(`MemEC.blkOpM`), the form of `MemEC.cmFtGad_isECbE`. -/
theorem isECb_of_blkOpM {R : Type} [Fintype R] [DecidableEq R] (e₁ : EME R) (e₀ : R) {t s : ℕ}
    {N : Matrix ((MQ → F2) × R) ((MQ → F2) × R) ℂ}
    (h : (DepthOne.sCode.envExt (EME R) e₁).IsECb t (blkOpM N) s) :
    (steaneCode.envExt R e₀).IsECb t N s := by
  refine IsECb.of_relabel (eqM R).symm eF (Equiv.prodAssoc _ _ _) ?_ (fun r => ?_) h
  · ext ⟨l, ⟨ρ, w⟩, u⟩ ⟨σ, u'⟩
    simp only [envExt, steaneCode, reindexY, relabel, sCodeF, submatrix_apply, kroneckerMap_apply,
      Equiv.prodCongr_apply, Prod.map, Equiv.prodAssoc_symm_apply, Equiv.prodAssoc_apply,
      Equiv.refl_apply, id, eqM_symm_apply]
    by_cases hw : w = (eqW σ).2 <;> by_cases hu : u = u' <;> simp [Matrix.one_apply, hw, hu]
  · ext ⟨⟨ρ, w⟩, u⟩ ⟨⟨ρ', w'⟩, u'⟩
    simp only [envExt, steaneCode, reindexY, relabel, sCodeF, submatrix_apply, kroneckerMap_apply,
      Equiv.prodCongr_apply, Equiv.prodAssoc_apply]
    by_cases hw : w = w' <;> by_cases hu : u = u' <;> simp [Matrix.one_apply, hw, hu]

/-- **The GPP and GCP for the code of the blocks `B`** from those of the Steane code on the
data qubits for every slice between configurations of the workspaces. -/
theorem isGaMB_steaneCode {B : Type} [Fintype B] [DecidableEq B] {t s : ℕ} {S : Finset B}
    {U : Matrix (B → F2) (B → F2) ℂ} {N : Matrix (B → MQ → F2) (B → MQ → F2) ℂ}
    (hN : Matrix.IsSupportedOn (X := fun _ : B => MQ → F2) N S)
    (h : ∀ w w' : B → WS, sCodeF.IsGaMB t S U
      (Matrix.of fun d d' : B → Fin 7 → F2 =>
        N (fun b => eqW.symm (d b, w b)) (fun b => eqW.symm (d' b, w' b))) s) :
    steaneCode.IsGaMB t S U N s := by
  refine isGaMB_reindexY _ eqW hN
    (isGaMB_envExt sCodeF 0 (isSupportedOn_submatrix_blkRel hN eqW) fun w w' => ?_)
  exact h w w'

end SteaneKit

end HilbertMB
