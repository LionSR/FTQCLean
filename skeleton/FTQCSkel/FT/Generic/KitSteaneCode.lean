/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Generic.KitFT
import FTQCLean.FT.ExRec.HilbertMemoryDecode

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

* `SteaneKit.rdW_dec`: the readout decodes as the \*-decoder does.
* `SteaneKit.isECb_of_blkOpM`, `isGaMB_steaneCode`: the ECRP and ECCP, and the GPP and GCP,
  for the code of a block from those of the Steane code on the data qubits.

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
noncomputable def reindexY (Q : BlockCode Y Lb Rb) (e : Y' ≃ Y) : BlockCode Y' Lb Rb where
  D := Q.D.submatrix id e
  D_isometry := by
    rw [conjTranspose_submatrix, ← Equiv.coe_refl, submatrix_mul_equiv, Q.D_isometry,
      submatrix_one_equiv]
  D_unitary := by
    rw [conjTranspose_submatrix, submatrix_mul_equiv, Q.D_unitary, submatrix_id_id]
  filt := Q.filt
  filt_isHermitian := Q.filt_isHermitian
  filt_mono := Q.filt_mono
  zero := Q.zero
  filt_zero := Q.filt_zero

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

theorem steaneCode_filt (r : ℕ) :
    steaneCode.filt r = sCodeF.filt r ⊗ₖ (1 : Matrix WS WS ℂ) :=
  rfl

/-- **The logical bit read off a readout of a block**: the Hamming decoding of the data
qubits. -/
def rdW (σ : MQ → F2) : F2 :=
  decodeBit fun i => σ (dq i)

-- SKEL unit=g14.ks_code size=M route=both sides are diagonal in the basis of the block:
--   D† (|l⟩⟨l| ⊗ 1) D is the projector on the span of the columns (l, s) of the embedding,
--   each supported on the words y of the data qubits with decodeBit y = l
--   (Stab.embed_apply_eq_zero with DepthOne.sFrame_zbar, sFrame_xbar, sFrame_dec); summing
--   over l both families are resolutions of the identity (D unitary), and a projector below
--   another in two resolutions of the identity is equal to it; entrywise through eqW and
--   envExt (the workspace is untouched)
/-- **The readout of a block decodes as the \*-decoder does**: the projector on the readouts
with Hamming-decoded bit `l` is the logical projector on `|l⟩`, for every syndrome and every
state of the workspace. -/
theorem rdW_dec (l : F2) :
    Matrix.diagonal (fun σ : MQ → F2 => if rdW σ = l then (1 : ℂ) else 0) =
      steaneCode.Dᴴ * (Matrix.diagonal (fun x : F2 => if x = l then (1 : ℂ) else 0) ⊗ₖ
        (1 : Matrix ((κS → F2) × WS) ((κS → F2) × WS) ℂ)) * steaneCode.D := by
  sorry

-- SKEL unit=g14.ks_code size=M route=both codes conjugate by the Steane decoder on the data
--   qubits and the identity on the workspace and the environment; the registers differ by
--   eqM R against eqW and the association of (κS → F2) × WS × R, the logical qubit by eF
--   (sCodeF is sCode with the logical index relabelled); ecrp and eccp transport along these
--   relabellings (submatrix_mul_equiv); the instance of DecidableEq (EME R) in the hypothesis
--   is the classical one of MemEC: rewrite it with Subsingleton.elim before comparing
/-- **The ECRP and ECCP for the code of a block with an environment** from those of the Steane
code on the data qubits with the workspace and the environment in the syndrome register
(`MemEC.blkOpM`), the form of `MemEC.cmFtGad_isECbE`. -/
theorem isECb_of_blkOpM {R : Type} [Fintype R] [DecidableEq R] (e₁ : EME R) (e₀ : R) {t s : ℕ}
    {N : Matrix ((MQ → F2) × R) ((MQ → F2) × R) ℂ}
    (h : (DepthOne.sCode.envExt (EME R) e₁).IsECb t (blkOpM N) s) :
    (steaneCode.envExt R e₀).IsECb t N s := by
  sorry

-- SKEL unit=g14.ks_code size=M route=gDec of steaneCode on the blocks B is gDec of
--   sCodeF.envExt WS reindexed by eqW on every block; BlockCode.isGaMB_envExt for the
--   operator reindexed to B → (Fin 7 → F2) × WS, whose slices are the matrices of the
--   hypothesis and whose support is that of N
/-- **The GPP and GCP for the code of the blocks `B`** from those of the Steane code on the
data qubits for every slice between configurations of the workspaces. -/
theorem isGaMB_steaneCode {B : Type} [Fintype B] [DecidableEq B] {t s : ℕ} {S : Finset B}
    {U : Matrix (B → F2) (B → F2) ℂ} {N : Matrix (B → MQ → F2) (B → MQ → F2) ℂ}
    (hN : Matrix.IsSupportedOn (X := fun _ : B => MQ → F2) N S)
    (h : ∀ w w' : B → WS, sCodeF.IsGaMB t S U
      (Matrix.of fun d d' : B → Fin 7 → F2 =>
        N (fun b => eqW.symm (d b, w b)) (fun b => eqW.symm (d' b, w' b))) s) :
    steaneCode.IsGaMB t S U N s := by
  sorry

end SteaneKit

end HilbertMB
