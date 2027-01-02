/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.Hilbert.Code
import FTQCLean.FT.Generic.Compiled.CompileFrame

/-!
# Decoded operators of one block in the frames

An operator of the compiled circuit that acts on the physical systems of one block `b` only,
between two frames of the blocks that differ at most on `b`, is in decoded coordinates (Section
14.4.2, with the frames of Section 12.5.2) the operator of the block `b` conjugated by the
frames of `b` and decoded by the code, the identity on the other blocks. This reduces the
decoded operator of an error-correction gadget, whose locations act on its block only, to an
operator of one padded block.

## Main statements

* `HilbertMB.SegLevel.regDecF_eq_place1`: the decoded operator of a one-block operator.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip Compile

/-- **Conjugating an operator of one block by two products of unitaries that agree off that
block** conjugates it on the block only. -/
theorem piKron_mul_place1_mul_conjTranspose {B Y : Type} [Fintype B] [DecidableEq B]
    [Fintype Y] [DecidableEq Y] {U U' : B → Matrix Y Y ℂ} (b : B)
    (hU : ∀ c, U c * (U c)ᴴ = 1) (hUU : ∀ c, c ≠ b → U' c = U c) (N : Matrix Y Y ℂ) :
    piKron U' * BlockCode.place1 b N * (piKron U)ᴴ =
      BlockCode.place1 b (U' b * N * (U b)ᴴ) := by
  rw [BlockCode.place1, piKron_mul, piKron_conjTranspose, piKron_mul, BlockCode.place1]
  congr 1
  funext c
  by_cases hc : c = b
  · subst hc
    simp
  · simp [hc, hUU c hc, hU]

namespace SegLevel

variable {Out : Type} [DecidableEq Out]
  {n : ℕ} {B Lb M : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb]
  {Lk : Type} [Fintype Lk] [DecidableEq Lk]
  {n' : ℕ} {B' Lb' M' : Type} [Fintype B'] [DecidableEq B'] [Fintype Lb'] [DecidableEq Lb']
  {C : CMCircuit n (B → Lb) M Out} {Λ : Layout n B Lk}
  {C' : CMCircuit n' (B' → Lb') M' Out} {blk' : Fin (n' + 2) → Finset B'}
  {W Le Lg Rb : Type} [Fintype W] [DecidableEq W] [Fintype Le] [DecidableEq Le] [Fintype Lg]
  [DecidableEq Lg] [Fintype Rb] [DecidableEq Rb] {Fr : Type} [Fintype Fr] [DecidableEq Fr]
  [Inhabited Fr] (H : SegLevel C Λ C' blk' W Le Lg Rb Fr)

/-- The frame operator, the physical systems grouped block by block, is the product of the
frame unitaries of the blocks. -/
theorem frameOp_submatrix_cur (f : B → Fr) :
    (H.frameOp f).submatrix (cur H.eb Lb') (cur H.eb Lb') = piKron fun b => H.frU (f b) := by
  rw [frameOp, blkOp, submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id]

/-- **The decoded operator of an operator of one block** (Section 14.4.2 with the frames of
Section 12.5.2): an operator `T` of the physical systems acting as `N` on the systems of the block
`b` and as the identity on the others, between frames `f` before it and `f'` after it that agree
off `b`, is in decoded coordinates the decoded operator of `frU (f' b) * N * frU (f b)ᴴ` on the
block `b`. -/
theorem regDecF_eq_place1 {f' f : B → Fr} (b : B) (hf : ∀ c, c ≠ b → f' c = f c)
    {T : Matrix (B' → Lb') (B' → Lb') ℂ} {N : Matrix (W → Lb') (W → Lb') ℂ}
    (hT : T.submatrix (cur H.eb Lb') (cur H.eb Lb') = BlockCode.place1 b N) :
    H.regDecF f' f T = (BlockCode.place1 b
      (H.code.D * (H.frU (f' b) * N * (H.frU (f b))ᴴ) * H.code.Dᴴ)).submatrix
        (BlockCode.pairEquiv B Lb Rb).symm (BlockCode.pairEquiv B Lb Rb).symm := by
  have hX : (H.frameOp f' * T * (H.frameOp f)ᴴ).submatrix (cur H.eb Lb') (cur H.eb Lb') =
      BlockCode.place1 b (H.frU (f' b) * N * (H.frU (f b))ᴴ) := by
    rw [← submatrix_mul_equiv _ _ _ (cur H.eb Lb') _,
      ← submatrix_mul_equiv _ _ _ (cur H.eb Lb') _, frameOp_submatrix_cur, hT,
      ← conjTranspose_submatrix, frameOp_submatrix_cur]
    exact piKron_mul_place1_mul_conjTranspose b
      (fun c => mem_unitaryGroup_iff.1 (H.frU_mem _)) (fun c hc => by rw [hf c hc]) N
  have hassoc : gd H.code H.eb * H.frameOp f' * T * ((H.frameOp f)ᴴ * (gd H.code H.eb)ᴴ) =
      gd H.code H.eb * (H.frameOp f' * T * (H.frameOp f)ᴴ) * (gd H.code H.eb)ᴴ := by
    simp only [Matrix.mul_assoc]
  rw [regDecF, gdF, gdF, conjTranspose_mul, hassoc, gd_mul_mul_conjTranspose, hX,
    BlockCode.gDec_conj, BlockCode.piKron_place1_conj fun _ => H.code.D_unitary]

end SegLevel

end HilbertMB
