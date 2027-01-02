/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.Hilbert.Code
import FTQCLean.FT.Generic.Compiled.CompileFrame
import FTQCLean.FT.Threshold.CSSCircuit.SelectRoutedCalcMap
import FTQCLean.FT.Generic.Kit.Decoded

/-!
# Decoded operators of one block in the frames

An operator of the compiled circuit that acts on the physical systems of one block `b` only,
between two frames of the blocks that differ at most on `b`, is in decoded coordinates (Section
14.4.2, with the frames of Section 12.5.2) the operator of the block `b` conjugated by the
frames of `b` and decoded by the code, the identity on the other blocks. This reduces the
decoded operator of an error-correction gadget, whose locations act on its block only, to an
operator of one padded block.

## Main statements

* `HilbertMB.liftM_submatrix_cur`: an operator placed on systems of one block is an operator of
  that block.
* `HilbertMB.SegLevel.regDecF_eq_place1`: the decoded operator of a one-block operator.
* `HilbertMB.SegLevel.ec_of_isECb`: the ECRP and the ECCP of a one-block operator from those of
  its block.
-/

open Finset Matrix
open scoped Kronecker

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

section LiftBlock

variable {B B' W Q : Type} [Fintype B] [DecidableEq B] [Fintype B'] [DecidableEq B']
  [Fintype W] [DecidableEq W] [Fintype Q]

/-- The product of the identity off the block `b` and an operator on `b`, entry by entry. -/
theorem place1_apply_eq {Y : Type} [DecidableEq Y] (b : B) (N : Matrix Y Y ℂ) (c d : B → Y) :
    BlockCode.place1 b N c d = if ∀ c', c' ≠ b → c c' = d c' then N (c b) (d b) else 0 := by
  rw [BlockCode.place1, piKron_apply, ← Finset.mul_prod_erase univ _ (mem_univ b),
    Function.update_self]
  split_ifs with h
  · rw [Finset.prod_eq_one fun c' hc' => by
      rw [Function.update_of_ne (ne_of_mem_erase hc'), h c' (ne_of_mem_erase hc'),
        one_apply_eq], mul_one]
  · obtain ⟨c', hc', hne⟩ := by simpa using h
    rw [Finset.prod_eq_zero (mem_erase.2 ⟨hc', mem_univ c'⟩) (by
      rw [Function.update_of_ne hc', one_apply_ne hne]), mul_zero]

/-- **An operator placed on systems of the block `b`**, the physical systems grouped block by
block, is the operator placed on the systems of `b`, on the block `b`. -/
theorem liftM_submatrix_cur (eb : B' ≃ B × W) (b : B) {g : Q → B'} {g' : Q → W}
    (hg : ∀ q, g q = eb.symm (b, g' q)) (K : Matrix (Q → F2) (Q → F2) ℂ) :
    (DistillTower.liftM g K).submatrix (cur eb F2) (cur eb F2) =
      BlockCode.place1 b (DistillTower.liftM g' K) := by
  have hcomp : ∀ e : B → W → F2, cur eb F2 e ∘ g = e b ∘ g' := fun e => funext fun q => by
    simp [cur_apply, hg]
  have hoff : ∀ c d : B → W → F2, F2.EqOffRange g (cur eb F2 c) (cur eb F2 d) ↔
      (∀ c', c' ≠ b → c c' = d c') ∧ F2.EqOffRange g' (c b) (d b) := fun c d => by
    constructor
    · intro h
      refine ⟨fun c' hc' => funext fun w => ?_, fun w hw => ?_⟩
      · have := h (eb.symm (c', w)) fun q hq => by
          rw [hg, eb.symm.injective.eq_iff, Prod.mk.injEq] at hq
          exact hc' hq.1.symm
        simpa [cur_apply] using this
      · have := h (eb.symm (b, w)) fun q hq => by
          rw [hg, eb.symm.injective.eq_iff, Prod.mk.injEq] at hq
          exact hw q hq.2
        simpa [cur_apply] using this
    · rintro ⟨h1, h2⟩ p hp
      rw [cur_apply, cur_apply]
      by_cases hb : (eb p).1 = b
      · rw [hb]
        exact h2 (eb p).2 fun q hq => hp q (by
          rw [hg, hq, ← hb, Prod.mk.eta, Equiv.symm_apply_apply])
      · rw [h1 _ hb]
  ext c d
  rw [submatrix_apply, place1_apply_eq]
  simp only [DistillTower.liftM, Matrix.of_apply, hcomp, hoff]
  exact ite_and _ _ _ _

/-- An operator placed along the identity is itself. -/
theorem liftM_id_eq (K : Matrix (W → F2) (W → F2) ℂ) :
    DistillTower.liftM (fun w : W => w) K = K := by
  ext σ τ
  have h : F2.EqOffRange (fun w : W => w) σ τ := fun p hp => absurd rfl (hp p)
  simp only [DistillTower.liftM, Matrix.of_apply, h, ↓reduceIte]
  rfl

omit [DecidableEq W] in
/-- **An operator on the systems of the block `b` placed on them** is the operator on the block
`b`, the physical systems grouped block by block. -/
theorem liftM_block_submatrix_cur (eb : B' ≃ B × W) (b : B) (K : Matrix (W → F2) (W → F2) ℂ) :
    (DistillTower.liftM (fun w => eb.symm (b, w)) K).submatrix (cur eb F2) (cur eb F2) =
      BlockCode.place1 b K := by
  classical
  rw [liftM_submatrix_cur eb b (g' := fun w => w) (fun _ => rfl), liftM_id_eq]

end LiftBlock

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

/-- **ECRP and ECCP of a one-block operator from those of its block** (Definitions 10.17 and
10.18 in the decoded coordinates of Section 14.4.2, with the frames of Section 12.5.2): when the
operator of the block `b` in its frames satisfies the ECRP and the ECCP of the code, the decoded
operator satisfies them on the block `b` of the register. -/
theorem ec_of_isECb {f' f : B → Fr} (b : B) (hf : ∀ c, c ≠ b → f' c = f c)
    {T : Matrix (B' → Lb') (B' → Lb') ℂ} {N : Matrix (W → Lb') (W → Lb') ℂ}
    (hT : T.submatrix (cur H.eb Lb') (cur H.eb Lb') = BlockCode.place1 b N) {t s : ℕ}
    (hN : H.code.IsECb t (H.frU (f' b) * N * (H.frU (f b))ᴴ) s) :
    (s ≤ t → ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ BlockCode.place1 b (H.code.filt s)) *
        H.regDecF f' f T = H.regDecF f' f T) ∧
    ∀ r₀, r₀ + s ≤ t → ∃ A : Matrix (B → Rb) (B → Rb) ℂ,
      H.regDecF f' f T * ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ
        BlockCode.place1 b (H.code.filt r₀)) = (1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ A := by
  rw [regDecF_eq_place1 H b hf hT]
  refine ⟨fun hs => ?_, fun r₀ hr => ?_⟩
  · rw [Kit.one_kronecker_place1, submatrix_mul_equiv, BlockCode.place1_mul, hN.ecrp hs]
  · obtain ⟨A, hA⟩ := hN.eccp r₀ hr
    refine ⟨BlockCode.place1 b A, ?_⟩
    rw [Kit.one_kronecker_place1, submatrix_mul_equiv, BlockCode.place1_mul, hA,
      Kit.one_kronecker_place1]

end SegLevel

end HilbertMB
