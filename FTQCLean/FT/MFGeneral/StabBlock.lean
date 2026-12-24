/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MFGeneral.StabJoint
import FTQCLean.FT.GeneralCode.BlockBridge
/-!
# Several blocks of a stabilizer code (Section 3.4)

Gottesman, Section 3.4 and Definition 10.8. For a stabilizer code with the logical qubits `lam` in
each block and a frame `F`, the states of the blocks `b : B` with the syndromes `σ b` and the
logical basis states `x (b, ·)` are the columns of the matrix `encP σ`. This file states how Pauli
operators act on them.

## Main definitions and statements

* `encP`: the encoded states with syndromes `σ`; `errC σ`: the Pauli operator of the table.
* `lop`: the logical Pauli operators of the blocks.
* `toMatrix_errC`: `errC σ` maps the code states to the states with syndromes `σ`.
* `exists_mul_encP_zero`: an error on at most `t` qubits acts on the code states as the operator
  of the table for its syndrome.
* `gen_mul_encP`, `lop_mul_encP_zero`: the generators and the logical operators.
* `sum_encP_mul_conjTranspose`: the encoded states span the space.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 3.4, Definition 10.8.
-/

open Finset Matrix

namespace HilbertMB

namespace StabKit

open Pauli HilbertStrip SteaneCh Wire
open PauliFrame.ECCircuit (sgn sgn_add sgn_zero sgn_mul_self)

section Product

variable {B ι lam : Type} [Fintype B] [DecidableEq B] [Fintype ι] [DecidableEq ι] [Fintype lam]
  [DecidableEq lam]

/-- **The product of matrices over blocks**, from the qubits `B × ι` to the qubits `lam` for each
block. -/
def bk (K : B → Matrix (ι → F2) (lam → F2) ℂ) : Matrix (B × ι → F2) (B × lam → F2) ℂ :=
  Matrix.of fun q x => ∏ b, K b (fun i => q (b, i)) fun j => x (b, j)

omit [DecidableEq B] [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam] in
/-- The product over the blocks as a tensor product. -/
theorem bk_eq (K : B → Matrix (ι → F2) (lam → F2) ℂ) :
    bk K = (Matrix.piKron K).submatrix (Register.blocks fun _ : B × ι => F2)
      (Register.blocks fun _ : B × lam => F2) := rfl

omit [Fintype lam] [DecidableEq lam] in
/-- A product of Pauli operators acts on every block. -/
theorem blockProd_mul_bk (M : B → Pauli ι) (K : B → Matrix (ι → F2) (lam → F2) ℂ) :
    toMatrix (blockProd M) * bk K = bk fun b => toMatrix (M b) * K b := by
  rw [Pauli.toMatrix_blockProd, bk_eq, bk_eq, Matrix.submatrix_mul_equiv, Matrix.piKron_mul]

omit [DecidableEq B] [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam] in
/-- Scalars of the blocks. -/
theorem bk_smul (c : B → ℂ) (K : B → Matrix (ι → F2) (lam → F2) ℂ) :
    (bk fun b => c b • K b) = (∏ b, c b) • bk K := by
  ext q x
  simp only [bk, of_apply, Matrix.smul_apply, smul_eq_mul, prod_mul_distrib]

end Product

variable {ι κ B lam : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype B] [DecidableEq B]
  [Fintype lam] [DecidableEq lam] {S : StabCode ι} (F : S.Frame lam κ)
  (z : F.toLogicalFrame.ZeroState)

/-- **The states of one block with the syndrome `s`** (Gottesman, Definition 10.8). -/
noncomputable def enc₁ (s : κ → F2) : Matrix (ι → F2) (lam → F2) ℂ :=
  Matrix.of fun q a => F.embed z q (a, s)

/-- **The states of the blocks `B` with the syndromes `σ`** (Gottesman, Definition 10.8). -/
noncomputable def encP (σ : B → κ → F2) : Matrix (B × ι → F2) (B × lam → F2) ℂ :=
  bk fun b => enc₁ F z (σ b)

/-- **The operator of the table for the syndromes `σ` of the blocks.** -/
def errC (σ : B → κ → F2) : Pauli (B × ι) := blockProd fun b => F.dec (σ b)

/-- **The logical Pauli operators of the blocks `Λ`** (Gottesman, Section 11.2.2): the logical
operators of the frame on the qubits of every block. -/
noncomputable def lop (Λ : Type) [Fintype Λ] [DecidableEq Λ] : Pauli (Λ × lam) →* Pauli (Λ × ι) :=
  (F.toLogicalFrame.blockPower Λ).toHom

omit [Fintype κ] in
/-- The states without syndrome are given by the encoder. -/
theorem enc₁_zero : enc₁ F z 0 = F.encoderMatrix z := F.embed_submatrix_zero z

omit [Fintype κ] in
/-- The states with the syndrome `s` come from the code states by the operator of the table. -/
theorem dec_mul_enc₁ (s : κ → F2) : toMatrix (F.dec s) * enc₁ F z 0 = enc₁ F z s := by
  ext q a
  rw [Matrix.mul_apply]
  simp only [enc₁, of_apply, StabCode.Frame.embed_apply, F.dec_zero, map_one, Matrix.one_mulVec]
  rfl

omit [Fintype κ] in
/-- The operator of the table for the syndromes. -/
theorem toMatrix_errC (σ : B → κ → F2) :
    toMatrix (errC F σ) * encP F z 0 = encP F z σ := by
  rw [errC, encP, blockProd_mul_bk]
  simp only [Pi.zero_apply, dec_mul_enc₁]
  rfl

omit [Fintype κ] in
/-- **The generators of the stabilizer** measure the syndromes. -/
theorem gen_mul_encP (b : B) (k : κ) (σ : B → κ → F2) :
    toMatrix (embedBlock b (F.gen k)) * encP F z σ = sgn (σ b k) • encP F z σ := by
  have h1 : toMatrix (F.gen k) * enc₁ F z 0 = enc₁ F z 0 := by
    have h := F.toMatrix_mul_encoderMatrix z ⟨F.gen k,
      S.mem_normalizer_of_mem (F.isBasis.isGeneratedBy.mem k)⟩
    rw [F.logicalHom_eq_one_iff.2 (F.isBasis.isGeneratedBy.mem k), map_one, Matrix.mul_one] at h
    rw [enc₁_zero]
    exact h
  have h2 : ∀ s : κ → F2, toMatrix (F.gen k) * enc₁ F z s = sgn (s k) • enc₁ F z s := by
    intro s
    have h3 : Symp.form (F.gen k).toSymp (F.dec s).toSymp = s k :=
      congrFun (F.syndrome_dec s) k
    rw [← dec_mul_enc₁, ← Matrix.mul_assoc, ← map_mul, GenPauli.mul_eq_scalar_mul_mul, h3,
      map_mul, toMatrix_scalar, map_mul]
    simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc, h1]
    rfl
  rw [embedBlock_eq_blockProd, encP, blockProd_mul_bk]
  have h4 : (fun b' => toMatrix ((Pi.mulSingle b (F.gen k) : B → Pauli ι) b') *
      enc₁ F z (σ b')) = fun b' => (if b' = b then sgn (σ b k) else 1) • enc₁ F z (σ b') := by
    funext b'
    by_cases h : b' = b
    · rw [h, Pi.mulSingle_eq_same, h2, ite_eq_left rfl]
    · rw [Pi.mulSingle_eq_of_ne h, map_one, Matrix.one_mul, ite_eq_right h, one_smul]
  rw [h4, bk_smul, prod_ite_eq' univ b fun _ => sgn (σ b k), ite_eq_left (mem_univ _)]

omit [Fintype κ] in
/-- **The logical operators** act on the code states (Gottesman, Section 3.4.2). -/
theorem lop_mul_encP_zero (P : Pauli (B × lam)) :
    toMatrix (lop F B P) * encP F z 0 = encP F z 0 * toMatrix P := by
  have h : encP F z (0 : B → κ → F2) = F.toLogicalFrame.blockPowerEnc z B := by
    rw [encP, bk_eq, StabCode.LogicalFrame.blockPowerEnc]
    simp only [Pi.zero_apply, enc₁_zero]
  rw [h]
  exact StabCode.LogicalFrame.toMatrix_toHom_mul_blockPowerEnc z _ (fun _ => rfl) (fun _ => rfl) P

omit [Fintype κ] [DecidableEq ι] in
/-- The logical operators commute with the generators of the stabilizers of the blocks. -/
theorem commute_lop_embedBlock (P : Pauli (B × lam)) (b : B) (k : κ) :
    Commute (lop F B P) (embedBlock b (F.gen k)) := by
  refine ((F.toLogicalFrame.blockPower B).toHom_mem_normalizer P _ ?_).symm
  rw [embedBlock_eq_blockProd]
  refine StabCode.blockProd_mem_blockPower fun b' => ?_
  by_cases h : b' = b
  · rw [h, Pi.mulSingle_eq_same]
    exact F.isBasis.isGeneratedBy.mem k
  · rw [Pi.mulSingle_eq_of_ne h]
    exact one_mem _

/-- **The syndromes of an operator on the blocks.** -/
def synB (E : Pauli (B × ι)) (b : B) : κ → F2 := F.syndrome (blockSlice E b)

omit [Fintype κ] in
/-- **An error in at most `t` columns of every block** acts on the code states as the operator of
the table for its syndromes (Gottesman, Section 3.4.2 and Theorem 3.5). -/
theorem exists_mul_encP_zero {Cl : Type} [DecidableEq Cl] {cl : ι → Cl} (hF : F.IsMinCol cl)
    {t : ℕ} (hd : S.ColDistGE cl (2 * t + 1)) {E : Pauli (B × ι)}
    (hE : ∀ b, colWt cl (blockSlice E b) ≤ t) :
    ∃ c : ℂ, toMatrix E * encP F z 0 = c • encP F z (synB F E) := by
  have h1 : ∀ b, ∃ c : ℂ, toMatrix (blockSlice E b) * enc₁ F z 0 =
      c • enc₁ F z (synB F E b) := fun b => by
    have h2 := F.mul_dec (blockSlice E b) 0
    rw [F.dec_zero, mul_one, zero_add] at h2
    have h3 : (F.logicalHom (F.transition (blockSlice E b) 0)).toSymp = 0 :=
      F.logicalAction_toSymp_eq_zero_of_col hF hd (hE b)
    have h4 := F.toMatrix_mul_encoderMatrix z (F.transition (blockSlice E b) 0)
    rw [GenPauli.toSymp_eq_zero_iff.1 h3, toMatrix_scalar, Matrix.mul_smul, Matrix.mul_one,
      ← enc₁_zero] at h4
    refine ⟨Complex.I ^ (F.logicalHom (F.transition (blockSlice E b) 0)).phase.val, ?_⟩
    have h6 : toMatrix (blockSlice E b) = toMatrix (F.dec (synB F E b)) *
        toMatrix (F.transition (blockSlice E b) 0 : Pauli ι) := by
      rw [← map_mul]
      exact congrArg _ h2
    rw [h6, Matrix.mul_assoc]
    refine (congrArg (toMatrix (F.dec (synB F E b)) * ·) h4).trans ?_
    rw [Matrix.mul_smul, dec_mul_enc₁]
  choose c hc using h1
  refine ⟨Complex.I ^ E.phase.val * ∏ b, c b, ?_⟩
  conv_lhs => rw [eq_scalar_mul_blockProd_blockSlice E]
  rw [map_mul, toMatrix_scalar, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, encP,
    blockProd_mul_bk, mul_smul, encP, ← bk_smul]
  simp only [Pi.zero_apply, hc]

omit [Fintype κ] [DecidableEq ι] [DecidableEq lam] in
/-- The weight in columns of the operator of the table. -/
theorem weight_errC {Cl : Type} [DecidableEq Cl] (cl : ι → Cl) (σ : B → κ → F2) :
    colWt (Prod.map id cl) (errC F σ) = ∑ b, colWt cl (F.dec (σ b)) := by
  rw [colWt_blocks]
  rfl

omit [Fintype κ] [DecidableEq ι] [DecidableEq lam] in
/-- The operator of the table for the syndromes of an error is not larger than the error. -/
theorem weight_errC_synB_le {Cl : Type} [DecidableEq Cl] {cl : ι → Cl} (hF : F.IsMinCol cl)
    (E : Pauli (B × ι)) :
    colWt (Prod.map id cl) (errC F (synB F E)) ≤ colWt (Prod.map id cl) E := by
  rw [weight_errC, colWt_blocks cl E]
  exact sum_le_sum fun b _ => hF _

/-- **The states with all syndromes span the space of the blocks.** -/
theorem sum_encP_mul_conjTranspose [DecidableEq κ] :
    ∑ σ : B → κ → F2, encP F z σ * (encP F z σ)ᴴ = 1 := by
  have h1 : ∑ s : κ → F2, enc₁ F z s * (enc₁ F z s)ᴴ = 1 := by
    rw [← F.embed_mul_conjTranspose z]
    ext q q'
    rw [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type, sum_comm]
    simp only [Matrix.mul_apply]
    exact sum_congr rfl fun s _ => sum_congr rfl fun a _ => rfl
  have h2 : ∀ σ : B → κ → F2, encP F z σ * (encP F z σ)ᴴ =
      (Matrix.piKron fun b => enc₁ F z (σ b) * (enc₁ F z (σ b))ᴴ).submatrix
        (Register.blocks fun _ : B × ι => F2) (Register.blocks fun _ : B × ι => F2) := by
    intro σ
    rw [encP, bk_eq, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
      Matrix.piKron_conjTranspose, Matrix.piKron_mul]
  simp only [h2]
  ext q q'
  rw [Matrix.sum_apply]
  simp only [Matrix.submatrix_apply]
  rw [← Matrix.sum_apply, Matrix.piKron_sum fun (_ : B) s => enc₁ F z s * (enc₁ F z s)ᴴ]
  simp only [h1]
  rw [Matrix.piKron_one, Matrix.one_apply, Matrix.one_apply]
  exact ite_congr (propext (Equiv.apply_eq_iff_eq _)) (fun _ => rfl) fun _ => rfl

omit [DecidableEq ι] in
/-- Two Pauli operators commute up to the sign of their symplectic form. -/
theorem toMatrix_mul_swap [DecidableEq ι] (P Q : Pauli ι) : toMatrix P * toMatrix Q =
    sgn (Symp.form P.toSymp Q.toSymp) • (toMatrix Q * toMatrix P) := by
  rw [← map_mul, GenPauli.mul_eq_scalar_mul_mul, map_mul, toMatrix_scalar, map_mul,
    Matrix.smul_mul, Matrix.one_mul]
  rfl

end StabKit

end HilbertMB
