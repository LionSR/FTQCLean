/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MFGeneral.StabJoint
import FTQCLean.FT.GeneralCode.BlockBridge
import FTQCLean.Stabilizer.Hilbert.Decomposition
/-!
# Several blocks of a stabilizer code with one logical qubit (Section 3.4)

Gottesman, Section 3.4 and Definition 10.8. For a stabilizer code with one logical qubit and a
frame `F`, the states of the blocks `b : B` with the syndromes `σ b` and the logical basis states
`x b` are the columns of the matrix `encP σ`. This file states how Pauli operators act on them.

## Main definitions and statements

* `encP`: the encoded states with syndromes `σ`; `errC σ`: the Pauli operator of the table.
* `toMatrix_errC`: `errC σ` maps the code states to the states with syndromes `σ`.
* `exists_mul_encP_zero`: an error on at most `t` qubits acts on the code states as the operator
  of the table for its syndrome.
* `gen_mul_encP`, `encodeTop_mul_encP_zero`: the generators and the logical operators.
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

variable {B ι : Type} [Fintype B] [DecidableEq B] [Fintype ι] [DecidableEq ι]

/-- **The product of matrices over blocks**, from the qubits `B × ι` to one qubit for each
block. -/
def bk (K : B → Matrix (ι → F2) F2 ℂ) : Matrix (B × ι → F2) (B → F2) ℂ :=
  Matrix.of fun q x => ∏ b, K b (fun i => q (b, i)) (x b)

omit [DecidableEq B] [Fintype ι] [DecidableEq ι] in
/-- The product over the blocks as a tensor product. -/
theorem bk_eq (K : B → Matrix (ι → F2) F2 ℂ) :
    bk K = (Matrix.piKron K).submatrix (Register.blocks fun _ : B × ι => F2) id := rfl

/-- A product of Pauli operators acts on every block. -/
theorem blockProd_mul_bk (M : B → Pauli ι) (K : B → Matrix (ι → F2) F2 ℂ) :
    toMatrix (blockProd M) * bk K = bk fun b => toMatrix (M b) * K b := by
  rw [Pauli.toMatrix_blockProd, bk_eq, bk_eq, Matrix.submatrix_mul_equiv, Matrix.piKron_mul]

omit [DecidableEq B] [Fintype ι] [DecidableEq ι] in
/-- Scalars of the blocks. -/
theorem bk_smul (c : B → ℂ) (K : B → Matrix (ι → F2) F2 ℂ) :
    (bk fun b => c b • K b) = (∏ b, c b) • bk K := by
  ext q x
  simp only [bk, of_apply, Matrix.smul_apply, smul_eq_mul, prod_mul_distrib]

omit [Fintype ι] [DecidableEq ι] in
/-- A Pauli operator on the logical qubits acts on every block. -/
theorem bk_mul_toMatrix (K : B → Matrix (ι → F2) F2 ℂ) (P : Pauli B) :
    bk K * toMatrix P =
      Complex.I ^ P.phase.val • bk fun b => K b * pauli1 (P.x b) (P.z b) := by
  ext q x
  rw [Matrix.mul_apply, sum_eq_single (x + P.x)]
  · rw [Pauli.toMatrix_apply, ite_eq_left rfl, Matrix.smul_apply, smul_eq_mul, bk, bk, of_apply,
      of_apply, mul_left_comm, mul_comm (∏ b, _)]
    congr 1
    rw [← Pauli.phaseChar_toPhase]
    change sgn (∑ b, P.z b * x b) * _ = _
    rw [sgn_sum, ← prod_mul_distrib]
    refine prod_congr rfl fun b _ => ?_
    rw [Matrix.mul_apply, sum_eq_single (x b + P.x b)]
    · rw [pauli1, of_apply, ite_eq_left rfl, mul_comm]
      congr 1
      generalize P.z b = c
      generalize x b = d
      rcases F2.eq_zero_or_eq_one c with rfl | rfl <;>
        rcases F2.eq_zero_or_eq_one d with rfl | rfl <;>
        simp [PauliFrame.ECCircuit.sgn_one]
    · intro y _ hy
      rw [pauli1, of_apply, ite_eq_right hy, mul_zero]
    · exact fun h => absurd (mem_univ _) h
  · intro y _ hy
    rw [Pauli.toMatrix_apply, ite_eq_right hy, mul_zero]
  · exact fun h => absurd (mem_univ _) h

end Product

variable {ι κ B : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype B]
  [DecidableEq B] {S : StabCode ι} (F : S.Frame Unit κ) (z : F.toLogicalFrame.ZeroState)

/-- **The states of one block with the syndrome `s`** (Gottesman, Definition 10.8). -/
noncomputable def enc₁ (s : κ → F2) : Matrix (ι → F2) F2 ℂ :=
  Matrix.of fun q a => F.embed z q (fun _ => a, s)

/-- **The states of the blocks `B` with the syndromes `σ`** (Gottesman, Definition 10.8). -/
noncomputable def encP (σ : B → κ → F2) : Matrix (B × ι → F2) (B → F2) ℂ :=
  bk fun b => enc₁ F z (σ b)

/-- **The operator of the table for the syndromes `σ` of the blocks.** -/
def errC (σ : B → κ → F2) : Pauli (B × ι) := blockProd fun b => F.dec (σ b)

omit [Fintype κ] in
/-- The states with the syndrome `s` come from the code states by the operator of the table. -/
theorem dec_mul_enc₁ (s : κ → F2) : toMatrix (F.dec s) * enc₁ F z 0 = enc₁ F z s := by
  ext q a
  rw [Matrix.mul_apply]
  simp only [enc₁, of_apply, StabCode.Frame.embed_apply, F.dec_zero, map_one, Matrix.one_mulVec]
  rfl

/-- The Pauli operator `X^0 Z^0` is the identity. -/
theorem pauli1_zero : pauli1 0 0 = 1 := by
  ext a c
  simp [pauli1, Matrix.one_apply]

omit [Fintype κ] in
/-- An operator that acts on the encoder as the logical operator `Q`. -/
theorem mul_enc₁_zero {P : Pauli ι} {Q : Pauli Unit}
    (h : toMatrix P * F.encoderMatrix z = F.encoderMatrix z * toMatrix Q) :
    toMatrix P * enc₁ F z 0 =
      Complex.I ^ Q.phase.val • (enc₁ F z 0 * pauli1 (Q.x ()) (Q.z ())) := by
  have h0 : ∀ q (x : Unit → F2), F.encoderMatrix z q x = enc₁ F z 0 q (x ()) := fun q x => by
    rw [← F.embed_submatrix_zero z]
    rfl
  ext q a
  have h1 := congrFun (congrFun h q) fun _ => a
  rw [Matrix.mul_apply, Matrix.mul_apply] at h1
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.mul_apply]
  simp only [h0] at h1
  rw [h1, smul_eq_mul, mul_sum]
  refine Fintype.sum_equiv (Equiv.funUnique Unit F2) _ _ fun y => ?_
  rw [Pauli.toMatrix_apply]
  change enc₁ F z 0 q (y ()) * _ = _ * (enc₁ F z 0 q (y ()) * pauli1 _ _ (y ()) a)
  have h2 : (y = (fun _ => a) + Q.x) ↔ y () = a + Q.x () := by
    rw [funext_iff]
    exact ⟨fun h => h (), fun h _ => h⟩
  rw [pauli1, of_apply]
  by_cases h3 : y () = a + Q.x ()
  · rw [ite_eq_left (h2.2 h3), ite_eq_left h3, ← mul_assoc, mul_comm (enc₁ F z 0 q _), mul_assoc]
    congr 2
    simp only [dotProduct, univ_unique, sum_singleton]
    change (-1 : ℂ) ^ (Q.z () * a).val = _
    generalize Q.z () = c
    rcases F2.eq_zero_or_eq_one c with rfl | rfl <;>
      rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> simp [ZMod.val_one]
  · rw [ite_eq_right (mt h2.1 h3), ite_eq_right h3, mul_zero, mul_zero]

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
    rw [F.logicalHom_eq_one_iff.2 (F.isBasis.isGeneratedBy.mem k)] at h
    rw [mul_enc₁_zero F z h]
    simp [pauli1_zero]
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
theorem encodeTop_mul_encP_zero (P : Pauli B) :
    toMatrix (F.toLogicalFrame.encodeTop P) * encP F z 0 = encP F z 0 * toMatrix P := by
  have h0 : F.toLogicalFrame.encodeTop P =
      GenPauli.scalar P.phase * blockProd fun b => F.toHom (site P b) := rfl
  have h1 : ∀ b, toMatrix (F.toHom (site P b)) * enc₁ F z ((0 : B → κ → F2) b) =
      enc₁ F z ((0 : B → κ → F2) b) * pauli1 (P.x b) (P.z b) := fun b => by
    have h := mul_enc₁_zero F z (F.toMatrix_toHom_mul_encoderMatrix z (site P b))
    rw [show (site P b).phase = 0 from rfl, ZMod.val_zero, pow_zero, one_smul] at h
    exact h
  rw [h0, map_mul, toMatrix_scalar, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, encP,
    blockProd_mul_bk, bk_mul_toMatrix]
  simp only [h1]

/-- **The syndromes of an operator on the blocks.** -/
def synB (E : Pauli (B × ι)) (b : B) : κ → F2 := F.syndrome (blockSlice E b)

omit [Fintype κ] in
/-- **An error on at most `t` qubits of every block** acts on the code states as the operator of
the table for its syndromes (Gottesman, Section 3.4.2 and Theorem 3.5). -/
theorem exists_mul_encP_zero (hF : F.IsMinWeight) {t : ℕ} (hd : S.DistGE (2 * t + 1))
    {E : Pauli (B × ι)} (hE : ∀ b, (blockSlice E b).weight ≤ t) :
    ∃ c : ℂ, toMatrix E * encP F z 0 = c • encP F z (synB F E) := by
  have h1 : ∀ b, ∃ c : ℂ, toMatrix (blockSlice E b) * enc₁ F z 0 =
      c • enc₁ F z (synB F E b) := fun b => by
    have h2 := F.mul_dec (blockSlice E b) 0
    rw [F.dec_zero, mul_one, zero_add] at h2
    have h3 : (F.logicalHom (F.transition (blockSlice E b) 0)).toSymp = 0 :=
      F.logicalAction_toSymp_eq_zero hF hd (hE b)
    have h4 := mul_enc₁_zero F z (F.toMatrix_mul_encoderMatrix z (F.transition (blockSlice E b) 0))
    have h5 := GenPauli.toSymp_eq_zero_iff.1 h3
    refine ⟨Complex.I ^ (F.logicalHom (F.transition (blockSlice E b) 0)).phase.val, ?_⟩
    have h6 : toMatrix (blockSlice E b) = toMatrix (F.dec (synB F E b)) *
        toMatrix (F.transition (blockSlice E b) 0 : Pauli ι) := by
      rw [← map_mul]
      exact congrArg _ h2
    rw [h6, Matrix.mul_assoc, h4, h5, Matrix.mul_smul]
    simp only [GenPauli.scalar_x, GenPauli.scalar_z, Pi.zero_apply, pauli1_zero, Matrix.mul_one,
      dec_mul_enc₁]
  choose c hc using h1
  refine ⟨Complex.I ^ E.phase.val * ∏ b, c b, ?_⟩
  conv_lhs => rw [eq_scalar_mul_blockProd_blockSlice E]
  rw [map_mul, toMatrix_scalar, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, encP,
    blockProd_mul_bk, mul_smul, encP, ← bk_smul]
  simp only [Pi.zero_apply, hc]

omit [Fintype κ] [DecidableEq B] [DecidableEq ι] in
/-- The weight of the operator of the table. -/
theorem weight_errC (σ : B → κ → F2) : (errC F σ).weight = ∑ b, (F.dec (σ b)).weight := by
  rw [weight_eq_sum_blockSlice]
  rfl

omit [Fintype κ] [DecidableEq B] [DecidableEq ι] in
/-- The operator of the table for the syndromes of an error is not larger than the error. -/
theorem weight_errC_synB_le (hF : F.IsMinWeight) (E : Pauli (B × ι)) :
    (errC F (synB F E)).weight ≤ E.weight := by
  rw [weight_errC, weight_eq_sum_blockSlice E]
  exact sum_le_sum fun b _ => hF _

/-- **The states with all syndromes span the space of the blocks.** -/
theorem sum_encP_mul_conjTranspose [DecidableEq κ] :
    ∑ σ : B → κ → F2, encP F z σ * (encP F z σ)ᴴ = 1 := by
  have h1 : ∑ s : κ → F2, enc₁ F z s * (enc₁ F z s)ᴴ = 1 := by
    rw [← F.embed_mul_conjTranspose z]
    ext q q'
    rw [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type, sum_comm]
    simp only [Matrix.mul_apply]
    refine sum_congr rfl fun s _ => ?_
    exact Fintype.sum_equiv (Equiv.funUnique Unit F2).symm _ _ fun a => rfl
  have h2 : ∀ σ : B → κ → F2, encP F z σ * (encP F z σ)ᴴ =
      (Matrix.piKron fun b => enc₁ F z (σ b) * (enc₁ F z (σ b))ᴴ).submatrix
        (Register.blocks fun _ : B × ι => F2) (Register.blocks fun _ : B × ι => F2) := by
    intro σ
    rw [encP, bk_eq, Matrix.conjTranspose_submatrix, Matrix.piKron_conjTranspose,
      ← Matrix.piKron_mul]
    ext q q'
    simp [Matrix.mul_apply]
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
