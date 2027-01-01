/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Steane.PauliHistory.Columns

/-!
# Supported logical gates on two resident data banks

Encoded logical data are represented on the existing two-block CSS codespace.
A flagged H can carry a normalizer only on its addressed bank. A flagged CNOT
can carry one on each bank. These operators preserve the codespace and norm.
-/

open Matrix Finset Steane713.Ancilla
open Steane713.Syndrome.CNOT
open Steane713.Syndrome.HadamardRect (hadamard_encoded)
open GateTeleportation (tensorBlock)

namespace Steane713.Syndrome.PauliHistory

private def words : (Word × Word) ≃ Registers where
  toFun v := pack v.1 v.2
  invFun v := (fun i => v (false,i), fun i => v (true,i))
  left_inv _ := rfl
  right_inv v := by funext ⟨b,i⟩; cases b <;> rfl

theorem pair_mass (d : State) : vecNormSq d = ∑ x : Word, ∑ y : Word,
    Complex.normSq (d (pack x y)) := by
  unfold vecNormSq
  rw [← words.sum_comp (fun v => Complex.normSq (d v)), Fintype.sum_prod_type]
  rfl

theorem bank_mass (b : Bool) (A : EndBlock) (hA : ∀ v, vecNormSq (A v) = vecNormSq v) (d : State) :
    vecNormSq (bankMap b A d) = vecNormSq d := by
  rw [pair_mass, pair_mass]
  cases b
  · rw [sum_comm, sum_comm (f := fun x y : Word => Complex.normSq (d (pack x y)))]
    exact sum_congr rfl fun y _ => hA (fun x => d (pack x y))
  · exact sum_congr rfl fun x _ => hA (fun y => d (pack x y))

theorem blocks_code (A B : EndBlock)
    (ha : ∀ x ∈ code.codeSpace, A x ∈ code.codeSpace)
    (hb : ∀ y ∈ code.codeSpace, B y ∈ code.codeSpace) {d : State} (hd : d ∈ Encoded) :
    blocks A B d ∈ Encoded := by
  have inc : Encoded ≤ Encoded.comap (blocks A B) := by
    conv_lhs => rw [Encoded, ← CSSCode.span_cosetState_eq_codeSpace]
    apply Submodule.span_le.mpr
    rintro _ ⟨s,hs,rfl⟩
    obtain ⟨hc,ht⟩ := dual_parts hs
    rw [SetLike.mem_coe, Submodule.mem_comap, coset_product, blocks_product]
    exact tensor_encoded (ha _ (css.cosetState_mem_codeSpace hc))
      (hb _ (css.cosetState_mem_codeSpace ht))
  exact Submodule.mem_comap.1 (inc hd)

abbrev Normal := ↥code.normalizer

inductive Logical
  | h (b : Bool) (P : Normal)
  | cx (P Q : Normal)

noncomputable def Logical.run : Logical → EndPair
  | .h b P => bankMap b ((Pauli.toMatrix P.val).mulVecLin.comp H.mulVecLin)
  | .cx P Q => (errorOp P.val Q.val).comp U.mulVecLin

theorem Logical.preserves (g : Logical) {d : State} (hd : d ∈ Encoded) : g.run d ∈ Encoded := by
  have norm (P : Normal) (x : Ket) (hx : x ∈ code.codeSpace) :=
    StabCode.toMatrix_mulVec_mem_codeSpace P.property hx
  cases g with
  | h b P =>
    have hH (x : Ket) (hx : x ∈ code.codeSpace) :
        ((Pauli.toMatrix P.val).mulVecLin.comp H.mulVecLin) x ∈ code.codeSpace := by
      simpa only [LinearMap.comp_apply, Matrix.mulVecLin_apply] using
        norm P _ (hadamard_encoded hx)
    cases b
    · simp only [Logical.run, bankMap, Bool.false_eq_true, ite_false]
      exact blocks_code _ _ hH (fun _ h => by rwa [LinearMap.id_apply]) hd
    · simp only [Logical.run, bankMap, ite_true]
      exact blocks_code _ _ (fun _ h => by rwa [LinearMap.id_apply]) hH hd
  | cx P Q =>
    have eq : errorOp P.val Q.val = blocks (Pauli.toMatrix P.val).mulVecLin
        (Pauli.toMatrix Q.val).mulVecLin := by
      apply product_ext
      intro x y
      rw [error_product, blocks_product]
      rfl
    change errorOp P.val Q.val (U *ᵥ d) ∈ Encoded
    rw [eq]
    exact blocks_code _ _
      (fun x hx => by simpa only [Matrix.mulVecLin_apply] using norm P x hx)
      (fun x hx => by simpa only [Matrix.mulVecLin_apply] using norm Q x hx) (logical_encoded hd)

theorem Logical.mass_eq (g : Logical) (d : State) : vecNormSq (g.run d) = vecNormSq d := by
  cases g with
  | h b P =>
    apply bank_mass
    intro v
    exact (vecNormSq_mulVec_of_mem_unitaryGroup (Pauli.toMatrix_mem_unitaryGroup P.val) _).trans
      (vecNormSq_mulVec_of_mem_unitaryGroup Clifford.transversalH_mem_unitaryGroup v)
  | cx P Q =>
    simp only [Logical.run, LinearMap.comp_apply, Matrix.mulVecLin_apply]
    exact (vecNormSq_mulVec_of_mem_unitaryGroup (Pauli.toMatrix_mem_unitaryGroup _) _).trans
      (vecNormSq_mulVec_of_mem_unitaryGroup Clifford.transversalCNOT_mem_unitaryGroup d)

end Steane713.Syndrome.PauliHistory
