/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Steane.CNOT.Mask

/-!
# Coherent one-error residuals after optional trailing corrections

Fixed complex coefficients describe the joint residual before choosing an encoded
input, a reference system, or a continuation. A retained ideal EC corrects its
own bank. A delegated bank passes its error on to the next operation.
-/

open Matrix Finset Steane713.Ancilla
open Steane713.Syndrome.HadamardRect (Shift)
open Steane713.Syndrome.Layout.ThreeRound (Circuit)
open Steane713.Syndrome.Layout.ThreeRound.Hadamard (Transcript)
open scoped Kronecker
open GateTeleportation (tensorBlock)

namespace Steane713.Syndrome.CNOT

abbrev Coeff := Shift × Shift → ℂ

noncomputable def residual : Coeff →ₗ[ℂ] EndPair where
  toFun a := ∑ e, a e • errorOp e.1.pauli e.2.pauli
  map_add' a b := by simp [add_smul, sum_add_distrib]
  map_smul' k a := by simp [Finset.smul_sum, smul_smul]

theorem residual_near (a : Coeff) (d : State) : residual a d ∈ near d := by
  simp only [residual, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sum_apply, LinearMap.smul_apply]
  exact (near d).sum_mem fun e _ => (near d).smul_mem _ (pair_mem e.1.property e.2.property d)

/-- Linear combinations of physical branches that have a common coherent residual
on the encoded subspace after a specified logical operation. -/
def replacements (T : EndPair) : Submodule ℂ EndPair where
  carrier := {L | ∃ a : Coeff, ∀ d ∈ Encoded, L d = residual a (T d)}
  zero_mem' := ⟨0, fun _ _ => by simp⟩
  add_mem' := by
    rintro L M ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, fun d hd => by simp [ha d hd, hb d hd]⟩
  smul_mem' := by
    rintro k L ⟨a, ha⟩
    exact ⟨k • a, fun d hd => by simp [ha d hd]⟩

theorem replaces_of_agree {T A B : EndPair} (hA : A ∈ replacements T)
    (agree : ∀ d ∈ Encoded, B d = A d) : B ∈ replacements T := by
  obtain ⟨a, ha⟩ := hA
  exact ⟨a, fun d hd => (agree d hd).trans (ha d hd)⟩

theorem replaces_after_CNOT {L : EndPair} (h : L ∈ replacements LinearMap.id) :
    L.comp U.mulVecLin ∈ replacements U.mulVecLin := by
  obtain ⟨a, ha⟩ := h
  exact ⟨a, fun d hd => ha _ (logical_encoded hd)⟩

/-- Expand a tensor product of two correctable operations on the true joint code. -/
theorem replaces_product (L : EndPair) (E F : EndBlock)
    (prod : ∀ x y, L (tensorBlock x y) = tensorBlock (E x) (F y))
    (hE : ∀ x ∈ code.codeSpace, E x ∈ errorSpan x)
    (hF : ∀ y ∈ code.codeSpace, F y ∈ errorSpan y) : L ∈ replacements LinearMap.id := by
  obtain ⟨a, ha⟩ := expansion_of_errorSpan E hE
  obtain ⟨b, hb⟩ := expansion_of_errorSpan F hF
  let c : Coeff := fun e => a e.1 * b e.2
  refine ⟨c, fun d hd => encoded_ext L (residual c) ?_ hd⟩
  intro x hx y hy
  rw [prod, ha _ hx, hb _ hy]
  simp only [residual, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sum_apply, LinearMap.smul_apply,
    error_product, Fintype.sum_prod_type]
  funext s
  simp only [tensorBlock, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum, c, mul_mul_mul_comm]
  rw [sum_comm]

namespace Suffix

private theorem bank_clean (r : Option Transcript) (c : Circuit) (x : Ket)
    (hx : x ∈ code.codeSpace) : bank r c x ∈ errorSpan x := by
  cases r with
  | none => exact self_mem _
  | some b => exact b.clean c hx

private theorem bank_correct (r : Option Transcript) {x v : Ket} (hx : x ∈ code.codeSpace)
    (hv : v ∈ errorSpan x) : bank r .ideal v ∈ errorSpan x := by
  cases r with
  | none => exact hv
  | some b =>
    obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp (b.corrects hx hv)
    exact hk ▸ (errorSpan x).smul_mem k (self_mem x)

theorem run_clean (s : Suffix) (c t : Circuit) : s.run c t ∈ replacements LinearMap.id :=
  replaces_product _ _ _ (blocks_product (bank s.control c) (bank s.target t))
    (bank_clean _ _) (bank_clean _ _)

theorem correct_product (s : Suffix) (L : EndPair) (E F : EndBlock)
    (prod : ∀ x y, L (tensorBlock x y) = tensorBlock (E x) (F y))
    (hE : ∀ x ∈ code.codeSpace, E x ∈ errorSpan x)
    (hF : ∀ y ∈ code.codeSpace, F y ∈ errorSpan y) :
    (s.run .ideal .ideal).comp L ∈ replacements LinearMap.id := by
  apply replaces_product _ ((bank s.control .ideal).comp E) ((bank s.target .ideal).comp F)
  · intro x y
    simp [run, prod]
  · exact fun x hx => bank_correct _ hx (hE x hx)
  · exact fun y hy => bank_correct _ hy (hF y hy)

theorem correct_column (s : Suffix) (i : Wire) (F : Matrix Cell Cell ℂ) :
    (s.run .ideal .ideal).comp (column i F) ∈ replacements LinearMap.id := by
  let E (a z : Cell) := Matrix.single a.1 z.1 (F a z)
  let G (a z : Cell) := Matrix.single a.2 z.2 (1 : ℂ)
  let term (a z : Cell) := (s.run .ideal .ideal).comp (column i ((E a z) ⊗ₖ (G a z)))
  have ht (a z : Cell) : term a z ∈ replacements LinearMap.id :=
    s.correct_product _ (Layout.onWire i (E a z)).val.mulVecLin
      (Layout.onWire i (G a z)).val.mulVecLin (column_product i _ _)
      (fun _ _ => local_act_mem (Layout.onWire i _).property _)
      (fun _ _ => local_act_mem (Layout.onWire i _).property _)
  have hs : (∑ a, ∑ z, term a z) ∈ replacements LinearMap.id :=
    (replacements _).sum_mem fun a _ => (replacements _).sum_mem fun z _ => ht a z
  apply replaces_of_agree hs
  intro d _
  rw [column_expansion]
  simp [term, E, G]

private theorem bank_scalar (s : Option Transcript) :
    ∃ k : ℂ, ∀ d ∈ code.codeSpace, bank s .ideal d = k • d := by
  cases s with
  | none => exact ⟨1, fun _ _ => (one_smul ..).symm⟩
  | some b => exact single_scalar b LinearMap.id fun _ _ => self_mem _

theorem clean_scalar (s : Suffix) : ∃ k : ℂ, ∀ d ∈ Encoded, s.run .ideal .ideal d = k • d := by
  obtain ⟨a, ha⟩ := bank_scalar s.control
  obtain ⟨b, hb⟩ := bank_scalar s.target
  exact ⟨a * b, blocks_scalar_on_code _ _ LinearMap.id LinearMap.id LinearMap.id a b
    (fun _ _ => rfl) ha hb⟩

end Suffix

end Steane713.Syndrome.CNOT
