/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.LogicalCheck.Unique
import FTQCLean.FT.Tower.Noiseless.Logical

/-!
# Pauli frames on encoded blocks

The encoder of a block with Pauli frame `f` is `P_f V` (Gottesman, Section 10.1.3: a Pauli
frame is a Pauli operator applied, on paper, after the encoding). This file collects the matrix
facts used to move frames:

* the entries of `P_v A` for the Pauli operator `P_v = X^{v_x} Z^{v_z}` of a symplectic vector
  (`LogicalCheck.ofSymp_mul_apply`);
* a frame of the blocks applied to the local encoder of several blocks with fresh ancillas is the
  local encoder of the blocks with their frames (`LogicalCheck.ofSymp_extendInl_mul_encLoc`);
* discarding fresh ancillas in `|0…0⟩` (`LogicalCheck.junkMat_inr_delta`).

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 3.1 (Pauli
matrices as `X^x Z^z`) and Section 10.1.3 (Pauli frames).
-/

open Finset Matrix FTQCLean.Semantics

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

namespace FTQCLean.Tower.LogicalCheck

open Noiseless

variable {Q X : Type} [Fintype Q] [DecidableEq Q]

theorem F2.add_add_cancel (a b : Q → F2) : a + b + b = a := by
  funext q
  simp only [Pi.add_apply]
  generalize a q = u
  generalize b q = w
  revert u w
  decide

theorem F2.eq_add_iff (y s v : Q → F2) : y = s + v ↔ s = y + v := by
  constructor <;> rintro rfl <;> exact (F2.add_add_cancel _ _).symm

/-- **The entries of a Pauli operator times a matrix**: `(P_v A) y x = (-1)^{v_z ⬝ (y + v_x)}
A (y + v_x) x`. -/
theorem ofSymp_mul_apply (v : Symp Q F2) (A : Matrix (Q → F2) X ℂ) (y : Q → F2) (x : X) :
    (Pauli.toMatrix (GenPauli.ofSymp v) * A) y x =
      sgnC (Symp.z v ⬝ᵥ (y + Symp.x v)) * A (y + Symp.x v) x := by
  rw [mul_apply, Finset.sum_eq_single (y + Symp.x v)]
  · rw [Pauli.toMatrix_apply]
    simp [F2.add_add_cancel, neg_one_pow_val]
  · intro s _ hs
    rw [Pauli.toMatrix_apply, ite_eq_right fun h => hs ((F2.eq_add_iff _ _ _).1 (by simpa using h))]
    simp
  · simp

theorem sgnC_sum {ι : Type} (s : Finset ι) (f : ι → F2) :
    sgnC (∑ i ∈ s, f i) = ∏ i ∈ s, sgnC (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, sgnC_add, ih]

variable {n : ℕ} {B Anc : Type} [Fintype B] [DecidableEq B] [Fintype Anc] [DecidableEq Anc]

/-- The local encoder of `n` blocks with fresh ancillas. -/
noncomputable abbrev encG (ω : Fin n → Matrix (B → F2) F2 ℂ) :
    Matrix (Fin n × B ⊕ Anc → F2) (Fin n → F2) ℂ :=
  encLoc (fun j b => (Sum.inl (j, b) : Fin n × B ⊕ Anc)) Sum.inr ω

theorem dotProduct_sum_elim (u v : Fin n × B ⊕ Anc → F2) (h : ∀ a, u (.inr a) = 0) :
    u ⬝ᵥ v = ∑ j : Fin n, (fun b => u (.inl (j, b))) ⬝ᵥ (fun b => v (.inl (j, b))) := by
  simp only [dotProduct, Fintype.sum_sum_type, h, zero_mul, sum_const_zero, add_zero,
    Fintype.sum_prod_type]

/-- **A frame of the blocks applied to the local encoder** is the local encoder with the frames
of the blocks. -/
theorem ofSymp_extendInl_mul_encG (v : Symp (Fin n × B) F2) (ω : Fin n → Matrix (B → F2) F2 ℂ) :
    Pauli.toMatrix (GenPauli.ofSymp (extendInl (X := Anc) v)) * encG ω =
      encG fun j => Pauli.toMatrix (GenPauli.ofSymp (blockFrame v j)) * ω j := by
  ext y x
  rw [ofSymp_mul_apply]
  simp only [encLoc]
  rw [dotProduct_sum_elim _ _ (fun a => rfl), sgnC_sum, mul_left_comm]
  congr 1
  · congr 1
    apply propext
    refine forall_congr' fun a => ?_
    simp [extendInl]
  · rw [← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    rw [ofSymp_mul_apply]
    rfl

/-- The vector `|0…0⟩`. -/
def delta0 (J : Type) [Fintype J] [DecidableEq J] : (J → F2) → ℂ := fun z => if z = 0 then 1 else 0

/-- **Fresh ancillas discarded in `|0…0⟩`**: the local encoder is unchanged. -/
theorem junkMat_inr_delta (ω : Fin n → Matrix (B → F2) F2 ℂ) (c : ℂ) :
    junkMat Function.Embedding.inr (c • delta0 Anc) (encG (Anc := Anc) ω) = c • encG ω := by
  ext y x
  simp only [junkMat, encLoc, Pi.smul_apply, smul_eq_mul, delta0, Matrix.smul_apply]
  by_cases h : ∀ a, y (.inr a) = 0
  · have h' : y ∘ Function.Embedding.inr = 0 := funext h
    rw [ite_eq_left h', ite_eq_left (fun a => by simp [zeroOn]), ite_eq_left h]
    have hz : ∀ j b, zeroOn (univ.map (Function.Embedding.inr : Anc ↪ Fin n × B ⊕ Anc)) y
        (.inl (j, b)) = y (.inl (j, b)) := fun j b => by simp [zeroOn]
    simp only [hz, mul_one]
  · have h' : y ∘ Function.Embedding.inr ≠ 0 := fun e => h fun a => congrFun e a
    rw [ite_eq_right h', ite_eq_right h]
    simp

end FTQCLean.Tower.LogicalCheck
