/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Certificates.Tableau.Unique
import FTQCLean.FT.Tower.Certificates.Tableau.Cov
import FTQCLean.FT.Tower.Gadgets.Noiseless.Logical

/-!
# Pauli frames on encoded blocks

The encoder of a block with Pauli frame `f` is `P_f V` (Gottesman, Section 10.1.3: a Pauli
frame is a Pauli operator applied, on paper, after the encoding). This file collects the matrix
facts used to move frames:

* the entries of `P_v A` for the Pauli operator `P_v = X^{v_x} Z^{v_z}` of a symplectic vector
  (`Tableau.ofSymp_mul_apply`);
* a frame of the blocks applied to the local encoder of several blocks with fresh ancillas is the
  local encoder of the blocks with their frames (`Tableau.ofSymp_extendInl_mul_encLoc`);
* discarding fresh ancillas in `|0…0⟩` (`Tableau.junkMat_inr_delta`).

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 3.1 (Pauli
matrices as `X^x Z^z`) and Section 10.1.3 (Pauli frames).
-/

open Finset Matrix FTQCLean.Semantics

namespace FTQCLean.Tower.Tableau

open Noiseless

variable {Q X : Type} [Fintype Q] [DecidableEq Q]

omit [Fintype Q] [DecidableEq Q] in
theorem F2.eq_add_iff (y s v : Q → F2) : y = s + v ↔ s = y + v := by
  constructor <;> rintro rfl <;> exact (F2.vec_add_add_cancel _ _).symm

/-- **The entries of a Pauli operator times a matrix**: `(P_v A) y x = (-1)^{v_z ⬝ (y + v_x)}
A (y + v_x) x`. -/
theorem ofSymp_mul_apply (v : Symp Q F2) (A : Matrix (Q → F2) X ℂ) (y : Q → F2) (x : X) :
    (Pauli.toMatrix (GenPauli.ofSymp v) * A) y x =
      F2.sign ℂ (Symp.z v ⬝ᵥ (y + Symp.x v)) * A (y + Symp.x v) x := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (y + Symp.x v)]
  · rw [Pauli.toMatrix_apply]
    simp [F2.vec_add_add_cancel, F2.neg_one_pow_val_eq_sign]
  · intro s _ hs
    rw [Pauli.toMatrix_apply, ite_eq_right fun h => hs ((F2.eq_add_iff _ _ _).1 (by simpa using h))]
    simp
  · simp

variable {n : ℕ} {B Anc : Type} [Fintype B] [DecidableEq B] [Fintype Anc] [DecidableEq Anc]

/-- The local encoder of `n` blocks with fresh ancillas. -/
noncomputable abbrev encG (ω : Fin n → Matrix (B → F2) F2 ℂ) :
    Matrix (Fin n × B ⊕ Anc → F2) (Fin n → F2) ℂ :=
  encLoc (fun j b => (Sum.inl (j, b) : Fin n × B ⊕ Anc)) Sum.inr ω

omit [DecidableEq B] [DecidableEq Anc] in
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
  rw [dotProduct_sum_elim _ _ (fun a => rfl), F2.sign_sum, mul_left_comm]
  congr 1
  · congr 1
    apply propext
    refine forall_congr' fun a => ?_
    simp [extendInl]
  · rw [← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    rw [ofSymp_mul_apply]
    rfl

omit [Fintype B] [DecidableEq B] [DecidableEq Anc] in
/-- **The amplitude at `|0…0⟩` of the local encoder followed by a logical operator**, when the
encoding isometry `ω₀` has the row `ω₀ 0 = c · ⟨0|` (the all-zero word is a codeword of `|0̄⟩`
only): `c ^ n M 0 0`. -/
theorem vec_encG_mul_zero (ω₀ : Matrix (B → F2) F2 ℂ) (c : ℂ)
    (hω : ∀ w, ω₀ 0 w = if w = 0 then c else 0) (M : Matrix (Fin n → F2) (Fin n → F2) ℂ) :
    vec (encG (Anc := Anc) (fun _ => ω₀) * M) 0 = c ^ n * M 0 0 := by
  have hω0 : ∀ w, ω₀ (fun _ => 0) w = if w = 0 then c else 0 := fun w => by
    rw [← hω]; rfl
  simp only [vec, Matrix.mul_apply, encLoc, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply,
    implies_true, ↓reduceIte, one_mul, hω0]
  rw [Finset.sum_eq_single 0]
  · simp [Finset.prod_const]
  · intro x _ hx
    obtain ⟨p, hp⟩ : ∃ p, x p ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (funext h)
    rw [Finset.prod_eq_zero (Finset.mem_univ p) (ite_eq_right_iff.2 fun h => absurd h hp),
      zero_mul]
  · simp

/-- **A Pauli frame applied after an encoding isometry is an isometry**: `(P_f V)ᴴ (P_f V) = 1`
whenever `Vᴴ V = 1` (Gottesman, Section 10.1.3: the encoder of a block with Pauli frame `f`). -/
theorem ofSymp_mul_isometry {Y : Type} [DecidableEq Y] (f : Symp Q F2)
    {V : Matrix (Q → F2) Y ℂ} (hV : Vᴴ * V = 1) :
    (Pauli.toMatrix (GenPauli.ofSymp f) * V)ᴴ * (Pauli.toMatrix (GenPauli.ofSymp f) * V) = 1 := by
  have hu := Pauli.toMatrix_mem_unitaryGroup (GenPauli.ofSymp f : Pauli Q)
  rw [Matrix.mem_unitaryGroup_iff'] at hu
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ V,
    show (Pauli.toMatrix (GenPauli.ofSymp f))ᴴ = star (Pauli.toMatrix (GenPauli.ofSymp f)) from rfl,
    hu, Matrix.one_mul, hV]

/-- The vector `|0…0⟩`. -/
def delta0 (J : Type) [Fintype J] [DecidableEq J] : (J → F2) → ℂ := fun z => if z = 0 then 1 else 0

omit [Fintype B] in
/-- **Fresh ancillas discarded in `|0…0⟩`**: the local encoder is unchanged. -/
theorem junkMat_inr_delta (ω : Fin n → Matrix (B → F2) F2 ℂ) (c : ℂ) :
    junkMat Function.Embedding.inr (c • delta0 Anc) (encG (Anc := Anc) ω) = c • encG ω := by
  ext y x
  simp only [junkMat, encLoc, Pi.smul_apply, smul_eq_mul, delta0, Matrix.smul_apply]
  by_cases h : ∀ a, y (.inr a) = 0
  · have h' : y ∘ Function.Embedding.inr = 0 := funext h
    rw [ite_eq_left h', ite_eq_left (fun a => by simp [Finset.piecewise]), ite_eq_left h]
    have hz : ∀ j b, Finset.piecewise (univ.map (Function.Embedding.inr
        : Anc ↪ Fin n × B ⊕ Anc)) 0 y
        (.inl (j, b)) = y (.inl (j, b)) := fun j b => by simp [Finset.piecewise]
    simp only [hz, mul_one]
  · have h' : y ∘ Function.Embedding.inr ≠ 0 := fun e => h fun a => congrFun e a
    rw [ite_eq_right h', ite_eq_right h]
    simp

end FTQCLean.Tower.Tableau
