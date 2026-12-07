/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Frame
import FTQCLean.Stabilizer.Hilbert.Encoder
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# The decomposition of the physical space by logical state and syndrome

A frame of a stabilizer `S` (a logical frame, a basis of `S` and coset representatives `dec s`
of the syndromes) and an encoded zero state give a unitary `embed` from
`(logical configurations) × (syndromes)` to the physical space: the basis state `(x, s)` is
sent to `dec s` applied to the encoded basis state `x`. In these coordinates a Pauli operator
`E` becomes the matrix `decodedMatrix E`, which moves the syndrome `s` to `s + syndrome E` and
applies the logical operator `logicalAction E s`. The generators of the stabilizer become `Z`
on the syndrome coordinates, and a logical operator becomes the operator it represents on the
logical coordinates, up to a sign that depends on the syndrome.

What is constructed from which choice: `decodedMatrix` from the frame alone (it does not depend
on the encoded zero state); `embed` from the frame and the encoded zero state. A different
encoded zero state multiplies `embed` by a phase.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 7 May
2024), Section 3.4.1 (p. 52) and Section 3.4.2 (pp. 53-54); the decomposition is the one used
for the ideal decoder of Definition 10.8, p. 167.

## Main definitions

* `StabCode.Frame.decodedMatrix`: a Pauli operator in logical and syndrome coordinates.
* `StabCode.Frame.embed`: the unitary from logical and syndrome coordinates to the block.

## Main statements

* `StabCode.Frame.decodedMatrix_gen`: generators act as `Z` on the syndrome coordinates.
* `StabCode.Frame.decodedMatrix_toHom`: logical operators act on the logical coordinates.
* `StabCode.Frame.decodedMatrix_mul`: passing to the coordinates is multiplicative.
* `StabCode.Frame.conjTranspose_embed_mul_embed`, `StabCode.Frame.embed_mul_conjTranspose`:
  `embed` is unitary.
* `StabCode.Frame.toMatrix_mul_embed`: the action of a Pauli operator in the coordinates.
-/

open Matrix Module
open scoped Kronecker

namespace StabCode

open Pauli

namespace Frame

/-! ### Pauli operators in logical and syndrome coordinates -/

section DecodedMatrix

variable {ι lam κ : Type*} [Fintype ι] [Fintype lam] [DecidableEq lam] [Fintype κ]
  {S : StabCode ι} (F : S.Frame lam κ)

/-- The matrix of the Pauli operator `E` in logical and syndrome coordinates: it sends the
syndrome `s` to `s + syndrome E` and applies the logical Pauli operator `logicalAction E s` to
the logical qubits. It does not depend on an encoded zero state. -/
noncomputable def decodedMatrix (E : Pauli ι) :
    Matrix ((lam → F2) × (κ → F2)) ((lam → F2) × (κ → F2)) ℂ :=
  Matrix.of fun ys xs =>
    if ys.2 = xs.2 + F.syndrome E then toMatrix (F.logicalAction E xs.2) ys.1 xs.1 else 0

theorem decodedMatrix_apply (E : Pauli ι) (ys xs : (lam → F2) × (κ → F2)) :
    F.decodedMatrix E ys xs =
      if ys.2 = xs.2 + F.syndrome E then toMatrix (F.logicalAction E xs.2) ys.1 xs.1 else 0 :=
  rfl

/-- The coset representative `dec s` sends the encoded state `x` with syndrome zero to the
state `x` with syndrome `s` (Gottesman, Section 3.4.2, p. 54). -/
theorem decodedMatrix_dec_apply_zero (s : κ → F2) (ys : (lam → F2) × (κ → F2))
    (x : lam → F2) :
    F.decodedMatrix (F.dec s) ys (x, 0) = if ys = (x, s) then 1 else 0 := by
  simp only [decodedMatrix_apply, zero_add, Frame.syndrome, F.syndrome_dec, F.logicalAction_dec,
    map_one, Matrix.one_apply]
  rcases ys with ⟨y, t⟩
  by_cases h1 : y = x <;> by_cases h2 : t = s <;> simp [h1, h2]

/-- In logical and syndrome coordinates a logical operator is the Pauli operator it represents
on the logical qubits, with a sign that depends on the syndrome: the sign with which the
logical operator commutes with the coset representative (Gottesman, Section 3.4.2, pp. 53-54). -/
theorem decodedMatrix_toHom (P : Pauli lam) :
    F.decodedMatrix (F.toHom P) = toMatrix P ⊗ₖ Matrix.diagonal fun s : κ → F2 =>
      (-1 : ℂ) ^ (Symp.form (F.toHom P).toSymp (F.dec s).toSymp).val := by
  have hs : F.syndrome (F.toHom P) = 0 :=
    F.isBasis.isGeneratedBy.syndrome_eq_zero_iff.2 (F.toHom_mem_normalizer P)
  ext ⟨y, t⟩ ⟨x, s⟩
  simp only [decodedMatrix_apply, hs, add_zero, F.logicalAction_toHom, map_mul, toMatrix_scalar,
    ← phaseChar_apply, phaseChar_toPhase, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply,
    smul_eq_mul, Matrix.kroneckerMap_apply, Matrix.diagonal_apply]
  split_ifs with h
  · rw [h, mul_comm]
  · rw [mul_zero]

variable [DecidableEq κ]

/-- In logical and syndrome coordinates the `i`-th generator of the stabilizer is the operator
`Z` on the `i`-th syndrome coordinate (Gottesman, Definition 3.10, p. 52). -/
theorem decodedMatrix_gen (i : κ) :
    F.decodedMatrix (F.gen i) =
      (1 : Matrix (lam → F2) (lam → F2) ℂ) ⊗ₖ toMatrix (Z i : Pauli κ) := by
  have hmem : F.gen i ∈ S := F.isBasis.isGeneratedBy.mem i
  have hs : F.syndrome (F.gen i) = 0 :=
    F.isBasis.isGeneratedBy.syndrome_eq_zero_iff.2 (S.mem_normalizer_of_mem hmem)
  ext ⟨y, t⟩ ⟨x, s⟩
  simp only [decodedMatrix_apply, hs, add_zero, F.logicalAction_of_mem hmem,
    ← Pauli.syndrome_apply, F.syndrome_dec, toMatrix_scalar, ← phaseChar_apply,
    phaseChar_toPhase, Matrix.smul_apply, smul_eq_mul, Matrix.kroneckerMap_apply,
    toMatrix_Z_apply]
  split_ifs
  · rw [mul_comm]
  · rw [mul_zero]

/-- Passing to logical and syndrome coordinates is multiplicative
(Gottesman, Section 3.4.1, p. 52). -/
theorem decodedMatrix_mul (E E' : Pauli ι) :
    F.decodedMatrix (E * E') = F.decodedMatrix E * F.decodedMatrix E' := by
  ext ⟨y, t⟩ ⟨x, s⟩
  have hs : s + F.syndrome (E * E') = s + F.syndrome E' + F.syndrome E := by
    simp only [syndrome, syndrome_mul]
    abel
  rw [decodedMatrix_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [decodedMatrix_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, hs]
  by_cases ht : t = s + F.syndrome E' + F.syndrome E
  · simp only [ht, ↓reduceIte, F.logicalAction_mul, map_mul, Matrix.mul_apply]
  · simp [ht]

end DecodedMatrix

/-! ### The unitary from logical and syndrome coordinates -/

section Embed

variable {ι lam κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]
  {S : StabCode ι} (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState)

/-- The map from logical and syndrome coordinates to the physical space: its column at
`(x, s)` is the coset representative `dec s` applied to the encoded basis state `x`. Its
adjoint is the decoding unitary (Gottesman, Definition 10.8, p. 167). -/
noncomputable def embed : Matrix (ι → F2) ((lam → F2) × (κ → F2)) ℂ :=
  Matrix.of fun c xs => (toMatrix (F.dec xs.2) *ᵥ (toMatrix (F.toHom (ofX xs.1)) *ᵥ z.vec)) c

theorem embed_apply (c : ι → F2) (xs : (lam → F2) × (κ → F2)) :
    F.embed z c xs = (toMatrix (F.dec xs.2) *ᵥ (toMatrix (F.toHom (ofX xs.1)) *ᵥ z.vec)) c :=
  rfl

/-- On the syndrome zero the map `embed` is the encoder (Gottesman, Definition 10.8, p. 167). -/
theorem embed_submatrix_zero :
    (F.embed z).submatrix id (fun x : lam → F2 => (x, (0 : κ → F2))) =
      F.encoderMatrix z := by
  ext c x
  simp [embed_apply, F.dec_zero, LogicalFrame.encoderMatrix]

variable [Fintype κ]

/-- The columns of `embed` are orthonormal (Gottesman, Section 3.4.1, p. 52). -/
theorem conjTranspose_embed_mul_embed : (F.embed z)ᴴ * F.embed z = 1 := by
  ext ⟨x, s⟩ ⟨y, t⟩
  have hdot : ((F.embed z)ᴴ * F.embed z) (x, s) (y, t) =
      star (toMatrix (F.dec s) *ᵥ (toMatrix (F.toHom (ofX x)) *ᵥ z.vec)) ⬝ᵥ
        (toMatrix (F.dec t) *ᵥ (toMatrix (F.toHom (ofX y)) *ᵥ z.vec)) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, embed_apply, dotProduct, Pi.star_apply]
  rw [hdot, Matrix.one_apply]
  by_cases hst : s = t
  · subst hst
    have hunit : (toMatrix (F.dec s))ᴴ * toMatrix (F.dec s) = 1 := by
      rw [conjTranspose_toMatrix, ← map_mul, inv_mul_cancel, map_one]
    rw [Matrix.star_mulVec_dotProduct_mulVec_of_isometry hunit]
    have henc : star (toMatrix (F.toHom (ofX x)) *ᵥ z.vec) ⬝ᵥ
        (toMatrix (F.toHom (ofX y)) *ᵥ z.vec) =
        ((F.encoderMatrix z)ᴴ * F.encoderMatrix z) x y := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, LogicalFrame.encoderMatrix,
        Matrix.of_apply, dotProduct, Pi.star_apply]
    rw [henc, F.conjTranspose_encoderMatrix_mul_self z, Matrix.one_apply]
    simp
  · have hmem : ∀ (a : lam → F2) (u : κ → F2),
        toMatrix (F.dec u) *ᵥ (toMatrix (F.toHom (ofX a)) *ᵥ z.vec) ∈
          Pauli.syndromeSpace F.gen u := by
      intro a u
      have h0 : toMatrix (F.toHom (ofX a)) *ᵥ z.vec ∈ Pauli.syndromeSpace F.gen 0 := by
        rw [F.isBasis.isGeneratedBy.syndromeSpace_zero]
        exact StabCode.toMatrix_mulVec_mem_codeSpace (F.toHom_mem_normalizer (ofX a))
          z.mem_codeSpace
      have hu := Pauli.toMatrix_mulVec_mem_syndromeSpace (F.dec u) h0
      rwa [zero_add, F.syndrome_dec] at hu
    rw [Pauli.star_dotProduct_eq_zero_of_mem_syndromeSpace F.isBasis.isGeneratedBy.isHermitian hst
      (hmem x s) (hmem y t)]
    simp [hst]

variable [DecidableEq κ]

/-- The map `embed` is onto: together with `conjTranspose_embed_mul_embed` it is unitary
(Gottesman, Section 3.4.1, p. 52). -/
theorem embed_mul_conjTranspose : F.embed z * (F.embed z)ᴴ = 1 := by
  have hcard : Fintype.card (ι → F2) = Fintype.card ((lam → F2) × (κ → F2)) := by
    simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, ← pow_add, F.card_eq]
    rw [add_comm, F.isBasis.card_add_numLogical]
  exact (Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq hcard)).2
    (F.conjTranspose_embed_mul_embed z)

/-- In logical and syndrome coordinates the Pauli operator `E` is `decodedMatrix E`: it shifts
the syndrome by the syndrome of `E` and acts on the logical qubits by a Pauli operator that
depends on the syndrome (Gottesman, Section 3.4, pp. 52-54). -/
theorem toMatrix_mul_embed (E : Pauli ι) :
    toMatrix E * F.embed z = F.embed z * F.decodedMatrix E := by
  have hembed : ∀ (t : κ → F2) (c : ι → F2) (y : lam → F2),
      F.embed z c (y, t) = (toMatrix (F.dec t) * F.encoderMatrix z) c y := fun _ _ _ => rfl
  ext c ⟨x, s⟩
  calc (toMatrix E * F.embed z) c (x, s)
      = ∑ c', toMatrix E c c' * (toMatrix (F.dec s) * F.encoderMatrix z) c' x := by
        simp only [Matrix.mul_apply, hembed]
    _ = (toMatrix E * (toMatrix (F.dec s) * F.encoderMatrix z)) c x := by
        rw [Matrix.mul_apply]
    _ = (toMatrix (E * F.dec s) * F.encoderMatrix z) c x := by
        rw [← Matrix.mul_assoc, ← map_mul]
    _ = (toMatrix (F.dec (s + F.syndrome E)) *
          (toMatrix (F.transition E s : Pauli ι) * F.encoderMatrix z)) c x := by
        rw [F.mul_dec E s, map_mul, Matrix.mul_assoc]
    _ = (toMatrix (F.dec (s + F.syndrome E)) * F.encoderMatrix z *
          toMatrix (F.logicalAction E s)) c x := by
        rw [F.toMatrix_mul_encoderMatrix z (F.transition E s), Matrix.mul_assoc]
        rfl
    _ = ∑ y, F.embed z c (y, s + F.syndrome E) * toMatrix (F.logicalAction E s) y x := by
        simp only [Matrix.mul_apply, hembed]
    _ = (F.embed z * F.decodedMatrix E) c (x, s) := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        simp only [decodedMatrix_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte]

omit [DecidableEq κ] in
/-- The Pauli operator `E` conjugated into logical and syndrome coordinates. -/
theorem conjTranspose_embed_mul_toMatrix_mul_embed (E : Pauli ι) :
    (F.embed z)ᴴ * toMatrix E * F.embed z = F.decodedMatrix E := by
  classical
  rw [Matrix.mul_assoc, F.toMatrix_mul_embed z, ← Matrix.mul_assoc,
    F.conjTranspose_embed_mul_embed z, Matrix.one_mul]

end Embed

end Frame

end StabCode
