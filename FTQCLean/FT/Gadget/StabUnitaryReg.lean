/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Gadget.UnitaryReg

/-!
# The unitary decoder of a stabilizer code

For a stabilizer code with a frame `F` and an encoded zero state `z`, the register of one block
`F.codeReg z` (the error spaces `StabCode.errorSpace` and the ideal decoder
`StabCode.Frame.decodeKraus`) has a unitary decoder: the adjoint of the unitary
`StabCode.Frame.embed` from logical and syndrome coordinates to the block. Its blocks of rows are
the Kraus operators of the ideal decoder (`StabCode.Frame.decodeKraus_eq_submatrix`), and in its
coordinates the code states with at most `r` errors are those whose syndrome lies in the range of
the diagonal projector `Pauli.syndromeFilter F.gen r` (`StabCode.Frame.projMatrix_errorSpace`).
This is the structure `FT.UnitaryReg` required by the level reduction of
`FTQCLean.FT.Gadget.EncodedChain`.

Source: R. Trivedi, NAT3045 lecture notes (2026), Part 3, §1.3 (the unitary decoder, mapping the
stabilizers to `Z` on the syndrome qubits); D. Gottesman, *Surviving as a Quantum Computer in a
Classical World*, Definitions 10.7 and 10.8.

## Main definitions

* `StabCode.Frame.unitaryReg`: the register of one block of a stabilizer code with its unitary
  decoder.

## Main statements

* `Pauli.conjTranspose_syndromeFilter`, `Pauli.syndromeFilter_mul_self`: the filter is an
  orthogonal projector.
* `StabCode.Frame.mem_errorSpace_iff`: the code states with at most `r` errors in decoded
  coordinates.
-/

open Matrix
open scoped Kronecker

namespace Pauli

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

omit [DecidableEq κ] in
/-- The filter is Hermitian (Gottesman, Definition 10.7, p. 166). -/
theorem conjTranspose_syndromeFilter (M : κ → Pauli ι) (r : ℕ) :
    (syndromeFilter M r)ᴴ = syndromeFilter M r := by
  classical
  rw [syndromeFilter, diagonal_conjTranspose]
  congr 1
  funext s
  simp only [Pi.star_apply]
  split_ifs <;> simp

/-- The filter is idempotent (Gottesman, Definition 10.7, p. 166). -/
theorem syndromeFilter_mul_self (M : κ → Pauli ι) (r : ℕ) :
    syndromeFilter M r * syndromeFilter M r = syndromeFilter M r := by
  classical
  rw [syndromeFilter, diagonal_mul_diagonal]
  congr 1
  funext s
  split_ifs <;> simp

end Pauli

namespace StabCode.Frame

open Pauli FT

variable {ι lam κ : Type} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam] [Fintype κ]
  [DecidableEq κ] {S : StabCode ι} (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState)

/-- **The code states with at most `r` errors in decoded coordinates** (Gottesman, Definition
10.7, p. 166): a state has at most `r` errors exactly when its image under the decoding unitary
`embedᴴ` is fixed by `1 ⊗ syndromeFilter`. -/
theorem mem_errorSpace_iff (r : ℕ) (x : (ι → F2) → ℂ) :
    x ∈ S.errorSpace r ↔
      ((1 : Matrix (lam → F2) (lam → F2) ℂ) ⊗ₖ syndromeFilter F.gen r) *ᵥ ((F.embed z)ᴴ *ᵥ x) =
        (F.embed z)ᴴ *ᵥ x := by
  have hP := F.projMatrix_errorSpace z r
  constructor
  · intro hx
    have h := (S.errorSpace r).projMatrix_mulVec_of_mem hx
    rw [hP] at h
    have h' := congrArg ((F.embed z)ᴴ *ᵥ ·) h
    simp only [mulVec_mulVec, ← Matrix.mul_assoc, F.conjTranspose_embed_mul_embed z,
      Matrix.one_mul] at h'
    simpa only [← mulVec_mulVec] using h'
  · intro hx
    have h := (S.errorSpace r).projMatrix_mulVec_mem x
    rwa [hP, ← mulVec_mulVec, ← mulVec_mulVec, hx, mulVec_mulVec, F.embed_mul_conjTranspose z,
      one_mulVec] at h

/-- **The unitary decoder of a stabilizer code** (Trivedi, NAT3045 (2026), Part 3, §1.3; Gottesman,
Definitions 10.7 and 10.8): the register `F.codeReg z` of one block with the decoding unitary
`embedᴴ`, whose blocks of rows are the Kraus operators of the ideal decoder, and the filters
`syndromeFilter F.gen r` onto the syndromes of the errors of weight at most `r`. -/
noncomputable def unitaryReg : UnitaryReg (ι → F2) (lam → F2) (κ → F2) Unit where
  toCodeReg := F.codeReg z
  ud := (F.embed z)ᴴ
  ud_mul_conjTranspose := by
    rw [conjTranspose_conjTranspose]
    exact F.conjTranspose_embed_mul_embed z
  conjTranspose_mul_ud := by
    rw [conjTranspose_conjTranspose]
    exact F.embed_mul_conjTranspose z
  dec_eq k := F.decodeKraus_eq_submatrix z k
  filt σ := syndromeFilter F.gen (σ ())
  conjTranspose_filt σ := conjTranspose_syndromeFilter _ _
  filt_mul_filt σ := syndromeFilter_mul_self _ _
  mem_err_iff σ x := F.mem_errorSpace_iff z (σ ()) x

@[simp]
theorem unitaryReg_toCodeReg : (F.unitaryReg z).toCodeReg = F.codeReg z := rfl

@[simp]
theorem unitaryReg_ud : (F.unitaryReg z).ud = (F.embed z)ᴴ := rfl

@[simp]
theorem unitaryReg_filt (σ : Unit → ℕ) :
    (F.unitaryReg z).filt σ = syndromeFilter F.gen (σ ()) := rfl

end StabCode.Frame
