/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.Stabilizer.Hilbert.CodeSpace
import FTQCSkel.Stabilizer.Syndrome
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.Order.CompleteLattice.Basic

/-!
# Syndrome sectors

For a family `M : κ → Pauli ι` and a vector `s` of `F2 ^ κ` the *syndrome space* is the space of
the states on which `M i` acts as the sign `(-1) ^ s i` for every `i`. The syndrome space of `0`
is the space fixed by the family. A Pauli operator `E` maps the syndrome space of `s` onto that
of `s + syndrome M E`. For commuting Hermitian operators the syndrome spaces are pairwise
orthogonal and span the whole space; when `M` is a basis of a stabilizer `S` each of them has
the dimension of the code space, and the syndrome space of `syndrome M E` is the code space of
the conjugate stabilizer `S.conj E`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 7 May
2024), Section 3.3 (eqs. (3.15)-(3.16)), p. 49, Section 3.4.1 (the decomposition of the Hilbert
space by error syndromes), p. 52, and Proposition 3.10, p. 53.

## Main definitions

* `Pauli.syndromeSpace M s`: the simultaneous eigenspace of the family `M` with signs `s`.

## Main statements

* `Pauli.map_syndromeSpace`: a Pauli operator shifts the syndrome spaces by its syndrome.
* `Pauli.iSup_syndromeSpace`, `Pauli.iSupIndep_syndromeSpace`,
  `Pauli.star_dotProduct_eq_zero_of_mem_syndromeSpace`: the orthogonal decomposition of the
  whole space.
* `StabCode.codeSpace_conj`: the code space of `S.conj E` is the image of the code space of
  `S` under `E`.
* `StabCode.IsBasis.finrank_syndromeSpace`: every syndrome space has dimension `2 ^ k`.
* `StabCode.forall_mulVec_eq_iff`: two Pauli operators act in the same way on the code space
  exactly when they differ by an element of the stabilizer (Proposition 3.10).
-/

open Matrix Module

namespace Pauli

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- The syndrome space of `s` for the family `M`: the states on which each `M i` acts as the
sign `(-1) ^ s i` (Gottesman, Section 3.4.1, p. 52). -/
def syndromeSpace (M : κ → Pauli ι) (s : κ → F2) : QCode (ι → F2) where
  carrier := {ψ | ∀ i, toMatrix (M i) *ᵥ ψ = (-1 : ℂ) ^ (s i).val • ψ}
  add_mem' := by
    intro a b ha hb i
    rw [Matrix.mulVec_add, ha i, hb i, smul_add]
  zero_mem' := fun i => by rw [Matrix.mulVec_zero, smul_zero]
  smul_mem' := by
    intro c a ha i
    rw [Matrix.mulVec_smul, ha i, smul_comm]

theorem mem_syndromeSpace {M : κ → Pauli ι} {s : κ → F2} {ψ : (ι → F2) → ℂ} :
    ψ ∈ syndromeSpace M s ↔ ∀ i, toMatrix (M i) *ᵥ ψ = (-1 : ℂ) ^ (s i).val • ψ :=
  Iff.rfl

/-- The syndrome space of zero is the space fixed by the family. -/
theorem syndromeSpace_zero (M : κ → Pauli ι) : syndromeSpace M 0 = fixedSpace (Set.range M) := by
  ext ψ
  rw [mem_syndromeSpace, mem_fixedSpace, Set.forall_mem_range]
  refine forall_congr' fun i => ?_
  rw [Pi.zero_apply, ZMod.val_zero, pow_zero, one_smul]

-- SKEL unit=stab.sectors size=S route=`toMatrix (M i) * toMatrix E` is
--   `(-1) ^ (syndrome M E i).val` times `toMatrix E * toMatrix (M i)` (`toMatrix_mul_eq_iff`,
--   `toMatrix_mul_eq_neg_iff`, or `GenPauli.toMatrix_mul_comm` with `phaseChar_toPhase`); the
--   signs multiply as the elements of `F2` add
/-- A Pauli operator `E` maps the syndrome space of `s` into that of `s + syndrome M E`
(Gottesman, eqs. (3.15)-(3.16), p. 49). -/
theorem toMatrix_mulVec_mem_syndromeSpace {M : κ → Pauli ι} {s : κ → F2} (E : Pauli ι)
    {ψ : (ι → F2) → ℂ} (hψ : ψ ∈ syndromeSpace M s) :
    toMatrix E *ᵥ ψ ∈ syndromeSpace M (s + syndrome M E) := by
  sorry

-- SKEL unit=stab.sectors size=S route=`toMatrix_mulVec_mem_syndromeSpace` for `E` and for
--   `E⁻¹`, whose syndrome is the same, and `toMatrix E * toMatrix E⁻¹ = 1`
/-- A Pauli operator `E` maps the syndrome space of `s` onto that of `s + syndrome M E`
(Gottesman, eqs. (3.15)-(3.16), p. 49). -/
theorem map_syndromeSpace (M : κ → Pauli ι) (s : κ → F2) (E : Pauli ι) :
    (syndromeSpace M s).map (toMatrix E).mulVecLin = syndromeSpace M (s + syndrome M E) := by
  sorry

-- SKEL unit=stab.sectors size=S route=at an index `i` with `s i ≠ s' i` the Hermitian matrix
--   `toMatrix (M i)` has eigenvalues `1` and `-1` on `ψ` and `φ`; move it across the product
--   with `Matrix.star_mulVec` and `conjTranspose_toMatrix`
/-- Syndrome spaces of different syndromes for Hermitian operators are orthogonal
(Gottesman, Section 3.4.1, p. 52). -/
theorem star_dotProduct_eq_zero_of_mem_syndromeSpace {M : κ → Pauli ι}
    (hH : ∀ i, (M i).IsHermitian) {s s' : κ → F2} (h : s ≠ s') {ψ φ : (ι → F2) → ℂ}
    (hψ : ψ ∈ syndromeSpace M s) (hφ : φ ∈ syndromeSpace M s') : star ψ ⬝ᵥ φ = 0 := by
  sorry

-- SKEL unit=stab.sectors size=M route=a finite sum `∑ s, ψ s = 0` with `ψ s` in the syndrome
--   space of `s`: applying `(1 + (-1) ^ (t i).val • toMatrix (M i)) / 2` for all `i` kills the
--   terms with `s ≠ t`; or induct on a finite set of syndromes separating one index at a time
/-- The syndrome spaces of a family are independent (Gottesman, Section 3.4.1, p. 52). -/
theorem iSupIndep_syndromeSpace (M : κ → Pauli ι) : iSupIndep (syndromeSpace M) := by
  sorry

-- SKEL unit=stab.sectors size=M route=the matrices `(1 + (-1) ^ (s i).val • toMatrix (M i)) / 2`
--   are commuting idempotents; expanding `1 = ∏ i, (p i 0 + p i 1)` over the finite type `κ`
--   writes every state as a sum of states in the syndrome spaces
/-- The syndrome spaces of a finite family of commuting Hermitian Pauli operators span the
whole space (Gottesman, Section 3.4.1, p. 52). -/
theorem iSup_syndromeSpace [Finite κ] {M : κ → Pauli ι} (hH : ∀ i, (M i).IsHermitian)
    (hc : ∀ i j, Commute (M i) (M j)) : ⨆ s, syndromeSpace M s = ⊤ := by
  sorry

end Pauli

namespace StabCode

open Pauli

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] {S : StabCode ι}

/-- The syndrome space of zero for generators of a stabilizer is its code space. -/
theorem IsGeneratedBy.syndromeSpace_zero {M : κ → Pauli ι} (h : S.IsGeneratedBy M) :
    syndromeSpace M 0 = S.codeSpace := by
  rw [Pauli.syndromeSpace_zero, h.codeSpace_eq]

-- SKEL unit=stab.sectors size=S route=`mem_conj`: `P ∈ S.conj E` means `P = E * Q * E⁻¹` with
--   `Q ∈ S`, and `toMatrix (E * Q * E⁻¹) *ᵥ (toMatrix E *ᵥ ψ) = toMatrix E *ᵥ (toMatrix Q *ᵥ ψ)`;
--   the other inclusion with `E⁻¹`
/-- The code space of the conjugate `S.conj E` is the image of the code space of `S` under `E`
(Gottesman, eqs. (3.15)-(3.16), p. 49). -/
theorem codeSpace_conj (E : Pauli ι) (S : StabCode ι) :
    (S.conj E).codeSpace = S.codeSpace.map (toMatrix E).mulVecLin := by
  sorry

/-- The elements of the normalizer map the code space onto itself. -/
theorem map_codeSpace_of_mem_normalizer {N : Pauli ι} (hN : N ∈ S.normalizer) :
    S.codeSpace.map (toMatrix N).mulVecLin = S.codeSpace := by
  rw [← codeSpace_conj, conj_eq_self_iff.2 hN]

/-- The elements of the normalizer preserve the code space. -/
theorem toMatrix_mulVec_mem_codeSpace {N : Pauli ι} (hN : N ∈ S.normalizer)
    {ψ : (ι → F2) → ℂ} (hψ : ψ ∈ S.codeSpace) : toMatrix N *ᵥ ψ ∈ S.codeSpace := by
  rw [← map_codeSpace_of_mem_normalizer hN]
  exact Submodule.mem_map_of_mem hψ

/-- The syndrome space of the syndrome of `E` is the code space of the conjugate `S.conj E`. -/
theorem IsGeneratedBy.syndromeSpace_syndrome {M : κ → Pauli ι} (h : S.IsGeneratedBy M)
    (E : Pauli ι) : syndromeSpace M (syndrome M E) = (S.conj E).codeSpace := by
  rw [codeSpace_conj, ← h.syndromeSpace_zero, map_syndromeSpace, zero_add]

/-- For a basis of a stabilizer every syndrome space has the dimension `2 ^ k` of the code
space (Gottesman, Section 3.4.1, p. 52). -/
theorem IsBasis.finrank_syndromeSpace {M : κ → Pauli ι} (h : S.IsBasis M) (s : κ → F2) :
    finrank ℂ (syndromeSpace M s) = 2 ^ S.numLogical := by
  obtain ⟨E, rfl⟩ := h.exists_syndrome_eq s
  rw [h.isGeneratedBy.syndromeSpace_syndrome, finrank_codeSpace, numLogical_conj]

-- SKEL unit=stab.sectors size=S route=`P⁻¹ * Q` fixes the code space pointwise exactly when
--   the two actions agree (`toMatrix P⁻¹ * toMatrix P = 1`); `pauliStabilizer_codeSpace`
/-- Two Pauli operators act in the same way on the code space exactly when they differ by an
element of the stabilizer
(Gottesman, Proposition 3.10, p. 53; the operators need not be in the normalizer). -/
theorem forall_mulVec_eq_iff {P Q : Pauli ι} :
    (∀ ψ ∈ S.codeSpace, toMatrix P *ᵥ ψ = toMatrix Q *ᵥ ψ) ↔ P⁻¹ * Q ∈ S := by
  sorry

end StabCode
