/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.MagicTwirl
import FTQCLean.Codes.Quantum.Small
import FTQCLean.Quantum.Code.Equivalence
import FTQCSkel.Quantum.Code.FourQubitProduct

/-!
# Every `((4, 4, 2))` code is the `[[4, 2, 2]]` code up to single-qubit unitaries

Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Section 8.2.2, p. 134, states that the five-qubit code is unique up to single-qubit unitaries.
The proof for general codes uses the classification of the `((4, 4, 2))` codes (E. M. Rains,
*Quantum codes of minimum distance two*, IEEE Trans. Inform. Theory 45 (1999)), which this file
completes from `Code442.exists_maxEntangled_span`: an orthonormal basis of maximally entangled
two-qubit vectors is carried to the four Bell vectors, up to scalars, by a unitary on each
qubit, and the span of the four products of a Bell vector with itself is the code space of the
`[[4, 2, 2]]` code of Section 5.1.

The file also determines the products of one-qubit reflections that fix the `[[4, 2, 2]]`
code: only `± X⊗X⊗X⊗X`, `± Y⊗Y⊗Y⊗Y`, `± Z⊗Z⊗Z⊗Z` with the signs distributed over the factors.
This is what makes the one-qubit frames of the slices of a `((5, 2, 3))` code rigid.

## Main definitions

* `Code442.bell`: the four Bell vectors `|00⟩ ± |11⟩`, `|01⟩ ± |10⟩` (not normalized).
* `Code442.pauliMat`: the Pauli matrices `X`, `Y`, `Z` indexed by `Fin 3`.
* `Code442.IsReflection M`: `M` is a Hermitian `2 × 2` matrix of trace zero and square one.

## Main statements

* `Code442.exists_localUnitary_bell`: the Bell lemma.
* `Code442.span_pairProd_bell`: the span of `bell s ⊗ bell s` is the `[[4, 2, 2]]` code space.
* `Code442.exists_localUnitary_eq_code422`: every `((4, 4, 2))` code is the `[[4, 2, 2]]` code
  up to a unitary on each qubit.
* `Code442.eq_pauliMat_of_fix_code422`: the product reflections fixing the `[[4, 2, 2]]` code.
-/

open Matrix Module MagicTwirl

namespace Code442

/-- **The four Bell vectors** `|00⟩ + |11⟩`, `|00⟩ - |11⟩`, `|01⟩ + |10⟩`, `|01⟩ - |10⟩`,
not normalized. -/
def bell : Fin 4 → (Fin 2 → F2) → ℂ
  | 0 => fun x => if x 0 = x 1 then 1 else 0
  | 1 => fun x => if x 0 = x 1 then (-1) ^ (x 0).val else 0
  | 2 => fun x => if x 0 = x 1 then 0 else 1
  | 3 => fun x => if x 0 = x 1 then 0 else (-1) ^ (x 0).val

/-- The Pauli matrices `X`, `Y`, `Z`, in this order. -/
noncomputable def pauliMat : Fin 3 → Matrix F2 F2 ℂ :=
  ![sigmaX, sigmaY, sigmaZ]

/-- **A one-qubit reflection**: a Hermitian matrix of trace zero and square one, that is,
`n_x X + n_y Y + n_z Z` for a real unit vector `n`. -/
def IsReflection (M : Matrix F2 F2 ℂ) : Prop :=
  M.IsHermitian ∧ M.trace = 0 ∧ M * M = 1

-- SKEL unit=g08.code442_unique size=S route=split the sum over `Fin 4 → F2` along the pairs
/-- A product of four one-qubit matrices acts on a product of two pairs through its two
halves. -/
theorem piKron_mulVec_pairProd (W : Fin 4 → Matrix F2 F2 ℂ) (β γ : (Fin 2 → F2) → ℂ) :
    piKron W *ᵥ pairProd β γ =
      pairProd (piKron ![W 0, W 1] *ᵥ β) (piKron ![W 2, W 3] *ᵥ γ) := by
  sorry

-- SKEL unit=g08.code442_unique size=L route=`√2 B_s B_0⁻¹` traceless unitaries, diagonalize one
/-- **The Bell lemma.** Four pairwise orthogonal maximally entangled two-qubit vectors are
carried to the four Bell vectors, in the given order and up to nonzero scalars, by a unitary on
each of the two qubits. -/
theorem exists_localUnitary_bell (β : Fin 4 → (Fin 2 → F2) → ℂ)
    (hβ : ∀ s, IsMaxEntangled (β s)) (horth : ∀ s t, s ≠ t → star (β s) ⬝ᵥ β t = 0) :
    ∃ U : Fin 2 → Matrix F2 F2 ℂ, (∀ i, U i ∈ Matrix.unitaryGroup F2 ℂ) ∧
      ∀ s, ∃ c : ℂ, c ≠ 0 ∧ piKron U *ᵥ β s = c • bell s := by
  sorry

-- SKEL unit=g08.code442_unique size=M route=four orthogonal vectors fixed by `X⊗4` and `Z⊗4`
/-- The four products of a Bell vector with itself span the code space of the `[[4, 2, 2]]`
code, the space fixed by `X⊗X⊗X⊗X` and `Z⊗Z⊗Z⊗Z`. -/
theorem span_pairProd_bell :
    Submodule.span ℂ (Set.range fun s => pairProd (bell s) (bell s)) =
      Code422.code.codeSpace := by
  sorry

-- SKEL unit=g08.code442_unique size=S route=Bell lemma on both pairs of `exists_maxEntangled_span`
/-- **Every `((4, 4, 2))` code is the `[[4, 2, 2]]` code up to a unitary on each qubit** (Rains
1999; the step of the uniqueness of the five-qubit code, Gottesman, Section 8.2.2, that
concerns the slices at one qubit). -/
theorem exists_localUnitary_eq_code422 (C : QCode (Fin 4 → F2))
    (h : QCode.HasParams (X := fun _ : Fin 4 => F2) C 4 2) :
    ∃ U : Fin 4 → Matrix F2 F2 ℂ, (∀ i, U i ∈ Matrix.unitaryGroup F2 ℂ) ∧
      QCode.localUnitary U C = Code422.code.codeSpace := by
  sorry

-- SKEL unit=g08.code442_unique size=S route=`X⊗4`, `Z⊗4` and their product lie in the stabilizer
/-- Each of `X⊗X⊗X⊗X`, `Y⊗Y⊗Y⊗Y`, `Z⊗Z⊗Z⊗Z` fixes the code space of the `[[4, 2, 2]]`
code. -/
theorem piKron_pauliMat_mulVec_of_mem_code422 (i : Fin 3) {ψ : (Fin 4 → F2) → ℂ}
    (hψ : ψ ∈ Code422.code.codeSpace) : piKron (fun _ : Fin 4 => pauliMat i) *ᵥ ψ = ψ := by
  sorry

-- SKEL unit=g08.code442_unique size=M route=`tr (H Π) = 4` and `SteaneTransversal.amgm_four`
/-- **The product reflections that fix the `[[4, 2, 2]]` code.** If a product of four one-qubit
reflections fixes every vector of the code space, then all four are, up to signs, the same
Pauli matrix. -/
theorem eq_pauliMat_of_fix_code422 (r : Fin 4 → Matrix F2 F2 ℂ) (hr : ∀ q, IsReflection (r q))
    (hfix : ∀ ψ ∈ Code422.code.codeSpace, piKron r *ᵥ ψ = ψ) :
    ∃ i : Fin 3, ∀ q, r q = pauliMat i ∨ r q = -pauliMat i := by
  sorry

end Code442
