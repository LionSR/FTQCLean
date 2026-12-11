/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.Quantum.Code.FourQubitCommuting

/-!
# A `((4, 4, 2))` code is spanned by four products of maximally entangled pairs

Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Section 8.2.2, p. 134, states that the five-qubit code is unique up to single-qubit unitaries.
The proof for general codes goes through the classification of the `((4, 4, 2))` codes
(E. M. Rains, *Quantum codes of minimum distance two*, IEEE Trans. Inform. Theory 45 (1999)):
the slices of a `((5, 2, 3))` code at one qubit form such a code. For the cut of the four
qubits into the pairs `{0, 1}` and `{2, 3}`, the projector of a `((4, 4, 2))` code is
`¼ ∑_u σ_u ⊗ T_u`, the sum over the two-qubit Pauli labels, with `T_0 = 1` and `T_u` Hermitian
and pairwise commuting (`Code442.exists_commuting_decomposition`). This file draws the
consequence: a joint eigenbasis `γ_s` of the `T_u` gives `C = span {β_s ⊗ γ_s}` with both
families orthonormal and made of maximally entangled vectors.

## Main definitions

* `Code442.pairProd β γ`: the vector `β ⊗ γ` of four qubits, `β` on qubits `0, 1` and `γ` on
  qubits `2, 3`.
* `Code442.coeffMatrix β`, `Code442.IsMaxEntangled β`: the `2 × 2` matrix of coefficients of a
  two-qubit vector, and the condition `B Bᴴ = ½` that the vector is maximally entangled and of
  norm one.

## Main statements

* `Code442.exists_pairProd_basis_of_decomposition`: from the decomposition to a product basis.
* `Code442.isMaxEntangled_of_span_pairProd`: the factors are maximally entangled and those of
  the first pair are orthogonal.
* `Code442.exists_maxEntangled_span`: the conclusion for a `((4, 4, 2))` code.
-/

open Matrix Module

namespace Code442

/-- **The product of two two-qubit vectors**: `β` on the qubits `0, 1` and `γ` on the qubits
`2, 3` of a register of four qubits. -/
def pairProd (β γ : (Fin 2 → F2) → ℂ) : (Fin 4 → F2) → ℂ :=
  fun x => β ![x 0, x 1] * γ ![x 2, x 3]

/-- The `2 × 2` matrix of the coefficients of a two-qubit vector: the entry `(a, c)` is the
coefficient of `|a c⟩`. -/
def coeffMatrix (β : (Fin 2 → F2) → ℂ) : Matrix F2 F2 ℂ :=
  Matrix.of fun a c => β ![a, c]

/-- **A maximally entangled two-qubit vector of norm one**: its matrix of coefficients `B`
satisfies `B Bᴴ = ½`, that is, `√2 B` is unitary; equivalently both one-qubit reduced states
are `½`. -/
def IsMaxEntangled (β : (Fin 2 → F2) → ℂ) : Prop :=
  coeffMatrix β * (coeffMatrix β)ᴴ = (2⁻¹ : ℂ) • (1 : Matrix F2 F2 ℂ)

-- SKEL unit=g08.code442_product size=S route=split the sum over `Fin 4 → F2` along the pairs
/-- The inner product of two products of pairs is the product of the inner products. -/
theorem star_dotProduct_pairProd (β γ β' γ' : (Fin 2 → F2) → ℂ) :
    star (pairProd β γ) ⬝ᵥ pairProd β' γ' = (star β ⬝ᵥ β') * (star γ ⬝ᵥ γ') := by
  sorry

-- SKEL unit=g08.code442_product size=L route=joint eigenbasis of `T`; each slice is rank one
/-- **From a commuting decomposition to a product basis.** A subspace of four qubits whose
projector is `¼ ∑_u σ_u ⊗ T_u` with `T_0 = 1` and `T_u` Hermitian and pairwise commuting is
spanned by four products `β_s ⊗ γ_s`, with `(γ_s)` an orthonormal basis of the second pair (a
joint eigenbasis of the `T_u`) and `β_s` of norm one. -/
theorem exists_pairProd_basis_of_decomposition (C : QCode (Fin 4 → F2))
    (T : Symp (Fin 2) F2 → Matrix (Fin 2 → F2) (Fin 2 → F2) ℂ) (hT0 : T 0 = 1)
    (hTh : ∀ u, (T u).IsHermitian) (hTc : ∀ u u', Commute (T u) (T u'))
    (hproj : ∀ x y : Fin 4 → F2, C.projMatrix x y =
      (4⁻¹ : ℂ) * ∑ u : Symp (Fin 2) F2,
        Pauli.sigma u ![x 0, x 1] ![y 0, y 1] * T u ![x 2, x 3] ![y 2, y 3]) :
    ∃ β γ : Fin 4 → (Fin 2 → F2) → ℂ,
      (∀ s, star (β s) ⬝ᵥ β s = 1) ∧
      (∀ s t, star (γ s) ⬝ᵥ γ t = if s = t then 1 else 0) ∧
      C = Submodule.span ℂ (Set.range fun s => pairProd (β s) (γ s)) := by
  sorry

-- SKEL unit=g08.code442_product size=M route=purity at qubits `0, 1, 2, 3` on the product basis
/-- **The factors of a product basis of a `((4, 4, 2))` code.** If such a code is spanned by
`β_s ⊗ γ_s` with `β_s` of norm one and `(γ_s)` orthonormal, then every `β_s` and every `γ_s` is
maximally entangled and the `β_s` are pairwise orthogonal. -/
theorem isMaxEntangled_of_span_pairProd (C : QCode (Fin 4 → F2))
    (h : QCode.HasParams (X := fun _ : Fin 4 => F2) C 4 2)
    (β γ : Fin 4 → (Fin 2 → F2) → ℂ) (hβ : ∀ s, star (β s) ⬝ᵥ β s = 1)
    (hγ : ∀ s t, star (γ s) ⬝ᵥ γ t = if s = t then 1 else 0)
    (hC : C = Submodule.span ℂ (Set.range fun s => pairProd (β s) (γ s))) :
    (∀ s, IsMaxEntangled (β s)) ∧ (∀ s, IsMaxEntangled (γ s)) ∧
      ∀ s t, s ≠ t → star (β s) ⬝ᵥ β t = 0 := by
  sorry

/-- **A `((4, 4, 2))` code is spanned by four products of maximally entangled pairs** (Rains
1999): `C = span {β_s ⊗ γ_s}` with `(β_s)` and `(γ_s)` orthonormal families of maximally
entangled vectors of the pairs `{0, 1}` and `{2, 3}`. -/
theorem exists_maxEntangled_span (C : QCode (Fin 4 → F2))
    (h : QCode.HasParams (X := fun _ : Fin 4 => F2) C 4 2) :
    ∃ β γ : Fin 4 → (Fin 2 → F2) → ℂ,
      (∀ s, IsMaxEntangled (β s)) ∧ (∀ s, IsMaxEntangled (γ s)) ∧
      (∀ s t, s ≠ t → star (β s) ⬝ᵥ β t = 0) ∧ (∀ s t, s ≠ t → star (γ s) ⬝ᵥ γ t = 0) ∧
      C = Submodule.span ℂ (Set.range fun s => pairProd (β s) (γ s)) := by
  obtain ⟨T, hT0, hTh, hTc, hproj⟩ := exists_commuting_decomposition C h
  obtain ⟨β, γ, hβ, hγ, hC⟩ := exists_pairProd_basis_of_decomposition C T hT0 hTh hTc hproj
  obtain ⟨h1, h2, h3⟩ := isMaxEntangled_of_span_pairProd C h β γ hβ hγ hC
  exact ⟨β, γ, h1, h2, h3, fun s t hst => by simp [hγ s t, hst], hC⟩

end Code442
