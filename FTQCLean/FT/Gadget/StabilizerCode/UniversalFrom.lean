/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Gadget.StabilizerCode.Protocol
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Universality with idle blocks

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Definition 10.5 (§10.1.5),
Theorem 6.9 (§6.5) and §13.2.3. The book calls the Clifford gates on `n` qubits together with one
other gate universal, with the Toffoli gate as an example: the products of the gates are dense in
`SU(2ⁿ)`. For a gate on `r` qubits this needs `n ≥ r`, since the gate cannot be applied to fewer
qubits, so such a set of gates on blocks of logical qubits is universal on every number `N ≥ N₀` of
blocks, for some `N₀` (`QCode.IsUniversalFrom`).

A unitary on `N < N₀` blocks is not lost: with idle blocks added to it, up to `N₀` or more blocks in
all, it is approximated by products of the gates, as in the book, where a gadget may add ancilla
blocks (Definition 10.4).

## Main statements

* `QCode.IsUniversalFrom.exists_idle_blocks`: with idle blocks, every unitary on any number of
  blocks is approximated.
-/

open Matrix

namespace QCode

section Universality

variable {L : Type} [DecidableEq L] [Fintype L]

variable {G₁ G : Type*} {U₁ : G₁ → Matrix L L ℂ} {arity : G → ℕ}
  {U : ∀ g, Matrix (Fin (arity g) → L) (Fin (arity g) → L) ℂ}

/-! ### Idle blocks -/

omit [Fintype L] in
open scoped Kronecker in
/-- A logical operator on the first `N` of `N + M` blocks is its Kronecker product with the identity
on the other blocks. -/
theorem applyOnBlocks_castAdd {N : ℕ} (M : ℕ) (W : Matrix (Fin N → L) (Fin N → L) ℂ) :
    applyOnBlocks (Fin.castAddEmb M) W =
      Matrix.reindex (Fin.appendEquiv N M) (Fin.appendEquiv N M)
        (W ⊗ₖ (1 : Matrix (Fin M → L) (Fin M → L) ℂ)) := by
  ext σ τ
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    applyOnBlocks, Matrix.of_apply]
  refine congrArg₂ (· * ·) rfl (if_congr ⟨fun h => funext fun i => ?_, fun h c hc => ?_⟩ rfl rfl)
  · refine h _ ?_
    rintro ⟨j, hj⟩
    have := congrArg Fin.val hj
    simp at this
    omega
  · obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ : (∃ i, Fin.castAdd M i = c) ∨ ∃ i, Fin.natAdd N i = c := by
      induction c using Fin.addCases with
      | left i => exact Or.inl ⟨i, rfl⟩
      | right i => exact Or.inr ⟨i, rfl⟩
    · exact absurd ⟨i, rfl⟩ hc
    · exact congrFun h i

/-- A unitary of determinant one with idle blocks added to it is a unitary of determinant one. -/
theorem applyOnBlocks_castAdd_mem_specialUnitaryGroup {N : ℕ} (M : ℕ)
    {W : Matrix (Fin N → L) (Fin N → L) ℂ} (hW : W ∈ Matrix.specialUnitaryGroup (Fin N → L) ℂ) :
    applyOnBlocks (Fin.castAddEmb M) W ∈ Matrix.specialUnitaryGroup (Fin (N + M) → L) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff] at hW ⊢
  rw [applyOnBlocks_castAdd]
  refine ⟨?_, ?_⟩
  · have h1 := Matrix.mem_unitaryGroup_iff.1 hW.1
    rw [Matrix.star_eq_conjTranspose] at h1
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.reindex_apply,
      Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul, h1, Matrix.conjTranspose_one, Matrix.one_mul,
      Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]
  · rw [Matrix.det_reindex_self, Matrix.det_kronecker, hW.2, Matrix.det_one, one_pow, one_pow,
      one_mul]

open scoped Matrix.Norms.L2Operator in
/-- **With idle blocks, a set of gates that is universal on `N₀` or more blocks is universal on
every number of blocks** (Definitions 10.4 and 10.5): every unitary of determinant one on `N`
blocks, with `M` idle blocks added to it such that `N + M ≥ N₀`, is approximated to any accuracy
by products of the gates. -/
theorem IsUniversalFrom.exists_idle_blocks {N₀ : ℕ} (h : IsUniversalFrom N₀ U₁ arity U) {N M : ℕ}
    (hN : N₀ ≤ N + M) {W : Matrix (Fin N → L) (Fin N → L) ℂ}
    (hW : W ∈ Matrix.specialUnitaryGroup (Fin N → L) ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ V ∈ Submonoid.closure
        ({A | ∃ (c : Fin (N + M)) (g : G₁), A = applyOnBlock c (U₁ g)} ∪
          {A | ∃ (g : G) (f : Fin (arity g) ↪ Fin (N + M)), A = applyOnBlocks f (U g)}),
      ‖V - applyOnBlocks (Fin.castAddEmb M) W‖ < ε :=
  h (N + M) hN ⟨_, applyOnBlocks_castAdd_mem_specialUnitaryGroup M hW⟩ ε hε

end Universality

end QCode
